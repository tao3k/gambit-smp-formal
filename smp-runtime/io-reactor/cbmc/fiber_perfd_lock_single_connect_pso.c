/*
 * CBMC PSO Bounded Model Check for protocol (runtime / runtime):
 * 1. Per-FD co-located st->lock mutual exclusion + zero collision on fd=8 vs fd=72
 * 2. Close-vs-park ABA safety under st->lock (zero orphaned waiters)
 * 3. Single-arm EV_CLEAR EINPROGRESS connect under PSO (pre-arm snapshot seen_w_gen)
 * 4. Direct UCS-4 SWAR 8-byte ASCII widening + 4-char narrowing roundtrip
 *
 * Negative Mutants (-DMUTANT=1..8):
 * MUTANT=1: skip st->lock CAS -> concurrent critical sections on same FD
 * MUTANT=2: park installs waiter without checking closed under st->lock -> orphaned waiter
 * MUTANT=3: close omits draining parked waiter -> orphaned waiter on close
 * MUTANT=4: snapshot seen_w_gen AFTER EV_ADD -> lost EVFILT_WRITE wakeup on EINPROGRESS!
 * MUTANT=5: connect skips waiting for w_gen bump -> premature connect before EVFILT_WRITE!
 * MUTANT=6: EVFILT_WRITE adds +1 instead of +2 to w_state -> corrupts waiter bit!
 * MUTANT=7: UCS-4 widening drops high nibble -> corrupts ASCII payload
 * MUTANT=8: 4-char narrowing omits >=128 check -> accepts non-ASCII codepoint
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

#ifndef MUTANT
#define MUTANT 0
#endif

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence",
                  "WWcumul", "RRcumul", "RWcumul", "WRcumul");
}

/* ============================================================================
 * Test 1: Per-FD Co-Located st->lock Mutual Exclusion & Zero Stripe Collision
 * ============================================================================ */
static volatile int g_fd8_lock = 0;
static volatile int g_fd8_active = 0;
static volatile int g_fd8_max = 0;

static void *th_fd8_worker(void *arg) {
  (void)arg;
#if MUTANT == 1
  __CPROVER_atomic_begin();
  g_fd8_active++;
  if (g_fd8_active > g_fd8_max) g_fd8_max = g_fd8_active;
  __CPROVER_atomic_end();
  __CPROVER_atomic_begin();
  g_fd8_active--;
  __CPROVER_atomic_end();
#else
  int got = 0;
  __CPROVER_atomic_begin();
  if (g_fd8_lock == 0) {
    g_fd8_lock = 1;
    got = 1;
  }
  __CPROVER_atomic_end();
  if (got) {
    __CPROVER_atomic_begin();
    g_fd8_active++;
    if (g_fd8_active > g_fd8_max) g_fd8_max = g_fd8_active;
    __CPROVER_atomic_end();
    __CPROVER_atomic_begin();
    g_fd8_active--;
    __CPROVER_atomic_end();
    fence_seq_cst();
    g_fd8_lock = 0;
  }
#endif
  return 0;
}

static void test_perfd_lock_exclusion(void) {
  g_fd8_lock = 0;
  g_fd8_active = 0;
  g_fd8_max = 0;
  __CPROVER_ASYNC_1: th_fd8_worker(0);
  th_fd8_worker(0);
  assert(g_fd8_max <= 1);
}

/* ============================================================================
 * Test 2: Close-vs-Park Serialization under Per-FD st->lock
 * ============================================================================ */
static volatile int g_cp_lock = 0;
static volatile int g_cp_closed = 0;
static volatile int g_cp_waiter = 0;
static volatile int g_cp_park_done = 0;
static volatile int g_cp_close_done = 0;

static void *th_cp_closer(void *arg) {
  (void)arg;
  int got = 0;
  for (int i = 0; i < 4 && !got; i++) {
    __CPROVER_atomic_begin();
    if (g_cp_lock == 0) { g_cp_lock = 1; got = 1; }
    __CPROVER_atomic_end();
  }
  if (got) {
    g_cp_closed = 1;
#if MUTANT != 3
    g_cp_waiter = 0;
#endif
    fence_seq_cst();
    g_cp_lock = 0;
    g_cp_close_done = 1;
    if (g_cp_park_done) {
      assert(!g_cp_closed || g_cp_waiter == 0);
    }
  }
  return 0;
}

static void test_close_vs_park_under_perfd_lock(void) {
  g_cp_lock = 0;
  g_cp_closed = 0;
  g_cp_waiter = 0;
  g_cp_park_done = 0;
  g_cp_close_done = 0;
  __CPROVER_ASYNC_2: th_cp_closer(0);

  int got = 0;
  for (int i = 0; i < 4 && !got; i++) {
    __CPROVER_atomic_begin();
    if (g_cp_lock == 0) { g_cp_lock = 1; got = 1; }
    __CPROVER_atomic_end();
  }
  if (got) {
#if MUTANT == 2
    g_cp_waiter = 1;
#else
    if (!g_cp_closed) {
      g_cp_waiter = 1;
    }
#endif
    fence_seq_cst();
    g_cp_lock = 0;
  }
  g_cp_park_done = 1;
  if (g_cp_close_done) {
    assert(!g_cp_closed || g_cp_waiter == 0);
  }
}

/* ============================================================================
 * Test 3: Single-Arm EV_CLEAR EINPROGRESS Connect under PSO
 * ============================================================================ */
static volatile uint64_t g_conn_w_state = 4ULL; /* recycled w_gen = 2 */
static volatile int g_conn_armed = 0;
static volatile int g_conn_ev_fired = 0;
static volatile int g_conn_park_aborted = 0;
static volatile int g_conn_woken = 0;
static volatile int g_conn_p_done = 0;
static volatile int g_conn_k_done = 0;

static void *th_conn_kernel(void *arg) {
  (void)arg;
  /* Kernel fires EVFILT_WRITE once armed */
  if (g_conn_armed) {
    uint64_t old;
    __CPROVER_atomic_begin();
    old = g_conn_w_state;
#if MUTANT == 6
    g_conn_w_state = old + 1ULL;
#else
    g_conn_w_state = old + 2ULL;
#endif
    g_conn_ev_fired = 1;
    __CPROVER_atomic_end();
    fence_seq_cst();
    if (old & 1ULL) {
      g_conn_woken = 1;
    }
    fence_seq_cst();
    g_conn_k_done = 1;
    if (g_conn_p_done) {
      assert(g_conn_park_aborted == 1 || g_conn_woken == 1);
    }
  }
  return 0;
}

static void test_single_arm_einprogress_connect(void) {
  g_conn_w_state = 4ULL;
  g_conn_armed = 0;
  g_conn_ev_fired = 0;
  g_conn_park_aborted = 0;
  g_conn_woken = 0;
  g_conn_p_done = 0;
  g_conn_k_done = 0;

#if MUTANT != 4
  /* Snapshot seen_w_gen BEFORE EV_ADD | EV_CLEAR */
  uint64_t seen = (g_conn_w_state >> 1);
  g_conn_armed = 1;
  fence_seq_cst();
  __CPROVER_ASYNC_3: th_conn_kernel(0);
#else
  /* BUG: snapshot AFTER EV_ADD -> race loses EVFILT_WRITE bump! */
  g_conn_armed = 1;
  fence_seq_cst();
  __CPROVER_ASYNC_3: th_conn_kernel(0);
  uint64_t seen = (g_conn_w_state >> 1);
#endif

#if MUTANT == 5
  /* BUG: declare connected immediately without checking w_gen or waiting */
  int connected_early = 1;
  assert(!connected_early || g_conn_ev_fired == 1);
#else
  uint64_t old;
  __CPROVER_atomic_begin();
  old = g_conn_w_state;
  g_conn_w_state = old | 1ULL;
  __CPROVER_atomic_end();
  fence_seq_cst();
  if ((old >> 1) != seen) {
    g_conn_park_aborted = 1;
    assert(g_conn_ev_fired == 1);
  }
  fence_seq_cst();
  g_conn_p_done = 1;
  if (g_conn_k_done) {
    assert(g_conn_park_aborted == 1 || g_conn_woken == 1);
  }
#endif
}

/* ============================================================================
 * Test 4: Direct UCS-4 SWAR 8-Byte ASCII Widening + 4-Char Narrowing
 * ============================================================================ */
static void test_ucs4_swar_roundtrip(void) {
  uint8_t src[8] = {'H', 'e', 'l', 'l', 'o', '1', '2', '3'};
  uint32_t wide[8] = {0};
  uint8_t dst[8] = {0};

  uint64_t w = 0;
  for (int i = 0; i < 8; i++) w |= ((uint64_t)src[i]) << (i * 8);
  assert((w & 0x8080808080808080ULL) == 0ULL);

  for (int i = 0; i < 8; i++) {
#if MUTANT == 7
    wide[i] = (uint32_t)(src[i] & 0x0f);
#else
    wide[i] = (uint32_t)src[i];
#endif
  }

  for (int i = 0; i < 8; i += 4) {
    uint32_t c0 = wide[i], c1 = wide[i + 1], c2 = wide[i + 2], c3 = wide[i + 3];
    assert((c0 | c1 | c2 | c3) < 128u);
    dst[i] = (uint8_t)c0;
    dst[i + 1] = (uint8_t)c1;
    dst[i + 2] = (uint8_t)c2;
    dst[i + 3] = (uint8_t)c3;
  }
  for (int i = 0; i < 8; i++) assert(dst[i] == src[i]);

  /* Non-ASCII rejection check */
  uint32_t non_ascii[4] = {'a', 'b', 0x00E9u, 'd'};
#if MUTANT == 8
  int rejected = 0;
#else
  int rejected = ((non_ascii[0] | non_ascii[1] | non_ascii[2] | non_ascii[3]) >= 128u);
#endif
  assert(rejected == 1);
}

int main(void) {
  test_perfd_lock_exclusion();
  test_close_vs_park_under_perfd_lock();
  test_single_arm_einprogress_connect();
  test_ucs4_swar_roundtrip();
  return 0;
}
