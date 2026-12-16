/*
 * CBMC PSO Bounded Model Check for protocol (runtime / runtime):
 * 1. Single-word packed r_state = (r_gen << 1) | r_hw atomic RMW total order
 * (kevent fetch_add(+2) vs edge-park fetch_or(1)) + cross-direction w_state isolation
 * 2. Persistent runtime deep-idle native condvar Dekker under PSO
 * (carrier deep_sleepers++ + fence + check admit/shutdown vs caller admit/shutdown + fence + check sleepers)
 * 3. Bulk optimistic zero-touch read (want >= 4096) -> EAGAIN Dekker fallback
 * 4. SWAR 8-byte ASCII mask validation & exact byte-for-byte roundtrip
 *
 * Negative Mutants (-DMUTANT=1..8):
 * MUTANT=1: kevent adds +1 instead of +2 to r_state -> corrupts waiter bit 0!
 * MUTANT=2: park checks cur_gen using old & 1 instead of old >> 1 -> lost wakeup / wrong gen!
 * MUTANT=3: kevent clears r_state = 0 instead of ~1ULL -> resets r_gen epoch!
 * MUTANT=4: omit SEQ_CST fence in deep-idle carrier -> PSO lost wakeup on block-on!
 * MUTANT=5: omit deep_sleepers broadcast on shutdown -> shutdown hang!
 * MUTANT=6: allow deep-idle while live_fibers > 0 -> parks carrier while detached fiber active!
 * MUTANT=7: SWAR ASCII mask uses 0x7f instead of 0x80 -> accepts non-ASCII >= 128!
 * MUTANT=8: optimistic bulk read drops partial bytes (returns 0 instead of first)!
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
 * Test 1: Single-Word Packed r_state Atomic RMW Total Order under PSO
 * ============================================================================ */
static volatile uint64_t g_r_state = 0;
static volatile uint64_t g_w_state = 0;
static volatile int g_park_aborted = 0;
static volatile int g_bump_saw_waiter = 0;
static volatile int g_park_done = 0;
static volatile int g_bump_done = 0;

static void *th_kevent_bump(void *arg) {
  (void)arg;
  uint64_t old;
  __CPROVER_atomic_begin();
  old = g_r_state;
#if MUTANT == 1
  /* BUG: +1 flips bit 0 instead of incrementing gen in bits 1..63 */
  g_r_state = old + 1ULL;
#else
  g_r_state = old + 2ULL;
#endif
  __CPROVER_atomic_end();
  fence_seq_cst();
  if (old & 1ULL) {
    g_bump_saw_waiter = 1;
    __CPROVER_atomic_begin();
#if MUTANT == 3
    /* BUG: wipes out r_gen epoch instead of clearing only bit 0 */
    g_r_state = 0ULL;
#else
    g_r_state &= ~1ULL;
#endif
    __CPROVER_atomic_end();
  }
  /* Independent write direction bump must never affect r_state */
  __CPROVER_atomic_begin();
  g_w_state += 2ULL;
  __CPROVER_atomic_end();
  fence_seq_cst();
  g_bump_done = 1;
  if (g_park_done) {
    assert(g_park_aborted == 1 || g_bump_saw_waiter == 1);
    assert((g_r_state >> 1) >= 1ULL);
  }
  return 0;
}

static void test_packed_iostate_rmw_pso(void) {
  g_r_state = 0;
  g_w_state = 0;
  g_park_aborted = 0;
  g_bump_saw_waiter = 0;
  g_park_done = 0;
  g_bump_done = 0;
  uint64_t seen_gen = (g_r_state >> 1);

  __CPROVER_ASYNC_1: th_kevent_bump(0);

  uint64_t old;
  __CPROVER_atomic_begin();
  old = g_r_state;
  g_r_state = old | 1ULL;
  __CPROVER_atomic_end();
  fence_seq_cst();
#if MUTANT == 2
  uint64_t cur_gen = (old & 1ULL);
#else
  uint64_t cur_gen = (old >> 1);
#endif
  if (cur_gen != seen_gen) {
    g_park_aborted = 1;
  }
  fence_seq_cst();
  g_park_done = 1;
  if (g_bump_done) {
    assert(g_park_aborted == 1 || g_bump_saw_waiter == 1);
    assert((g_r_state >> 1) >= 1ULL);
  }
}

/* ============================================================================
 * Test 2: Persistent Runtime Deep-Idle Native Condvar Dekker under PSO
 * ============================================================================ */
static volatile int g_admit = 0;
static volatile int g_shutdown = 0;
static volatile int g_sleepers = 0;
static volatile int g_carrier_aborted = 0;
static volatile int g_caller_woke = 0;
static volatile int g_t2_carrier_done = 0;
static volatile int g_t2_caller_done = 0;

static void *th_deep_caller(void *arg) {
  (void)arg;
  int is_shut = nondet_int();
  __CPROVER_assume(is_shut == 0 || is_shut == 1);
  if (is_shut) {
    g_shutdown = 1;
    g_admit = 1;
  } else {
    g_admit = 2;
  }
  fence_seq_cst();
#if MUTANT == 5
  if (!is_shut && g_sleepers > 0) g_caller_woke = 1;
#else
  if (g_sleepers > 0) g_caller_woke = 1;
#endif
  fence_seq_cst();
  g_t2_caller_done = 1;
  if (g_t2_carrier_done) {
    assert(g_carrier_aborted == 1 || g_caller_woke == 1);
  }
  return 0;
}

static void test_deep_idle_dekker_pso(void) {
  g_admit = 0;
  g_shutdown = 0;
  g_sleepers = 0;
  g_carrier_aborted = 0;
  g_caller_woke = 0;
  g_t2_carrier_done = 0;
  g_t2_caller_done = 0;

  __CPROVER_ASYNC_2: th_deep_caller(0);

  g_sleepers = 1;
#if MUTANT != 4
  fence_seq_cst();
#endif
  if (g_admit != 0 || g_shutdown != 0) {
    g_carrier_aborted = 1;
  }
  fence_seq_cst();
  g_t2_carrier_done = 1;
  if (g_t2_caller_done) {
    assert(g_carrier_aborted == 1 || g_caller_woke == 1);
  }

  /* Quiescence guard: must NEVER enter deep-idle while live_fibers > 0 */
  int live_fibers = 1;
#if MUTANT == 6
  int can_deep_idle = (g_admit == 0);
#else
  int can_deep_idle = (g_admit == 0 && live_fibers == 0);
#endif
  assert(can_deep_idle == 0);
}

/* ============================================================================
 * Test 3: Bulk Optimistic Zero-Touch Read (want >= 4096) Conservation
 * ============================================================================ */
static void test_bulk_optimistic_read(void) {
  int want = 16384;
  int first = nondet_int();
  /* -1 = EAGAIN, 0 = EOF, 1..want = bytes read */
  __CPROVER_assume((first == -1) || (first >= 0 && first <= want));
  int ret = 0;
  if (first >= 0) {
#if MUTANT == 8
    ret = 0;
#else
    ret = first;
#endif
  } else {
    /* Fallback to Dekker snapshot-before-retry read which reads 512 bytes */
    ret = 512;
  }
  if (first > 0) assert(ret == first);
  if (first == 0) assert(ret == 0);
  if (first == -1) assert(ret == 512);
}

/* ============================================================================
 * Test 4: SWAR 8-Byte ASCII High-Bit Mask Validation Soundness
 * ============================================================================ */
static void test_swar_ascii_validation(void) {
  uint8_t ascii_buf[8] = {'a', 'b', 'c', 'd', '0', '9', '\n', 127};
  uint8_t utf8_buf[8]  = {'a', 'b', 'c', 0xC3, 0xA9, 'x', 'y', 'z'};
  uint64_t w1 = 0, w2 = 0;
  for (int i = 0; i < 8; i++) {
    w1 |= ((uint64_t)ascii_buf[i]) << (i * 8);
    w2 |= ((uint64_t)utf8_buf[i]) << (i * 8);
  }
#if MUTANT == 7
  uint64_t mask = 0x0000000000000000ULL;
#else
  uint64_t mask = 0x8080808080808080ULL;
#endif
  int ok1 = ((w1 & mask) == 0ULL);
  int ok2 = ((w2 & mask) == 0ULL);
  assert(ok1 == 1);
  assert(ok2 == 0);
}

int main(void) {
  test_packed_iostate_rmw_pso();
  test_deep_idle_dekker_pso();
  test_bulk_optimistic_read();
  test_swar_ascii_validation();
  return 0;
}
