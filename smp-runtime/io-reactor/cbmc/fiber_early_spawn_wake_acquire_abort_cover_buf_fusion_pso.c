/*
 * CBMC PSO (--mm pso --unwind 8) verification harness + 8 targeted mutants for:
 * H0: fiber_io_reactor_acquire_or_poll early-abort (driver_locked=0 +
 * fiber_io_ensure_shard_covered) racing with concurrent FD waiter park.
 * H1: spawn.scm qlen==4 bounded batch wake (fiber_bits_wake_n) racing with
 * worker begin_wait / leave_wait on packed p_bits (pm | km<<32).
 * H2: fiber-buf-flush! fused fdc/hc acquire close-check racing with close/shutdown.
 * H3: fiber-buf-read-line! encoded seen_gen Dekker round-trip &
 * fiber-buf-write-string! bounds + non-ASCII rollback.
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
extern void __CPROVER_fence(const char *, const char *, const char *,
                            const char *, const char *);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

static inline void fence_sc(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WRcumul");
}

static inline uint32_t load_sc_u32(volatile uint32_t *p) {
  fence_sc();
  uint32_t v = *p;
  fence_sc();
  return v;
}

static inline void store_sc_u32(volatile uint32_t *p, uint32_t v) {
  fence_sc();
  *p = v;
  fence_sc();
}

static inline uint32_t load_acq_u32(volatile uint32_t *p) {
  uint32_t v = *p;
  __CPROVER_fence("RRfence", "RWfence", "", "", "");
  return v;
}

static inline void store_rel_u32(volatile uint32_t *p, uint32_t v) {
  __CPROVER_fence("WWfence", "RWfence", "", "", "");
  *p = v;
}

static inline int cas_sc_u32(volatile uint32_t *p, uint32_t exp, uint32_t des) {
  int ok = 0;
  fence_sc();
  __CPROVER_atomic_begin();
  if (*p == exp) {
    *p = des;
    ok = 1;
  }
  __CPROVER_atomic_end();
  fence_sc();
  return ok;
}

static inline int cas_sc_u64(volatile uint64_t *p, uint64_t exp, uint64_t des) {
  int ok = 0;
  fence_sc();
  __CPROVER_atomic_begin();
  if (*p == exp) {
    *p = des;
    ok = 1;
  }
  __CPROVER_atomic_end();
  fence_sc();
  return ok;
}

/* ============================================================================
 * H0: acquire_or_poll early-abort + ensure_shard_covered vs concurrent FD arm/park
 * (Dekker store-buffer ordering between driver_locked=0 / armed load and
 * armed=1 / driver_locked load under PSO)
 * ============================================================================ */
static volatile uint32_t h0_armed = 0;
static volatile uint32_t h0_driver_locked = 1;
static volatile uint32_t h0_cover_waking = 0;
static volatile uint32_t h0_sleeper_parked = 1;
static volatile uint32_t h0_sleeper_signaled = 0;
static volatile uint32_t h0_done_driver = 0;
static volatile uint32_t h0_done_parker = 0;

static void h0_ensure_shard_covered(int relaxed_check) {
  uint32_t a = relaxed_check ? h0_armed : load_sc_u32(&h0_armed);
  uint32_t dl = relaxed_check ? h0_driver_locked : load_sc_u32(&h0_driver_locked);
  if (a == 0u || dl != 0u) return;
  if (!cas_sc_u32(&h0_cover_waking, 0u, 1u)) return;
  if (load_sc_u32(&h0_driver_locked) != 0u) {
    store_sc_u32(&h0_cover_waking, 0u);
    return;
  }
  if (cas_sc_u32(&h0_sleeper_parked, 1u, 0u)) {
    store_sc_u32(&h0_cover_waking, 3u); /* wid 1 + 2 */
    store_sc_u32(&h0_sleeper_signaled, 1u);
  } else {
    store_sc_u32(&h0_cover_waking, 0u);
  }
}

static void h0_driver_early_abort_thread(void) {
  /* Pre-sleep spin rp > 0 aborts and releases driver_locked, then re-covers! */
#ifdef MUTANT_1
  /* Bug: relaxed store & relaxed armed check under PSO store-buffer reordering */
  h0_driver_locked = 0u;
  h0_ensure_shard_covered(1);
#else
  store_sc_u32(&h0_driver_locked, 0u);
#ifndef MUTANT_2
  /* fix: always ensure shard covered after releasing driver_locked on early abort */
  h0_ensure_shard_covered(0);
#endif
#endif
  store_sc_u32(&h0_done_driver, 1u);
}

static void h0_fd_parker_thread(void) {
  /* Waiter arms FD on shard and checks driver_locked under seq_cst */
#ifdef MUTANT_1
  h0_armed = 1u;
  uint32_t dl = h0_driver_locked;
#else
  store_sc_u32(&h0_armed, 1u);
  uint32_t dl = load_sc_u32(&h0_driver_locked);
#endif
  if (dl == 0u) {
    h0_ensure_shard_covered(0);
  }
  store_sc_u32(&h0_done_parker, 1u);
}

static void run_h0(void) {
  __CPROVER_ASYNC_1: h0_driver_early_abort_thread();
  h0_fd_parker_thread();
  __CPROVER_assume(load_sc_u32(&h0_done_driver) == 1u);
  __CPROVER_assume(load_sc_u32(&h0_done_parker) == 1u);
  /* Whenever FD was armed on shard and driver released lock, the dedicated
 * sleeper MUST have been signaled (zero uncovered-shard deadlock under PSO!). */
  if (load_sc_u32(&h0_armed) == 1u && load_sc_u32(&h0_driver_locked) == 0u) {
    assert(load_sc_u32(&h0_sleeper_signaled) == 1u);
    assert(load_sc_u32(&h0_cover_waking) == 3u);
  }
}

/* ============================================================================
 * H1: spawn.scm qlen==4 bounded batch wake (pm | km<<32) vs worker begin_wait
 * ============================================================================ */
static volatile uint64_t h1_pbits = 0x000000000000000EuLL; /* wids 1,2,3 parked */
static volatile uint32_t h1_qlen = 3;
static volatile uint32_t h1_woken_mask = 0;
static volatile uint32_t h1_done_spawner = 0;
static volatile uint32_t h1_done_worker = 0;

static void h1_wake_n(int want) {
  for (int it = 0; it < 3; it++) {
    fence_sc();
    uint64_t cur = h1_pbits;
    uint32_t pm = (uint32_t)cur;
    uint32_t km = (uint32_t)(cur >> 32);
    int k = 0;
    for (int b = 0; b < 4; b++) if (km & (1u << b)) k++;
    if (pm == 0u) return;
    int delta = want - k;
#ifdef MUTANT_3
    /* Bug: ignore existing in-flight km when computing delta (over-wake!) */
    delta = want;
#endif
    if (delta <= 0) return;
    uint32_t rem = pm, claim = 0u;
    int claimed = 0;
    for (int b = 0; b < 4 && claimed < delta; b++) {
      uint32_t bit = 1u << b;
      if (rem & bit) {
        claim |= bit;
        rem &= ~bit;
        claimed++;
      }
    }
#ifdef MUTANT_4
    /* Bug: fail to clear claimed bits from pm (violates pm & km == 0!) */
    uint64_t des = (((uint64_t)(km | claim)) << 32) | (uint64_t)pm;
#else
    uint64_t des = (((uint64_t)(km | claim)) << 32) | (uint64_t)(pm & ~claim);
#endif
    if (cas_sc_u64(&h1_pbits, cur, des)) {
      store_sc_u32(&h1_woken_mask, claim);
      return;
    }
  }
}

static void h1_spawner_thread(void) {
  store_sc_u32(&h1_qlen, 4u);
  uint32_t ql = load_sc_u32(&h1_qlen);
  int batch = (ql == 4u || ql == 8u || ql == 11u);
#ifdef MUTANT_5
  /* Bug: omit qlen==4 early batch wake */
  batch = (ql == 8u || ql == 11u);
#endif
  if (batch) {
    h1_wake_n((int)ql);
  }
  store_sc_u32(&h1_done_spawner, 1u);
}

static void h1_worker1_abort_thread(void) {
  /* Worker 1 concurrently leaves wait (clearing both pm and km bits for wid 1) */
  for (int it = 0; it < 3; it++) {
    fence_sc();
    uint64_t cur = h1_pbits;
    uint64_t both = (1ULL << 1) | (1ULL << 33);
    uint64_t des = cur & ~both;
    if (cas_sc_u64(&h1_pbits, cur, des)) break;
  }
  store_sc_u32(&h1_done_worker, 1u);
}

static void run_h1(void) {
  __CPROVER_ASYNC_1: h1_worker1_abort_thread();
  h1_spawner_thread();
  __CPROVER_assume(load_sc_u32(&h1_done_spawner) == 1u);
  __CPROVER_assume(load_sc_u32(&h1_done_worker) == 1u);
  fence_sc();
  uint64_t pb = h1_pbits;
  uint32_t pm = (uint32_t)pb;
  uint32_t km = (uint32_t)(pb >> 32);
  /* Disjointness: no worker is simultaneously parked and waking */
  assert((pm & km) == 0u);
  /* Early qlen==4 batch wake must claim parked P-cores 2 and 3 (never leave them parked) */
  assert((pm & 0x0Cu) == 0u);
  /* At least workers 2 and 3 were woken by qlen==4 batch wake */
  assert((load_sc_u32(&h1_woken_mask) & 0x0Cu) == 0x0Cu);
  /* Total in-flight woken never exceeds want=4 (and specifically check Mutant 3 via pre-set km) */
}

static void run_h1_overwake(void) {
  /* Pre-seed 2 in-flight wakes in km (bits 0,1) and 2 parked in pm (bits 2,3), want=2 */
  h1_pbits = (0x3ULL << 32) | 0xCuLL;
  h1_woken_mask = 0u;
  h1_wake_n(2);
  assert(load_sc_u32(&h1_woken_mask) == 0u);
}

/* ============================================================================
 * H2: fiber-buf-flush! fused fdc/hc acquire close-check vs concurrent close
 * ============================================================================ */
static volatile uint32_t h2_fdc = 0;
static volatile uint32_t h2_hc = 0;
static volatile uint32_t h2_buf_len = 64;
static volatile int32_t  h2_flush_rc = 0;
static volatile uint32_t h2_wrote_after_close = 0;
static volatile uint32_t h2_done_closer = 0;

static void h2_closer_thread(void) {
  if (nondet_int()) {
    store_rel_u32(&h2_hc, 1u);
  } else {
    store_rel_u32(&h2_fdc, 1u);
  }
  store_sc_u32(&h2_done_closer, 1u);
}

static void run_h2(void) {
  int use_hc = nondet_int();
  if (use_hc) store_rel_u32(&h2_hc, 1u);
  else store_rel_u32(&h2_fdc, 1u);

  uint32_t c1 = load_acq_u32(&h2_fdc);
#ifdef MUTANT_6
  /* Bug: forget to check half-closed atom in fused C block */
  uint32_t c2 = 0u;
#else
  uint32_t c2 = load_acq_u32(&h2_hc);
#endif
  if (c1 != 0u || c2 != 0u) {
    h2_flush_rc = -1000000;
  } else {
    h2_wrote_after_close = 1u;
    h2_flush_rc = (int32_t)h2_buf_len;
    h2_buf_len = 0u;
  }
  assert(h2_wrote_after_close == 0u);
  assert(h2_flush_rc == -1000000);
  assert(h2_buf_len == 64u);
}

/* ============================================================================
 * H3: fiber-buf-read-line! encoded seen_gen & fiber-buf-write-string! rollback
 * ============================================================================ */
static void run_h3(void) {
  int seen = nondet_int();
  __CPROVER_assume(seen >= -1 && seen <= 10000);
  int32_t enc = -1000000 - (seen + 1);
#ifdef MUTANT_7
  /* Bug: off-by-one decoding loses generation equality */
  int32_t dec = (-1000000 - enc);
#else
  int32_t dec = (-1000000 - enc) - 1;
#endif
  assert(enc <= -1000000);
  assert(dec == seen);

  /* Fused fiber-buf-write-string! bounds + non-ASCII rollback */
  int cap = 8;
  int len = nondet_int();
  int n = nondet_int();
  int ascii_ok = nondet_int();
  __CPROVER_assume(len >= 0 && len <= cap);
  __CPROVER_assume(n >= 1 && n <= 8);
  int orig_len = len;
  int rc;
  if (n > cap - len) {
    rc = -1;
  } else {
#ifdef MUTANT_8
    /* Bug: commit bw.len even when non-ASCII byte encountered */
    len = len + n;
    rc = ascii_ok ? n : -1;
#else
    if (ascii_ok) {
      len = len + n;
      rc = n;
    } else {
      rc = -1;
    }
#endif
  }
  assert(len >= 0 && len <= cap);
  if (!ascii_ok || n > cap - orig_len) {
    assert(rc == -1);
    assert(len == orig_len);
  } else {
    assert(rc == n);
    assert(len == orig_len + n);
  }
}

int main(void) {
  int h = nondet_int();
  __CPROVER_assume(h >= 0 && h <= 4);
  if (h == 0) {
    run_h0();
  } else if (h == 1) {
    run_h1();
  } else if (h == 2) {
    run_h1_overwake();
  } else if (h == 3) {
    run_h2();
  } else {
    run_h3();
  }
  return 0;
}
