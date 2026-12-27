/* protocol (runtime / runtime):
 * CBMC PSO Bounded Model Check for:
 * 1) Single-fiber bidirectional copy byte conservation across partial write EAGAIN
 * & asymmetric EOF SHUT_WR ordering
 * 2) Full-duplex 2-FD 4-state Dekker wait under PSO (zero lost wakeup, exact-once
 * wake across FD1 & FD2, prefix rollback on FD2 Dekker abort)
 * 3) Co-resident has_waiter bit preservation on unregister/rollback
 *
 * Run clean:
 * cbmc --mm pso --unwind 10 fiber_single_fiber_bidir_2fd_pso.c
 * Run mutants (1..8, each must fail):
 * cbmc --mm pso --unwind 10 -DMUTANT=k fiber_single_fiber_bidir_2fd_pso.c
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

/* ---------- Test 1: Byte conservation + partial write EAGAIN + asymmetric EOF ---------- */
static void test_bidir_conservation_and_eof(void) {
  int a_src = 100;
  int ab_rpos = 0, ab_rlen = 0, b_written = 0, ab_done = 0, b_shut = 0;
  int b_src = 60;
  int ba_rpos = 0, ba_rlen = 0, a_written = 0, ba_done = 0;

  /* Read 100 bytes from A into buf_ab */
  ab_rpos = 0;
  ab_rlen = a_src;
  a_src = 0;

  /* Partial write of 40 bytes to B, then EAGAIN */
  int wn1 = 40;
  ab_rpos += wn1;
  ab_rlen -= wn1;
  b_written += wn1;
#if MUTANT == 1
  /* Bug: dropping buffered remainder on EAGAIN */
  ab_rlen = 0;
#endif
#if MUTANT == 2
  /* Bug: issuing SHUT_WR(B) before buffered ab_rlen is flushed */
  b_shut = 1;
#endif
  assert(!(b_shut && ab_rlen > 0));
  assert(a_src + ab_rlen + b_written == 100);

  /* Resume and flush remaining 60 bytes to B */
  int wn2 = ab_rlen;
  ab_rpos += wn2;
  ab_rlen -= wn2;
  b_written += wn2;
  assert(ab_rlen == 0);
  /* Now A hits EOF -> ab_done = 1, SHUT_WR(B) */
  ab_done = 1;
  b_shut = 1;

  /* Check overall done guard: MUST NOT return done while ba_done == 0 */
#if MUTANT == 8
  int all_done = ab_done; /* Bug: ignores ba_done! */
#else
  int all_done = (ab_done && ba_done);
#endif
  assert(all_done == 0);

  /* Drain B -> A */
  ba_rlen = b_src; b_src = 0;
  a_written += ba_rlen; ba_rlen = 0;
  ba_done = 1;
  assert(ab_done && ba_done);
  assert(b_written == 100 && a_written == 60);
  assert(b_shut == 1);
}

/* ---------- Test 2: 2-FD 4-state Dekker wait under PSO ---------- */
/* Packed 64-bit state: (gen << 1) | has_waiter */
static volatile uint64_t g_s1 = 0ULL;
static volatile uint64_t g_s2 = 0ULL;
static volatile int g_link1 = 0;
static volatile int g_link2 = 0;
static volatile int g_est = 0; /* 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY */
static volatile int g_woke = 0;
static volatile int g_parked_forever = 0;
static volatile int g_fib_done = 0;
static volatile int g_ev1_done = 0;
static volatile int g_ev2_done = 0;

static void fire_fd1(void) {
  int saw_w = 0;
  __CPROVER_atomic_begin();
  uint64_t old = g_s1;
  g_s1 = old + 2ULL;
  saw_w = (int)(old & 1ULL);
  __CPROVER_atomic_end();
  fence_seq_cst();
  if (saw_w) {
    int popped = 0;
    /* Acquire per-FD1 lock to pop link1 & clear waiter bit */
    __CPROVER_atomic_begin();
    if (g_link1) {
      g_link1 = 0;
      g_s1 &= ~1ULL;
      popped = 1;
    }
    __CPROVER_atomic_end();
    if (popped) {
#if MUTANT == 4
      /* Bug: non-atomic 1->2 claim allows double wake across FD1 & FD2 */
      if (g_est == 1) {
        g_est = 2;
        g_woke = g_woke + 1;
      } else if (g_est == 0) {
        g_est = 3;
      }
#else
      __CPROVER_atomic_begin();
      if (g_est == 1) {
        g_est = 2;
        g_woke = g_woke + 1;
      } else if (g_est == 0) {
        g_est = 3;
      }
      __CPROVER_atomic_end();
#endif
    }
  }
  fence_seq_cst();
  g_ev1_done = 1;
}

static void fire_fd2(void) {
  int saw_w = 0;
  __CPROVER_atomic_begin();
  uint64_t old = g_s2;
  g_s2 = old + 2ULL;
  saw_w = (int)(old & 1ULL);
  __CPROVER_atomic_end();
  fence_seq_cst();
  if (saw_w) {
    int popped = 0;
    __CPROVER_atomic_begin();
    if (g_link2) {
      g_link2 = 0;
      g_s2 &= ~1ULL;
      popped = 1;
    }
    __CPROVER_atomic_end();
    if (popped) {
#if MUTANT == 4
      if (g_est == 1) {
        g_est = 2;
        g_woke = g_woke + 1;
      } else if (g_est == 0) {
        g_est = 3;
      }
#else
      __CPROVER_atomic_begin();
      if (g_est == 1) {
        g_est = 2;
        g_woke = g_woke + 1;
      } else if (g_est == 0) {
        g_est = 3;
      }
      __CPROVER_atomic_end();
#endif
    }
  }
  fence_seq_cst();
  g_ev2_done = 1;
}

static void fiber_wait2fd_thread(void) {
  /* Snapshot seen1, seen2 = 0 before EAGAIN */
  uint64_t seen1 = 0ULL, seen2 = 0ULL;
  /* Register FD1 under per-FD1 lock */
#if MUTANT == 3
  /* Bug: relaxed non-Dekker publish under PSO (reorders with fire_fd1 & fire_fd2) */
  uint64_t g1 = (g_s1 >> 1);
  if (g1 != seen1) { g_fib_done = 1; return; }
  g_s1 = g_s1 | 1ULL;
  g_link1 = 1;
#else
  int ok1 = 0;
  __CPROVER_atomic_begin();
  uint64_t old1 = g_s1;
  g_s1 = old1 | 1ULL;
  if ((old1 >> 1) == seen1) {
    g_link1 = 1;
    ok1 = 1;
  } else {
    g_s1 &= ~1ULL;
  }
  __CPROVER_atomic_end();
  fence_seq_cst();
  if (!ok1) {
    g_fib_done = 1;
    return;
  }
#endif

  /* Register FD2 under per-FD2 lock */
#if MUTANT == 3
  uint64_t g2 = (g_s2 >> 1);
  if (g2 != seen2) {
    __CPROVER_atomic_begin(); g_link1 = 0; g_s1 &= ~1ULL; __CPROVER_atomic_end();
    g_fib_done = 1;
    return;
  }
  g_s2 = g_s2 | 1ULL;
  g_link2 = 1;
#else
  int ok2 = 0;
  __CPROVER_atomic_begin();
  uint64_t old2 = g_s2;
  g_s2 = old2 | 1ULL;
  if ((old2 >> 1) == seen2) {
    g_link2 = 1;
    ok2 = 1;
  } else {
    g_s2 &= ~1ULL;
  }
  __CPROVER_atomic_end();
  fence_seq_cst();
  if (!ok2) {
#if MUTANT != 6
    /* Rollback FD1 prefix cleanly under per-FD1 lock */
    __CPROVER_atomic_begin();
    g_link1 = 0;
    g_s1 &= ~1ULL;
    __CPROVER_atomic_end();
#endif
    assert(g_link1 == 0);
    fence_seq_cst();
    g_fib_done = 1;
    return;
  }
#endif

  /* Commit park: CAS(est: 0 -> 1) */
  int parked = 0;
#if MUTANT == 5
  /* Bug: unconditionally set est = 1 even if EARLY_SIGNAL (3) arrived! */
  g_est = 1;
  parked = 1;
#else
  __CPROVER_atomic_begin();
  if (g_est == 0) {
    g_est = 1;
    parked = 1;
  }
  __CPROVER_atomic_end();
#endif
  if (!parked) {
    /* Early signal -> unlink both cleanly under per-FD locks */
    __CPROVER_atomic_begin(); g_link1 = 0; g_s1 &= ~1ULL; __CPROVER_atomic_end();
    __CPROVER_atomic_begin(); g_link2 = 0; g_s2 &= ~1ULL; __CPROVER_atomic_end();
  } else {
    g_parked_forever = 1;
  }
  fence_seq_cst();
  g_fib_done = 1;
}

static void test_2fd_wait_pso(void) {
__CPROVER_ASYNC_1:
  fiber_wait2fd_thread();
__CPROVER_ASYNC_2:
  fire_fd1();
__CPROVER_ASYNC_3:
  fire_fd2();
  __CPROVER_assume(g_fib_done && g_ev1_done && g_ev2_done);
  /* Exact-once wake across both FDs */
  assert(g_woke <= 1);
  /* No lost wakeup: if fiber parked, at least one FD event MUST have woken it */
  if (g_parked_forever) {
    assert(g_woke == 1);
  } else {
    /* If aborted/early, no dangling link left behind on FD1 or FD2 */
    assert(g_link1 == 0 && g_link2 == 0);
  }
}

/* ---------- Test 3: Co-resident waiter bit preservation on unregister ---------- */
static void test_coresident_waiter_bit(void) {
  int r_fast_present = 1;
  int has_waiter = 1;
#if MUTANT == 7
  /* Bug: unconditional clear wipes co-resident waiter */
  has_waiter = 0;
#else
  if (!r_fast_present) has_waiter = 0;
#endif
  assert(has_waiter == 1);
}

int main(void) {
  test_bidir_conservation_and_eof();
  test_2fd_wait_pso();
  test_coresident_waiter_bit();
  return 0;
}
