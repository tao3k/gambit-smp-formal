/*
 * CBMC 6.11 PSO Memory-Model Verification Harness for -v2:
 * 1. Fused C r-sel-fast 4-state batch dispatch (0->3 / 1->2) under PSO
 * 2. Fused C %io-sel-reg-tcp4-c! Dekker (has_waiter |= 1 + r_gen == seen)
 * with prefix rollback & co-resident r-fast waiter preservation
 * 3. Stripe-locked close vs fused registration serialization (zero lost wake)
 * 4. 1..4 TCP select packed return-code & wraparound arithmetic
 *
 * Negative Mutants (-DMUTANT=1..7):
 * 1: Omit seq_cst fence between has_waiter |= 1 and r_gen load (Dekker reorder)
 * 2: Unconditionally clear has_waiter bit 0 on rollback/unreg (drops co-resident r-fast!)
 * 3: Skip prefix rollback when FD 1 early-aborts (leaves dangling rsel0!)
 * 4: Wake fk on 0->3 (EARLY_SIGNAL) in fused C r-sel-fast dispatch (double resume!)
 * 5: Drop CAS on 1->2 claim in fused C r-sel-fast dispatch (double wake across FD0 & FD1!)
 * 6: Skip closed check under stripe lock in %io-sel-reg-tcp4-c! (lost close wake!)
 * 7: Omit wraparound in %io-select-tcp4-poll-c! idx calculation (out-of-bounds!)
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

static inline void fence_sc(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}
static inline void fence_rel(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

/* ---------- Scenario 1: 2-FD Fused C Select Reg + Dekker + Dual Dispatch ---------- */
static volatile int g_slk0 = 0, g_slk1 = 0;
static volatile int g_rgen0 = 0, g_rgen1 = 0;
static volatile int g_hw0 = 0, g_hw1 = 0;
static volatile int g_rfast0 = 0;
static volatile int g_rsel0 = 0, g_rsel1 = 0;
static volatile int g_closed1 = 0;
static volatile int g_sel_state = 0; /* 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY */
static volatile int g_woken = 0;
static volatile int g_aborted = 0;
static volatile int g_ev0 = 0, g_ev1 = 0;
static volatile int g_t1_done = 0, g_t2_done = 0, g_t3_done = 0;

static void lock_fd(volatile int *lk) {
  int got = 0;
  __CPROVER_atomic_begin();
  if (*lk == 0) { *lk = 1; got = 1; }
  __CPROVER_atomic_end();
  __CPROVER_assume(got == 1);
}
static void unlock_fd(volatile int *lk) {
  fence_rel();
  *lk = 0;
}

static void claim_rsel_4state(void) {
#if MUTANT == 5
  int cur = g_sel_state;
  if (cur == 1) {
    g_sel_state = 2;
    __CPROVER_atomic_begin();
    g_woken++;
    __CPROVER_atomic_end();
  } else if (cur == 0) {
    g_sel_state = 3;
  }
#else
  for (int t = 0; t < 3; t++) {
    int won = 0;
    int early = 0;
    int stop = 0;
    __CPROVER_atomic_begin();
    int cur = g_sel_state;
    if (cur == 1) {
      g_sel_state = 2;
      won = 1;
    } else if (cur == 0) {
      g_sel_state = 3;
      early = 1;
    } else {
      stop = 1;
    }
    __CPROVER_atomic_end();
    if (won) {
      __CPROVER_atomic_begin();
      g_woken++;
      __CPROVER_atomic_end();
      break;
    }
    if (early) {
#if MUTANT == 4
      __CPROVER_atomic_begin();
      g_woken++;
      __CPROVER_atomic_end();
#endif
      break;
    }
    if (stop) break;
  }
#endif
}

static void unreg_fd0(void) {
  lock_fd(&g_slk0);
  if (g_rsel0) {
    g_rsel0 = 0;
#if MUTANT == 2
    g_hw0 = 0;
#else
    if (!g_rfast0) {
      g_hw0 = 0;
    }
#endif
  }
  unlock_fd(&g_slk0);
}

static void test_fused_tcp2_dekker_and_dispatch(void) {
  g_slk0 = 0; g_slk1 = 0;
  g_rgen0 = 0; g_rgen1 = 0;
  g_rfast0 = 1; /* co-resident direct reader on FD 0 */
  g_hw0 = 1; g_hw1 = 0;
  g_rsel0 = 0; g_rsel1 = 0;
  g_closed1 = 0;
  g_sel_state = 0;
  g_woken = 0; g_aborted = 0;
  g_ev0 = 0; g_ev1 = 0;
  g_t1_done = 0; g_t2_done = 0; g_t3_done = 0;

  /* Thread 1: producer on FD 1 (bumped r_gen1 + Dekker read of hw1) -> dispatch FD 1 */
  __CPROVER_ASYNC_1: {
    g_rgen1 = 1;
#if MUTANT != 1
    fence_sc();
#endif
    if (g_hw1) {
      lock_fd(&g_slk1);
      int had = g_rsel1;
      g_rsel1 = 0;
      g_hw1 = 0;
      unlock_fd(&g_slk1);
      if (had) claim_rsel_4state();
    }
    fence_rel();
    g_t1_done = 1;
  }

  /* Thread 2: optional producer on FD 0 -> dispatch FD 0 (wakes rfast0 + rsel0) */
  int fire0;
  __CPROVER_ASYNC_2: {
    if (fire0) {
      g_rgen0 = 1;
      fence_sc();
      if (g_hw0) {
        lock_fd(&g_slk0);
        int had = g_rsel0;
        g_rsel0 = 0;
        g_rfast0 = 0;
        g_hw0 = 0;
        unlock_fd(&g_slk0);
        if (had) claim_rsel_4state();
      }
    }
    fence_rel();
    g_t2_done = 1;
  }

  /* Thread 3: select fiber runs %io-sel-reg-tcp4-c! on FD0 & FD1 then CAS(0->1) */
  __CPROVER_ASYNC_3: {
    int ok = 1;
    /* Register FD 0 (seen=0) */
    lock_fd(&g_slk0);
    g_hw0 = 1;
#if MUTANT != 1
    fence_sc();
#endif
    if (g_rgen0 != 0) {
#if MUTANT == 2
      g_hw0 = 0;
#else
      if (!g_rfast0) g_hw0 = 0;
#endif
      ok = 0;
    } else {
      g_rsel0 = 1;
    }
    unlock_fd(&g_slk0);

    /* Register FD 1 (seen=0) */
    if (ok) {
      lock_fd(&g_slk1);
      g_hw1 = 1;
#if MUTANT != 1
      fence_sc();
#endif
      if (g_rgen1 != 0) {
        g_hw1 = 0;
        ok = 0;
      } else {
        g_rsel1 = 1;
      }
      unlock_fd(&g_slk1);
      if (!ok) {
#if MUTANT != 3
        unreg_fd0();
#endif
      }
    }

    if (!ok) {
      g_aborted = 1;
    } else {
      int parked = 0;
      __CPROVER_atomic_begin();
      if (g_sel_state == 0) {
        g_sel_state = 1;
        parked = 1;
      }
      __CPROVER_atomic_end();
      if (!parked) {
        g_aborted = 1;
        unreg_fd0();
        lock_fd(&g_slk1);
        if (g_rsel1) { g_rsel1 = 0; g_hw1 = 0; }
        unlock_fd(&g_slk1);
      }
    }
    fence_rel();
    g_t3_done = 1;
  }

  __CPROVER_assume(g_t1_done && g_t2_done && g_t3_done);
  fence_sc();

  /* Exact-once wake or abort (never lost, never double-woken, never aborted+woken) */
  assert(g_woken <= 1);
  assert(g_aborted || g_woken == 1);
  assert(!(g_aborted && g_woken > 0));
  /* If aborted cleanly, rsel0 must have been rolled back! */
  if (g_aborted) {
    assert(g_rsel0 == 0);
  }
}

/* ---------- Scenario 2: Co-resident r-fast preservation on rollback ---------- */
static void test_coresident_rollback(void) {
  g_slk0 = 0; g_slk1 = 0;
  g_rgen0 = 0; g_rgen1 = 1; /* FD 1 already advanced -> triggers prefix rollback on FD 0 */
  g_rfast0 = 1;
  g_hw0 = 1; g_hw1 = 0;
  g_rsel0 = 0; g_rsel1 = 0;

  lock_fd(&g_slk0);
  g_hw0 = 1;
  fence_sc();
  if (g_rgen0 == 0) g_rsel0 = 1;
  unlock_fd(&g_slk0);

  lock_fd(&g_slk1);
  g_hw1 = 1;
  fence_sc();
  int ok1 = (g_rgen1 == 0);
  if (!ok1) g_hw1 = 0;
  unlock_fd(&g_slk1);

  if (!ok1) {
#if MUTANT != 3
    unreg_fd0();
#endif
  }
  assert(g_rsel0 == 0);
  assert(g_rfast0 == 1 && g_hw0 == 1); /* co-resident direct reader NEVER loses has_waiter! */
}

/* ---------- Scenario 3: Close-vs-Register Stripe Serialization ---------- */
static void test_close_vs_reg(void) {
  g_slk1 = 0; g_closed1 = 0; g_rsel1 = 0; g_hw1 = 0;
  g_sel_state = 0; g_woken = 0; g_aborted = 0;
  g_t1_done = 0; g_t2_done = 0;

  __CPROVER_ASYNC_4: {
    g_closed1 = 1;
    fence_sc();
    lock_fd(&g_slk1);
    int had = g_rsel1;
    g_rsel1 = 0;
    g_hw1 = 0;
    unlock_fd(&g_slk1);
    if (had) claim_rsel_4state();
    fence_rel();
    g_t1_done = 1;
  }

  __CPROVER_ASYNC_5: {
    int ok = 1;
    lock_fd(&g_slk1);
#if MUTANT != 6
    if (g_closed1) {
      ok = 0;
    } else
#endif
    {
      g_hw1 = 1;
      g_rsel1 = 1;
    }
    unlock_fd(&g_slk1);
    if (!ok) {
      g_aborted = 1;
    } else {
      int parked = 0;
      __CPROVER_atomic_begin();
      if (g_sel_state == 0) { g_sel_state = 1; parked = 1; }
      __CPROVER_atomic_end();
      if (!parked) g_aborted = 1;
    }
    fence_rel();
    g_t2_done = 1;
  }

  __CPROVER_assume(g_t1_done && g_t2_done);
  fence_sc();
  assert(g_woken <= 1);
  assert(g_aborted || g_woken == 1);
}

/* ---------- Scenario 4: TCP4 Poll Wraparound & Encoding ---------- */
static void test_tcp4_encoding(void) {
  int k, start, step, n;
  __CPROVER_assume(k >= 1 && k <= 4);
  __CPROVER_assume(start >= 0 && start < k);
  __CPROVER_assume(step >= 0 && step < k);
  __CPROVER_assume(n >= 1 && n <= 4096);

  int idx = start + step;
#if MUTANT != 7
  if (idx >= k) idx -= k;
#endif
  assert(idx >= 0 && idx < k);

  int rc = (idx << 20) | n;
  assert(rc > 0);
  assert((rc >> 20) == idx);
  assert((rc & 0xfffff) == n);
}

int main(void) {
  test_fused_tcp2_dekker_and_dispatch();
  test_coresident_rollback();
  test_close_vs_reg();
  test_tcp4_encoding();
  return 0;
}
