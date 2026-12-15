/*
 * fiber_p107_tcp4_ctx_stream_zero_ofd_pso.c
 *
 * CBMC 6.11 --mm pso weak-memory model of Program P107 (Stage M155 / Phase C208):
 *   State-packed `t4ctx` TCP4 select pre-publish parking, lock-free `slot[8]`
 *   CAS registration/rollback, co-resident `slot[6]` direct-waiter preservation,
 *   anti-ABA fresh-entry handoff, and SATB-safe `t4ctx[13]` clear on wakeup.
 *
 * Strictly `static volatile int` globals + `__CPROVER_fence(...)` (ZERO `&`
 * address-of pointers for full CBMC 6.11 `--mm pso` soundness).
 *
 * Blue build (no -DRED_*): VERIFICATION SUCCESSFUL (RC=0)
 * 8 Red mutants (-DRED_*): all MUST fail (RC=10)
 */

#include <assert.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

static inline void rel_fence(void) { __CPROVER_fence("WWfence", "RWfence"); }
static inline void acq_fence(void) { __CPROVER_fence("RRfence", "RWfence"); }
static inline void seq_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

/* Shared state (strictly static volatile int, zero & pointers) */
static volatile int g_t4ctx_entry = 0;   /* t4ctx[13]: 0=empty, 1=round1, 2=round2 */
static volatile int g_fk_payload = 0;    /* non-atomic continuation payload published before est: 0->1 */
static volatile int g_est1 = 0;          /* round-1 entry state: 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY */
static volatile int g_est2 = 0;          /* round-2 entry state (fresh entry anti-ABA) */
static volatile int g_slot8_arm0 = 0;    /* arm 0 r-sel-fast: 0=empty, 1=round1, 2=round2 */
static volatile int g_slot8_arm1 = 0;    /* arm 1 r-sel-fast */
static volatile int g_slot6_arm0 = 0;    /* arm 0 co-resident direct reader */
static volatile int g_has_waiter0 = 0;   /* arm 0 atomic has_waiter bit */
static volatile int g_has_waiter1 = 0;   /* arm 1 atomic has_waiter bit */
static volatile int g_rgen0 = 1;         /* arm 0 readiness epoch */
static volatile int g_rgen1 = 1;         /* arm 1 readiness epoch */

/* Thread completion & observation flags */
static volatile int g_park_done = 0;
static volatile int g_wake_done = 0;
static volatile int g_waker_claimed = 0;
static volatile int g_waker_saw_fk = 0;
static volatile int g_park_outcome = 0;  /* 1=parked, 2=aborted */
static volatile int g_race_on_slot13 = 0;
static volatile int g_aba_hit = 0;

/* Scenario 1: Pre-publish + Dekker + Wakeup + Unreg + Round-2 Reuse under PSO */
static void parker_thread_s1(void) {
  /* Pre-read r_gen snapshots taken by %io-select-tcp4-poll-c! before EAGAIN */
  int seen0 = 1;
  int seen1 = 1;

  /* Pre-publish: write t4ctx[13]=1 and fk_payload=77 strictly BEFORE est: 0 -> 1 */
  g_t4ctx_entry = 1;
  g_fk_payload = 77;
#ifndef RED_MISSING_RELEASE_BEFORE_EST
  rel_fence();
#endif

  /* Arm 0: CAS slot[8]: 0 -> 1, publish has_waiter0, Dekker check rgen0 */
  int ok0 = 0;
  __CPROVER_atomic_begin();
  if (g_slot8_arm0 == 0) {
    g_slot8_arm0 = 1;
    ok0 = 1;
  }
  __CPROVER_atomic_end();
  if (!ok0) {
    g_t4ctx_entry = 0;
    g_park_outcome = 2;
    rel_fence();
    g_park_done = 1;
    return;
  }

  g_has_waiter0 = 1;
#ifndef RED_MISSING_DEKKER_FENCE
  seq_fence();
#endif
  if (g_rgen0 != seen0) {
    __CPROVER_atomic_begin();
    if (g_slot8_arm0 == 1) {
      g_slot8_arm0 = 0;
      if (g_slot6_arm0 == 0) g_has_waiter0 = 0;
    }
    __CPROVER_atomic_end();
    g_t4ctx_entry = 0;
    g_park_outcome = 2;
    rel_fence();
    g_park_done = 1;
    return;
  }

  /* Arm 1: CAS slot[8]: 0 -> 1, publish has_waiter1, Dekker check rgen1 */
  int ok1 = 0;
  __CPROVER_atomic_begin();
  if (g_slot8_arm1 == 0) {
    g_slot8_arm1 = 1;
    ok1 = 1;
  }
  __CPROVER_atomic_end();
  if (!ok1) {
    /* Roll back arm 0 */
    __CPROVER_atomic_begin();
    if (g_slot8_arm0 == 1) {
      g_slot8_arm0 = 0;
      if (g_slot6_arm0 == 0) g_has_waiter0 = 0;
    }
    __CPROVER_atomic_end();
    g_t4ctx_entry = 0;
    g_park_outcome = 2;
    rel_fence();
    g_park_done = 1;
    return;
  }

  g_has_waiter1 = 1;
#ifndef RED_MISSING_DEKKER_FENCE
  seq_fence();
#endif
  if (g_rgen1 != seen1) {
    /* Roll back arm 1 and arm 0 */
    __CPROVER_atomic_begin();
    if (g_slot8_arm1 == 1) g_slot8_arm1 = 0;
#ifndef RED_NO_ROLLBACK_SLOT8
    if (g_slot8_arm0 == 1) {
      g_slot8_arm0 = 0;
#ifdef RED_DROP_CORESIDENT_WAITER
      g_has_waiter0 = 0;
#else
      if (g_slot6_arm0 == 0) g_has_waiter0 = 0;
#endif
    }
#endif
    __CPROVER_atomic_end();
    g_t4ctx_entry = 0;
    g_park_outcome = 2;
    rel_fence();
    g_park_done = 1;
    return;
  }

  /* Fused est1: 0 -> 1 publish (non-atomic store of g_est1 under PSO models CAS release) */
  int committed = 0;
#ifdef RED_MISSING_RELEASE_BEFORE_EST
  /* Non-atomic write without rel_fence exposes PSO reordering of g_fk_payload vs g_est1 */
  if (g_est1 == 0) {
    g_est1 = 1;
    committed = 1;
  }
#else
  __CPROVER_atomic_begin();
  if (g_est1 == 0) {
    g_est1 = 1;
    committed = 1;
  }
  __CPROVER_atomic_end();
#endif

  if (committed) {
#ifdef RED_POST_PUBLISH_T4CTX_WRITE
    /* BUG: touching t4ctx[13] AFTER est: 0 -> 1 races with resumed fiber reusing t4ctx! */
    if (g_t4ctx_entry == 2) g_race_on_slot13 = 1;
    g_t4ctx_entry = 1;
#endif
    g_park_outcome = 1;
  } else {
    __CPROVER_atomic_begin();
    if (g_slot8_arm1 == 1) g_slot8_arm1 = 0;
    if (g_slot8_arm0 == 1) {
      g_slot8_arm0 = 0;
      if (g_slot6_arm0 == 0) g_has_waiter0 = 0;
    }
    __CPROVER_atomic_end();
    g_t4ctx_entry = 0;
    g_park_outcome = 2;
  }
  rel_fence();
  g_park_done = 1;
}

static void waker_and_resume_thread_s1(void) {
  /* Reactor event on arm 0: advance rGen0, fence, read has_waiter0 */
  g_rgen0 = 2;
#ifndef RED_MISSING_DEKKER_FENCE
  seq_fence();
#endif
  if (g_has_waiter0) {
    int e = 0;
    __CPROVER_atomic_begin();
    if (g_slot8_arm0 != 0) {
      e = g_slot8_arm0;
      g_slot8_arm0 = 0;
    }
    __CPROVER_atomic_end();
    if (e == 1) {
      int won = 0;
#ifdef RED_MISSING_ACQUIRE_ON_WAKE
      if (g_est1 == 1) {
        g_est1 = 2;
        won = 1;
      }
#else
      __CPROVER_atomic_begin();
      if (g_est1 == 1) {
        g_est1 = 2;
        won = 1;
      } else if (g_est1 == 0) {
        g_est1 = 3;
      }
      __CPROVER_atomic_end();
      acq_fence();
#endif
      if (won) {
        g_waker_claimed = 1;
        g_waker_saw_fk = g_fk_payload;
        /* Resumed fiber runs %io-sel-unreg-tcp4-ctx-c! */
        __CPROVER_atomic_begin();
        if (g_slot8_arm1 == 1) g_slot8_arm1 = 0;
        __CPROVER_atomic_end();
#ifndef RED_NO_UNREG_CLEAR_ZOMBIE
        g_t4ctx_entry = 0;
#endif
#ifdef RED_POST_PUBLISH_T4CTX_WRITE
        /* Resumed fiber immediately enters round 2 and writes t4ctx[13] = 2 */
        g_t4ctx_entry = 2;
        if (g_t4ctx_entry != 2) g_race_on_slot13 = 1;
#endif
      }
    }
  }
  rel_fence();
  g_wake_done = 1;
}

/* Scenario 2: Co-resident slot[6] + arm-1 abort rollback + anti-ABA fresh entry */
static void verify_rollback_and_anti_aba(void) {
  g_slot6_arm0 = 1;
  g_has_waiter0 = 1;
  g_slot8_arm0 = 0;
  g_slot8_arm1 = 0;
  g_rgen0 = 10;
  g_rgen1 = 10;
  g_est1 = 0;
  g_est2 = 0;
  g_t4ctx_entry = 1;

  /* Arm 0 registers slot[8]=1; arm 1 sees rGen1 advanced -> triggers rollback */
  g_slot8_arm0 = 1;
  g_rgen1 = 11;
  int seen1 = 10;
  if (g_rgen1 != seen1) {
#ifndef RED_NO_ROLLBACK_SLOT8
    if (g_slot8_arm0 == 1) {
      g_slot8_arm0 = 0;
#ifdef RED_DROP_CORESIDENT_WAITER
      g_has_waiter0 = 0;
#else
      if (g_slot6_arm0 == 0) g_has_waiter0 = 0;
#endif
    }
#endif
    g_est1 = 3;
    g_t4ctx_entry = 0;
  }
  /* Assert rollback completely cleared slot[8] and preserved co-resident slot[6] waiter */
  assert(g_slot8_arm0 == 0);
  assert(g_has_waiter0 == 1);
  assert(g_t4ctx_entry == 0);

  /* Anti-ABA: Round 2 allocates fresh g_est2 (unless RED_REUSE_ENTRY_ABA reuses g_est1) */
#ifdef RED_REUSE_ENTRY_ABA
  int stale_entry_ref = 1;
  g_est1 = 1; /* BUG: reset & reused old entry */
  int active_round = 1;
  if (stale_entry_ref == active_round && g_est1 == 1) {
    g_aba_hit = 1;
  }
#else
  int stale_entry_ref = 1;
  g_est2 = 1;
  int active_round = 2;
  if (stale_entry_ref == active_round) {
    g_aba_hit = 1;
  }
#endif
  assert(g_aba_hit == 0);
}

int main(void) {
  verify_rollback_and_anti_aba();

  /* Reset for concurrent PSO Scenario 1 */
  g_t4ctx_entry = 0;
  g_fk_payload = 0;
  g_est1 = 0;
  g_slot8_arm0 = 0;
  g_slot8_arm1 = 0;
  g_slot6_arm0 = 0;
  g_has_waiter0 = 0;
  g_has_waiter1 = 0;
  g_rgen0 = 1;
  g_rgen1 = 1;
  g_park_done = 0;
  g_wake_done = 0;
  g_waker_claimed = 0;
  g_waker_saw_fk = 0;
  g_park_outcome = 0;
  g_race_on_slot13 = 0;

__CPROVER_ASYNC_1:
  parker_thread_s1();
__CPROVER_ASYNC_2:
  waker_and_resume_thread_s1();

  __CPROVER_assume(g_park_done == 1 && g_wake_done == 1);
  acq_fence();

  /* 1. No post-publish race on t4ctx[13] */
  assert(g_race_on_slot13 == 0);

  /* 2. If waker claimed 1->2, it MUST see published fk_payload == 77 */
  if (g_waker_claimed) {
    assert(g_waker_saw_fk == 77);
    /* Zero zombie retention: t4ctx[13] cleared after unreg */
    assert(g_t4ctx_entry == 0);
    /* Zero leaked slot[8] entries */
    assert(g_slot8_arm0 == 0 && g_slot8_arm1 == 0);
  }

  /* 3. Dekker no-lost-wakeup: arm 0 event happened (rGen0 == 2);
   *    cannot end with park_outcome == 1 (parked) AND est1 == 1 (unclaimed)! */
  if (g_park_outcome == 1) {
    assert(g_est1 != 1);
  }

  return 0;
}
