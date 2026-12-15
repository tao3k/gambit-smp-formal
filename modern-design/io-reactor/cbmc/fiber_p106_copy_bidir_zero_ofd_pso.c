/*
 * Program P106 (Stage M154 / Phase C207): CBMC 6.11 --mm pso Weak-Memory Model
 * Zero-OFD State-Packed Fused Copy / Bidirectional Copy & Linearizable Reusable
 * 2-FD Park Descriptor.
 *
 * ZERO pointer passing in concurrent harness (CBMC 6.11 PSO soundness).
 * Blue:     cbmc --mm pso --unwind 6 fiber_p106_copy_bidir_zero_ofd_pso.c         -> RC=0
 * Red 1..8: cbmc --mm pso --unwind 6 -DRED_MUTANT=k ...                           -> RC=10
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern int nondet_int(void);

#ifndef RED_MUTANT
#define RED_MUTANT 0
#endif

static void seq_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static void rel_fence(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static void acq_fence(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

/* Shared weak-memory globals (ZERO `&global` pointers passed across threads) */
static volatile int g_info_entry = 0;   /* w2info[8]: 0 = #f, >0 = fresh entryId */
static volatile int g_info_fast  = 0;   /* w2info[9]: 1 = C fast path */
static volatile int g_slot1      = 0;   /* fd1 slot[8/9] */
static volatile int g_slot2      = 0;   /* fd2 slot[8/9] */
static volatile int g_est        = 0;   /* 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY */
static volatile int g_claims     = 0;
static volatile int g_fk_payload = 0; /* deque slot payload */
static volatile int g_fk_ready   = 0; /* deque handoff flag */
static volatile int g_woke       = 0;
static volatile int g_park_done  = 0;
static volatile int g_resumed_ok = 0;
static volatile int g_reuse_done = 0;

/* Dekker lost-wakeup globals for 2-FD */
static volatile int g_fd1_gen    = 0;
static volatile int g_fd1_waiter = 0;
static volatile int g_park_saw_gen = -1;
static volatile int g_react_saw_w  = -1;

static int atomic_cas_est(int expected, int desired) {
  int prev;
  __CPROVER_atomic_begin();
  prev = g_est;
  if (prev == expected) {
    g_est = desired;
  }
  __CPROVER_atomic_end();
  return prev;
}

static int atomic_cas_slot1(int expected, int desired) {
  int prev;
  __CPROVER_atomic_begin();
  prev = g_slot1;
  if (prev == expected) {
    g_slot1 = desired;
  }
  __CPROVER_atomic_end();
  return prev;
}

static int atomic_cas_slot2(int expected, int desired) {
  int prev;
  __CPROVER_atomic_begin();
  prev = g_slot2;
  if (prev == expected) {
    g_slot2 = desired;
  }
  __CPROVER_atomic_end();
  return prev;
}

/* Core A: Parking scheduler stack for epoch 1 (entry = 1) */
static void core_a_park_epoch1(void) {
  int entry = 1;

#if RED_MUTANT == 1
  /* BUG (pre-P106 race): do NOT publish info[8..9] before est: 0->1 */
#else
  g_info_entry = entry;
  g_info_fast = 1;
#endif

  seq_fence(); /* SEQ_CST barrier of slot/est CAS */

  (void)atomic_cas_slot1(0, entry);
  (void)atomic_cas_slot2(0, entry);

  /* Dekker waiter publish + gen check on fd1 */
  g_fd1_waiter = 1;
#if RED_MUTANT != 7
  seq_fence();
#endif
  g_park_saw_gen = g_fd1_gen;

  if (atomic_cas_est(0, 1) == 0) {
#if RED_MUTANT == 1
    /* BUG: late write AFTER est: 0->1 (races with Core C resume!) */
    g_info_entry = entry;
    g_info_fast = 1;
#elif RED_MUTANT == 4
    /* BUG: Core A touches w2info after frc == 1 (clobbers reused descriptor!) */
    g_info_entry = 99;
#endif
  } else {
    /* Early wakeup path: rollback slots and clear info[8] */
    (void)atomic_cas_slot1(entry, 0);
    (void)atomic_cas_slot2(entry, 0);
    g_info_entry = 0;
  }
  rel_fence();
  g_park_done = 1;
}

/* Core B: Reactor fires on fd1, claims est: 1->2, hands off fk via deque */
static void core_b_reactor_wake(void) {
  g_fd1_gen = 1;
#if RED_MUTANT != 7
  seq_fence();
#endif
  g_react_saw_w = g_fd1_waiter;

  int e = g_slot1;
  if (e != 0) {
    if (atomic_cas_slot1(e, 0) == e) {
      if (atomic_cas_est(1, 2) == 1) {
        __CPROVER_atomic_begin();
        g_claims = g_claims + 1;
        __CPROVER_atomic_end();
        g_fk_payload = e;
#if RED_MUTANT != 2
        rel_fence();
#endif
        g_fk_ready = 1;
      } else {
        (void)atomic_cas_est(0, 3);
      }
    }
  }
}

/* Core C: Waking worker resumes fiber, reads w2info[8..9], clears zombie,
 * unregisters remaining slot, and reuses w2info for epoch 2. */
static void core_c_resume_and_reuse(void) {
  if (g_fk_ready == 1) {
#if RED_MUTANT != 2
    acq_fence();
#endif
    int payload = g_fk_payload;
    int e = g_info_entry;
    int fast = g_info_fast;
    /* Pre-publish linearizability & deque release/acquire handoff */
    assert(payload == 1);
    assert(e == 1);
    assert(fast == 1);
    assert(g_claims == 1);

#if RED_MUTANT == 3
    /* BUG: omit info[8]=0 clear -> zombie retention */
#else
    g_info_entry = 0;
#endif

    (void)atomic_cas_slot1(e, 0);
#if RED_MUTANT == 5
    /* BUG: omit unregister of slot2 -> dangling waiter leak on other FD */
#else
    (void)atomic_cas_slot2(e, 0);
#endif

    /* Zero zombie & clean slots immediately after wakeup cleanup */
    assert(g_info_entry == 0);
    assert(g_slot1 == 0);
    assert(g_slot2 == 0);
    g_woke = 1;

    /* Reuse w2info for epoch 2 with fresh entryId (2, or buggy constant 1) */
#if RED_MUTANT == 6
    int entry2 = 1; /* BUG: ABA constant entryId */
#else
    int entry2 = 2; /* Blue: fresh entryId per park */
#endif
    g_info_entry = entry2;
    g_info_fast = 1;
    seq_fence();
    (void)atomic_cas_slot2(0, entry2);
    /* Simulated delayed unregister from epoch 1 (entry == 1) must NOT wipe epoch 2 */
    (void)atomic_cas_slot2(1, 0);
    assert(g_slot2 == entry2);
    /* Clean up epoch 2 */
    (void)atomic_cas_slot2(entry2, 0);
    g_info_entry = 0;
    g_resumed_ok = 1;
    rel_fence();
    g_reuse_done = 1;
  }
}

int main(void) {
  /* Part 1: Concurrent 3-core weak-memory PSO verification of reusable w2info */
__CPROVER_ASYNC_1:
  core_a_park_epoch1();
__CPROVER_ASYNC_2:
  core_b_reactor_wake();
__CPROVER_ASYNC_3:
  core_c_resume_and_reuse();

  if (g_park_done == 1 && g_woke == 1 && g_reuse_done == 1) {
    acq_fence();
    /* Exclusivity: at most 1 worker ever claimed fk */
    assert(g_claims <= 1);
    /* Post-park: Core A never clobbered g_info_entry after reuse cleanup */
    assert(g_info_entry == 0);
    assert(g_resumed_ok == 1);
  }

  /* Dekker lost-wakeup impossibility on fd1 */
  if (g_park_saw_gen != -1 && g_react_saw_w != -1) {
    assert(!(g_park_saw_gen == 0 && g_react_saw_w == 0));
  }

  /* Part 2: State-packed bidirectional copy byte conservation & asymmetric EOF */
  int ab_read = 4096;
  int ab_rlen = 4096;
  int ab_written = 0;
  int ab_done = 0;

  int w1 = 1500;
  ab_written += w1;
  ab_rlen -= w1;
  assert(ab_written + ab_rlen == ab_read);

#if RED_MUTANT == 8
  /* BUG: premature EOF shutdown while ab_rlen > 0 drops buffered bytes */
  ab_done = 2;
#else
  ab_written += ab_rlen;
  ab_rlen = 0;
  ab_done = 2;
#endif
  if (ab_done == 2) {
    assert(ab_rlen == 0);
    assert(ab_written == ab_read);
  }

  return 0;
}
