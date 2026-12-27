/*
 * 1-to-1 CBMC 6.11 PSO Model for protocol (runtime / runtime):
 * 1) Active + parked home-P-core affinity routing (active cap=2, parked cap=8),
 * home-first cur_lifo swap, and end-of-batch SEQ_CST Dekker conditional wake
 * 2) Zero-hop inline affinity inbox switch in %io-park-edge-and-pop-c!
 * (tc==0 swap, tc!=0 rc=6 deferred pool commit, concurrent-steal rollback)
 * 3) Zero-poll non-interrupting C11 CAS semaphore fast path & slow-path gating
 *
 * Verify:
 * cbmc --mm pso --unwind 8 fiber_active_affinity_inline_inbox_sem_pso.c
 * Mutants (all 8 must fail):
 * MUTANT=1..8
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern void __CPROVER_assume(int);
extern void __CPROVER_fence(const char *, const char *, const char *,
                            const char *, const char *, const char *);

static inline void pso_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RWcumul");
}

/* ---------- Harness 1: End-of-batch Active+Parked Affinity Dekker (2 threads, PSO) ---------- */
static volatile uint32_t g_p_bits = 0u;      /* bit 1 = W1 parked */
static volatile int g_w1_inbox_cnt = 0;
static volatile int g_w1_woken = 0;
static volatile int g_w1_parked_missed = 0;

/* Explicit 2-thread PSO Dekker join check */
static volatile int d_done0 = 0;
static volatile int d_done1 = 0;

static void dekker_t0(void) {
  g_w1_inbox_cnt = 1;
#if MUTANT != 1
  pso_seq_cst();
#endif
  if ((g_p_bits & 2u) != 0u) {
    g_w1_woken = 1;
  }
  pso_seq_cst();
  d_done0 = 1;
}

static void dekker_t1(void) {
  g_p_bits = 2u;
  pso_seq_cst();
  if (g_w1_inbox_cnt == 0) {
    g_w1_parked_missed = 1;
  }
  pso_seq_cst();
  d_done1 = 1;
}

static void verify_dekker_no_lost_wake(void) {
  g_p_bits = 0u;
  g_w1_inbox_cnt = 0;
  g_w1_woken = 0;
  g_w1_parked_missed = 0;
  d_done0 = 0;
  d_done1 = 0;
__CPROVER_ASYNC_1:
  dekker_t0();
  dekker_t1();
  __CPROVER_assume(d_done0 == 1 && d_done1 == 1);
  pso_seq_cst();
  /* It must be impossible for W1 to park without seeing inbox AND T0 to miss waking W1 */
  assert(!(g_w1_parked_missed == 1 && g_w1_woken == 0));
}

/* ---------- Harness 2: Bounded Active Affinity Cap & Home-First Swap ---------- */
static void verify_active_cap_and_swap(void) {
  int own_parked = nondet_int();
  __CPROVER_assume(own_parked == 0 || own_parked == 1);
  int ib_cnt = nondet_int();
  __CPROVER_assume(ib_cnt >= 0 && ib_cnt <= 8);

  int can_route;
#if MUTANT == 2
  can_route = (ib_cnt < 8);
#else
  can_route = own_parked ? (ib_cnt < 8) : (ib_cnt < 2);
#endif
  if (!own_parked && ib_cnt >= 2) {
    /* Active/preempted owner must spill excess bursts to deque (no HOL pileup) */
    assert(!can_route);
  }
  if (own_parked && ib_cnt < 8) {
    assert(can_route);
  }

  /* Home-first cur_lifo swap task conservation */
  int wid = 0;
  int cur_lifo = 1; /* foreign P-core fiber currently in cur_lifo */
  int inbox_w1 = 0;
  int dq_w0 = 0;
  int incoming_own = 0; /* home fiber for W0 */
  int before_tasks = 1 + inbox_w1 + dq_w0;

  if (incoming_own == wid && cur_lifo == 1) {
#if MUTANT == 3
    /* Bug: overwrite cur_lifo without pushing old cur_lifo to inbox_w1 */
    cur_lifo = incoming_own;
#else
    inbox_w1 += 1;
    cur_lifo = incoming_own;
#endif
  }
  int after_tasks = 1 + inbox_w1 + dq_w0;
  assert(after_tasks == before_tasks + 1);
  assert(cur_lifo == wid);
}

/* ---------- Harness 3: %io-park-edge-and-pop-c! Inline Inbox Switch & Pool Commit ---------- */
static void verify_inline_inbox_park_and_pop(void) {
  int plen = nondet_int();
  __CPROVER_assume(plen >= 1 && plen <= 64);
  int saved_plen = plen;
  int ib_present = nondet_int();
  __CPROVER_assume(ib_present == 0 || ib_present == 1);
  int ib_has_tc = nondet_int();
  __CPROVER_assume(ib_has_tc == 0 || ib_has_tc == 1);

  int pool_committed = 0;
  int final_plen = plen;
  int out_code = 1;
  int did_direct_jump = 0;
  int tc_corrupt = 0;

  if (ib_present) {
    int ib_slow = 0;
#if MUTANT == 6
    ib_slow = 0; /* Bug: ignore tc != #f on inbox fiber */
#else
    if (ib_has_tc) ib_slow = 1;
#endif
    if (ib_slow) {
#if MUTANT != 4
      final_plen = saved_plen - 1;
      pool_committed = 1;
#endif
      out_code = 6;
    } else {
      /* Fused single-barrier pool swap: park consumes 1, popped fk recycles 1 => net 0 */
      final_plen = saved_plen;
      pool_committed = 1;
      did_direct_jump = 1;
      if (ib_has_tc) tc_corrupt = 1;
    }
  } else {
    /* Concurrent peer stole inbox & dq empty -> empty rollback must commit deferred pop */
#if MUTANT != 5
    final_plen = saved_plen - 1;
    pool_committed = 1;
#endif
    out_code = 7;
  }

  assert(pool_committed == 1);
  assert(tc_corrupt == 0);
  if (did_direct_jump) {
    assert(final_plen == saved_plen);
    assert(ib_has_tc == 0);
  } else {
    assert(final_plen == saved_plen - 1);
    assert(out_code == 6 || out_code == 7);
  }
}

/* ---------- Harness 4: Zero-Poll C11 CAS Semaphore Fast Path ---------- */
static void verify_sem_fast_cas(void) {
  int permits = nondet_int();
  __CPROVER_assume(permits >= 0 && permits <= 8);
  int closed = nondet_int();
  __CPROVER_assume(closed == 0 || closed == 1);
  int waiters = nondet_int();
  __CPROVER_assume(waiters == 0 || waiters == 1);
  /* Invariant: waiters == 1 => permits == 0 */
  __CPROVER_assume(!(waiters == 1 && permits > 0));

  int w = (permits << 2) | (closed << 1) | waiters;

  /* Test try_acquire(1) fast path */
  int acq_ok = 0;
  int w_after_acq = w;
#if MUTANT == 8
  /* Bug: drop (w & 3) == 0 check */
  if (w >= 4) { acq_ok = 1; w_after_acq = w - 4; }
#else
  if ((w & 3) == 0 && w >= 4) { acq_ok = 1; w_after_acq = w - 4; }
#endif
  if (acq_ok) {
    assert(closed == 0);
    assert(waiters == 0);
    assert(permits >= 1);
    assert((w_after_acq >> 2) == permits - 1);
  } else if (closed == 0 && waiters == 0 && permits >= 1) {
    assert(0); /* must succeed when open, uncontended, and permits >= 1 */
  }

  /* Test release(1) fast path */
  int rel_fast = 0;
  int w_after_rel = w;
#if MUTANT == 7
  /* Bug: drop (w & 3) == 0 check in release fast path */
  rel_fast = 1;
  w_after_rel = w + 4;
#else
  if ((w & 3) == 0) {
    rel_fast = 1;
    w_after_rel = w + 4;
  }
#endif
  if (rel_fast) {
    assert(closed == 0);
    assert(waiters == 0);
    assert((w_after_rel >> 2) == permits + 1);
  } else {
    assert(closed == 1 || waiters == 1);
  }
}

int main(void) {
  verify_dekker_no_lost_wake();
  verify_active_cap_and_swap();
  verify_inline_inbox_park_and_pop();
  verify_sem_fast_cas();
  return 0;
}
