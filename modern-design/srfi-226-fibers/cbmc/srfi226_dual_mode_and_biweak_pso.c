/*
 * CBMC PSO Weak-Memory Verification of SRFI 226:
 *   1. Dual-mode (C-compiled `___srfi226_cas_word` + interpreted/mixed
 *      `##unchecked-structure-cas!` / `___gc_slot_cas_barrier`) lock-free
 *      `%one-shot-cell` linearizability across concurrent threads under PSO
 *      (`lib/srfi/226/impl-state-cells.scm`, `include/_gambit/gvm_operations_objects.h.in`).
 *   2. Concurrent `%osc-clear-consumed!` atomic release + Yuasa SATB logging
 *      racing against `one-shot-continuation-marks` (`st1 -> marks -> prefix ->
 *      seq_cst -> st2`) under PSO (`0` torn snapshots, `0` missed SATB edges).
 *   3. Bi-weak (`weak-keys: #t weak-values: #t`) `%gthread->srfi-table` +
 *      `%tc-state` live-carrier anchor + `%finalize-srfi-thread-exit!` edge
 *      severing (`lib/srfi/226/impl-threads.scm`, `impl-state-types.scm`).
 *
 * Verified with: `cbmc --mm pso --bounds-check --unwind 6`
 *
 * Adversarial Mutants (all 5 MUST be killed with rc=10):
 *   -DMUTANT_INTERP_NONATOMIC_CAS              : pre-fix non-atomic `ref + set!` fallback
 *   -DMUTANT_DISJOINT_INTERP_MUTEX_VS_HW_CAS   : separate Scheme mutex vs compiled HW CAS
 *   -DMUTANT_INTERP_CLEAR_DROP_SATB_OR_TORN    : clear before CAS or omit SATB barrier
 *   -DMUTANT_WEAK_KEYS_ONLY_CYCLE_LEAK         : pre-fix `weak-keys: #t` strong-value cycle
 *   -DMUTANT_SKIP_EXIT_GTHREAD_SEVER           : omit `%finalize-srfi-thread-exit!` severing
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

enum {
  OSC_LIVE     = 0,
  OSC_CONSUMED = 1,
  OSC_PROMOTED = 2,
  SLOT_LIVE    = 10,
  SLOT_CLEARED = 0
};

static volatile int g_osc_state;
static volatile int g_osc_prefix;
static volatile int g_osc_marks;
static volatile int g_satb_active;
static volatile int g_satb_logged_prefix;
static volatile int g_satb_logged_marks;
static volatile int g_interp_mutex;
static volatile int g_compiled_done;
static volatile int g_compiled_won;
static volatile int g_interp_won;

#define ATOMIC_LOAD_ACQUIRE(dst, lval) \
  do { \
    __CPROVER_atomic_begin(); \
    (dst) = (lval); \
    __CPROVER_atomic_end(); \
    __CPROVER_fence("RRfence", "RWfence"); \
  } while (0)

#define ATOMIC_STORE_RELEASE(lval, val) \
  do { \
    __CPROVER_fence("WWfence", "RWfence"); \
    __CPROVER_atomic_begin(); \
    (lval) = (val); \
    __CPROVER_atomic_end(); \
  } while (0)

#define FULL_SEQ_CST_FENCE() \
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")

#define ATOMIC_CAS_SEQ_CST(prev_out, lval, expected, desired) \
  do { \
    FULL_SEQ_CST_FENCE(); \
    __CPROVER_atomic_begin(); \
    (prev_out) = (lval); \
    if ((prev_out) == (expected)) { \
      (lval) = (desired); \
    } \
    __CPROVER_atomic_end(); \
    FULL_SEQ_CST_FENCE(); \
  } while (0)

/* Compiled thread executing `___srfi226_cas_word(&___f[1], LIVE, CONSUMED)` +
 * `%osc-clear-consumed!` under PSO. */
static void compiled_claimer_thread(void) {
  int prev = -1;
  ATOMIC_CAS_SEQ_CST(prev, g_osc_state, OSC_LIVE, OSC_CONSUMED);
  if (prev == OSC_LIVE) {
    int satb;
    g_compiled_won = 1;
    ATOMIC_LOAD_ACQUIRE(satb, g_satb_active);
#ifdef MUTANT_INTERP_CLEAR_DROP_SATB_OR_TORN
    /* Buggy: skip Yuasa SATB logging on consumed cell clear! */
    (void)satb;
#else
    if (satb != 0) {
      ATOMIC_STORE_RELEASE(g_satb_logged_prefix, 1);
      ATOMIC_STORE_RELEASE(g_satb_logged_marks, 1);
    }
#endif
    ATOMIC_STORE_RELEASE(g_osc_prefix, SLOT_CLEARED);
    ATOMIC_STORE_RELEASE(g_osc_marks, SLOT_CLEARED);
  }
  ATOMIC_STORE_RELEASE(g_compiled_done, 1);
}

/* Scenario 1: Compiled thread vs Interpreted thread racing on shared `%one-shot-cell`. */
static void verify_scenario1_dual_mode_claim_race(void) {
  int satb_choice = nondet_int();
  int interp_prev = -1;
  int done = 0;
  __CPROVER_assume(satb_choice == 0 || satb_choice == 1);

  g_osc_state = OSC_LIVE;
  g_osc_prefix = SLOT_LIVE;
  g_osc_marks = SLOT_LIVE;
  g_satb_active = satb_choice;
  g_satb_logged_prefix = 0;
  g_satb_logged_marks = 0;
  g_interp_mutex = 0;
  g_compiled_done = 0;
  g_compiled_won = 0;
  g_interp_won = 0;
  FULL_SEQ_CST_FENCE();

  __CPROVER_ASYNC_1: compiled_claimer_thread();

#if defined(MUTANT_INTERP_NONATOMIC_CAS)
  /* Pre-fix `impl-state-cells.scm:46-50` bug: non-atomic `ref` then `set!`. */
  interp_prev = g_osc_state;
  if (interp_prev == OSC_LIVE) {
    g_osc_state = OSC_CONSUMED;
    g_interp_won = 1;
  }
#elif defined(MUTANT_DISJOINT_INTERP_MUTEX_VS_HW_CAS)
  /* Flawed fix: Scheme mutex in interpreted branch does NOT synchronize with
   * compiled callers executing lock-free hardware CAS! */
  {
    int mprev = 1;
    ATOMIC_CAS_SEQ_CST(mprev, g_interp_mutex, 0, 1);
    if (mprev == 0) {
      interp_prev = g_osc_state;
      if (interp_prev == OSC_LIVE) {
        g_osc_state = OSC_CONSUMED;
        g_interp_won = 1;
      }
      ATOMIC_STORE_RELEASE(g_interp_mutex, 0);
    }
  }
#else
  /* Hardened fix: `(##unchecked-structure-cas! cell CONSUMED LIVE 1 #f #f)`
   * (`___gc_slot_cas_barrier` -> `___COMPARE_AND_SWAP_WORD` on `&___f[1]`). */
  ATOMIC_CAS_SEQ_CST(interp_prev, g_osc_state, OSC_LIVE, OSC_CONSUMED);
  if (interp_prev == OSC_LIVE) {
    int satb;
    g_interp_won = 1;
    ATOMIC_LOAD_ACQUIRE(satb, g_satb_active);
    if (satb != 0) {
      int old_p = -1;
      int old_m = -1;
      ATOMIC_STORE_RELEASE(g_satb_logged_prefix, 1);
      ATOMIC_STORE_RELEASE(g_satb_logged_marks, 1);
      ATOMIC_CAS_SEQ_CST(old_p, g_osc_prefix, SLOT_LIVE, SLOT_CLEARED);
      ATOMIC_CAS_SEQ_CST(old_m, g_osc_marks, SLOT_LIVE, SLOT_CLEARED);
    } else {
      int old_p = -1;
      int old_m = -1;
      ATOMIC_CAS_SEQ_CST(old_p, g_osc_prefix, SLOT_LIVE, SLOT_CLEARED);
      ATOMIC_CAS_SEQ_CST(old_m, g_osc_marks, SLOT_LIVE, SLOT_CLEARED);
    }
  }
#endif

  ATOMIC_LOAD_ACQUIRE(done, g_compiled_done);
  __CPROVER_assume(done == 1);

  /* Exactly one winner across compiled and interpreted SMP callers! */
  assert(g_compiled_won + g_interp_won == 1);
  assert(g_osc_state == OSC_CONSUMED);
  assert(g_osc_prefix == SLOT_CLEARED);
  assert(g_osc_marks == SLOT_CLEARED);
  if (satb_choice != 0) {
    assert(g_satb_logged_prefix == 1);
    assert(g_satb_logged_marks == 1);
  }
}

/* Scenario 2: Concurrent `one-shot-continuation-marks` inspection vs consumption under PSO. */
static void verify_scenario2_concurrent_marks_inspection(void) {
  int st1 = -1;
  int st2 = -1;
  int m = -1;
  int p = -1;
  int done = 0;

  g_osc_state = OSC_LIVE;
  g_osc_prefix = SLOT_LIVE;
  g_osc_marks = SLOT_LIVE;
  g_satb_active = 1;
  g_satb_logged_prefix = 0;
  g_satb_logged_marks = 0;
  g_compiled_done = 0;
  g_compiled_won = 0;
  FULL_SEQ_CST_FENCE();

  __CPROVER_ASYNC_1: compiled_claimer_thread();

  ATOMIC_LOAD_ACQUIRE(st1, g_osc_state);
  if (st1 != OSC_CONSUMED) {
    ATOMIC_LOAD_ACQUIRE(m, g_osc_marks);
    ATOMIC_LOAD_ACQUIRE(p, g_osc_prefix);
    FULL_SEQ_CST_FENCE();
    ATOMIC_LOAD_ACQUIRE(st2, g_osc_state);
    if (!(st1 == OSC_LIVE && st2 == OSC_CONSUMED)) {
      /* Must never expose torn (marks != prefix) snapshot! */
      assert(m == p);
      assert(m == SLOT_LIVE);
    }
  }

  ATOMIC_LOAD_ACQUIRE(done, g_compiled_done);
  __CPROVER_assume(done == 1);
  assert(g_satb_logged_prefix == 1);
  assert(g_satb_logged_marks == 1);
}

/* Scenario 3: Bi-weak `%gthread->srfi-table` + `%tc-state` live-carrier anchor +
 * `%finalize-srfi-thread-exit!` edge severing across all lifecycle states. */
static void verify_scenario3_biweak_thread_gc_closure(void) {
  int thread_terminated = nondet_int();
  int abrupt_kill = nondet_int();
  int caller_holds_sthr = nondet_int();
  __CPROVER_assume(thread_terminated == 0 || thread_terminated == 1);
  __CPROVER_assume(abrupt_kill == 0 || abrupt_kill == 1);
  __CPROVER_assume(caller_holds_sthr == 0 || caller_holds_sthr == 1);
  if (thread_terminated == 0) {
    __CPROVER_assume(abrupt_kill == 0);
  }

  int gthr_live = (thread_terminated == 0) ? 1 : 0;
  int tc_anchors_sthr = (gthr_live != 0) ? 1 : 0;
  int impl_holds_gthr = 1;

  if (thread_terminated != 0 && abrupt_kill == 0) {
#ifdef MUTANT_SKIP_EXIT_GTHREAD_SEVER
    /* Buggy: retain `impl->gambit_thread = gthr` after thread exits! */
    impl_holds_gthr = 1;
#else
    /* Hardened `%finalize-srfi-thread-exit!`: severs `impl->gthread` and `%tc-state`. */
    impl_holds_gthr = 0;
    tc_anchors_sthr = 0;
#endif
  }

#ifdef MUTANT_WEAK_KEYS_ONLY_CYCLE_LEAK
  /* Pre-fix `weak-keys: #t` table marks value `sthr` strongly from global root! */
  int sthr_marked = 1;
#else
  /* Hardened `weak-keys: #t weak-values: #t`: neither key nor value marked by table. */
  int sthr_marked = (caller_holds_sthr != 0 || (gthr_live != 0 && tc_anchors_sthr != 0)) ? 1 : 0;
#endif

  int gthr_and_closure_marked =
    (gthr_live != 0 || (sthr_marked != 0 && impl_holds_gthr != 0)) ? 1 : 0;

  if (gthr_live != 0) {
    /* Live thread MUST retain its SRFI 226 wrapper & thread-local storage across GC! */
    assert(sthr_marked == 1);
  }
  if (thread_terminated != 0 && abrupt_kill == 0) {
    /* Normal thread exit MUST reclaim native gthread & 37 KiB closure payload even
     * when caller still retains `sthr` after `thread-join!`! */
    assert(gthr_and_closure_marked == 0);
  }
  if (thread_terminated != 0 && caller_holds_sthr == 0) {
    /* Even after abrupt termination, dropping `sthr` MUST reclaim the entire
     * `gthr <-> sthr` cycle in a single GC! */
    assert(sthr_marked == 0);
    assert(gthr_and_closure_marked == 0);
  }
}

int main(void) {
  int scenario = nondet_int();
  __CPROVER_assume(scenario >= 1 && scenario <= 3);
  if (scenario == 1) {
    verify_scenario1_dual_mode_claim_race();
  } else if (scenario == 2) {
    verify_scenario2_concurrent_marks_inspection();
  } else {
    verify_scenario3_biweak_thread_gc_closure();
  }
  return 0;
}
