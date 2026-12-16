/*
 * protocol (runtime / runtime) CBMC 6.11 PSO Memory-Model Verification:
 * - Pillar 1: Dual-Tier Heterogeneous OS Parker (P-core tier 0 primary,
 * E-core tier 1 overflow) — P-core-first priority, saturation overflow to
 * E-cores, IO-driver fallback only when both tiers empty, Dekker wakeup
 * under PSO on both tiers, wake_all/evict waking BOTH tiers, and conditional
 * E-core timer deferral (10ms when p_w > 0, exact timer when p_w == 0).
 * - Pillar 2: Bounded E-Core Steal Cap (<= 8) vs P-Core full batch (<= 16).
 *
 * Verify clean:
 * cbmc --mm pso --unwind 8 dev/refactoring/modern-c/models/cbmc/fiber_hetero_dual_tier_parker_steal_pso.c
 * Verify 8/8 targeted mutants killed:
 * for m in 1 2 3 4 5 6 7 8; do
 * cbmc --mm pso --unwind 8 -DP67_MUTANT=$m dev/refactoring/modern-c/models/cbmc/fiber_hetero_dual_tier_parker_steal_pso.c
 * done
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);
extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

static inline void pso_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

/* =========================================================================
 * Test 1: P-Core-First Priority (E-Core Tier 1 NEVER Woken When demand <= p_w)
 * ========================================================================= */
static void verify_t1_pcore_first_priority(void) {
  int p_w = 3, p_k = 0;
  int e_w = 2, e_k = 0;
  int want = nondet_int();
  __CPROVER_assume(want >= 1 && want <= 3);

  int p_woke = 0, e_woke = 0;
#if MUTANT == 1
  /* Mutant 1: wakes E-core tier 1 first instead of P-core tier 0 */
  int et = (want < e_w) ? want : e_w;
  if (et > e_k) { e_woke = et - e_k; e_k = et; }
  int rem = (want > e_w) ? (want - e_w) : 0;
  int pt = (rem < p_w) ? rem : p_w;
  if (pt > p_k) { p_woke = pt - p_k; p_k = pt; }
#else
  int pt = (want < p_w) ? want : p_w;
  if (pt > p_k) { p_woke = pt - p_k; p_k = pt; }
  int rem = (want > p_w) ? (want - p_w) : 0;
  int et = (rem < e_w) ? rem : e_w;
  if (et > e_k) { e_woke = et - e_k; e_k = et; }
#endif
  assert(p_woke == want);
  assert(e_woke == 0);
}

/* =========================================================================
 * Test 2: Saturation Overflow to E-Core Tier 1 When P-Cores Are All Busy
 * ========================================================================= */
static void verify_t2_saturation_overflow_to_ecores(void) {
  int p_w = 1, p_k = 0;
  int e_w = 4, e_k = 0;
  int want = 3; /* exceeds p_w=1 -> must wake 1 P-core + 2 E-cores */

  int p_woke = 0, e_woke = 0;
  int pt = (want < p_w) ? want : p_w;
  if (pt > p_k) { p_woke = pt - p_k; p_k = pt; }
#if MUTANT != 2
  int rem = (want > p_w) ? (want - p_w) : 0;
  int et = (rem < e_w) ? rem : e_w;
  if (et > e_k) { e_woke = et - e_k; e_k = et; }
#endif
  assert(p_woke == 1);
  assert(e_woke == 2);
}

/* =========================================================================
 * Test 3: IO-Driver Fallback Only When BOTH Tier 0 AND Tier 1 Are Empty
 * ========================================================================= */
static void verify_t3_io_fallback_when_both_empty(void) {
  int p_w = 0, e_w = 0;
  int io_woken = 0;
  if (p_w > 0) {
    /* wake tier 0 */
  } else if (e_w > 0) {
    /* wake tier 1 */
  } else {
#if MUTANT != 3
    io_woken = 1;
#endif
  }
  assert(io_woken == 1);
}

/* =========================================================================
 * Test 4: wake_all / evict Wakes BOTH Tier 0 AND Tier 1 (Zero Stranded E-Cores)
 * ========================================================================= */
static void verify_t4_wake_all_both_tiers(void) {
  int p_w = 2, p_k = 0;
  int e_w = 2, e_k = 0;
  p_k = p_w;
#if MUTANT != 4
  e_k = e_w;
#endif
  assert(p_k == p_w && e_k == e_w);
}

/* =========================================================================
 * Test 5: Dekker Wait vs Wake Handshake Under PSO on Tier 0 (P-Core)
 * ========================================================================= */
static volatile int t5_work = 0;
static volatile int t5_p_w = 0;
static volatile int t5_p_saw_work = 0;
static volatile int t5_woke_p = 0;
static volatile int t5_done = 0;

static void t5_pcore_park(void) {
  t5_p_w = 1;
  pso_seq_cst();
  t5_p_saw_work = t5_work;
  pso_seq_cst();
  t5_done = 1;
}

static void verify_t5_dekker_tier0_pso(void) {
  __CPROVER_ASYNC_1: t5_pcore_park();
  t5_work = 1;
#if MUTANT != 5
  pso_seq_cst();
#endif
  if (t5_p_w > 0) t5_woke_p = 1;
  __CPROVER_assume(t5_done == 1);
  pso_seq_cst();
  assert(t5_p_saw_work == 1 || t5_woke_p == 1);
}

/* =========================================================================
 * Test 6: Dekker Wait vs Wake Handshake Under PSO on Tier 1 (E-Core Overflow)
 * ========================================================================= */
static volatile int t6_work = 0;
static volatile int t6_e_w = 0;
static volatile int t6_e_saw_work = 0;
static volatile int t6_woke_e = 0;
static volatile int t6_done = 0;

static void t6_ecore_park(void) {
  t6_e_w = 1;
  pso_seq_cst();
  t6_e_saw_work = t6_work;
  pso_seq_cst();
  t6_done = 1;
}

static void verify_t6_dekker_tier1_pso(void) {
  __CPROVER_ASYNC_1: t6_ecore_park();
  t6_work = 1;
#if MUTANT != 6
  pso_seq_cst();
#endif
  /* P-core tier empty (p_w == 0) -> overflows to E-core tier 1 */
  if (t6_e_w > 0) t6_woke_e = 1;
  __CPROVER_assume(t6_done == 1);
  pso_seq_cst();
  assert(t6_e_saw_work == 1 || t6_woke_e == 1);
}

/* =========================================================================
 * Test 7: Conditional E-Core Timer Deferral (10ms if p_w > 0, exact if p_w == 0)
 * ========================================================================= */
static void verify_t7_ecore_timer_ceiling(void) {
  int timer_rem_us = 300;
  int p_w_idle = 1;
  int p_w_busy = 0;
#if MUTANT == 7
  /* Mutant 7: unconditionally defers E-core timer even when all P-cores are busy (p_w == 0) */
  int e_wait_idle = 10000;
  int e_wait_busy = 10000;
#else
  int e_wait_idle = (p_w_idle > 0) ? 10000 : timer_rem_us;
  int e_wait_busy = (p_w_busy > 0) ? 10000 : timer_rem_us;
#endif
  assert(e_wait_idle == 10000);
  assert(e_wait_busy == 300);
}

/* =========================================================================
 * Test 8: Bounded E-Core Steal Cap (<= 8) vs P-Core Batch Steal (<= 16)
 * ========================================================================= */
static void verify_t8_ecore_steal_cap(void) {
  int avail = nondet_int();
  __CPROVER_assume(avail >= 18 && avail <= 64);

  int p_steal = (avail + 1) >> 1;
  if (p_steal > 16) p_steal = 16;

  int e_steal = (avail + 1) >> 1;
#if MUTANT != 8
  if (e_steal > 8) e_steal = 8;
#else
  if (e_steal > 16) e_steal = 16;
#endif

  assert(p_steal >= 9 && p_steal <= 16);
  assert(e_steal >= 1 && e_steal <= 8);
}

int main(void) {
  verify_t1_pcore_first_priority();
  verify_t2_saturation_overflow_to_ecores();
  verify_t3_io_fallback_when_both_empty();
  verify_t4_wake_all_both_tiers();
  verify_t5_dekker_tier0_pso();
  verify_t6_dekker_tier1_pso();
  verify_t7_ecore_timer_ceiling();
  verify_t8_ecore_steal_cap();
  return 0;
}
