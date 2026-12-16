/*
 * 1-to-1 CBMC 6.11 PSO Model for protocol (runtime / runtime):
 * 1) 2-Thread PSO Dekker Handshake for Zero-Wake Awake-Owner Inbox Routing:
 * - Driver reads relaxed pm_free (seeing owner P1 awake), pushes task to P1's inbox
 * (SEQ_CST), and executes end-of-batch SEQ_CST (routed_mask & p_bits) wake check.
 * - Concurrently, P1 publishes parked bit in p_bits (SEQ_CST) and checks own inbox
 * (SEQ_CST). Proves ZERO lost wakeup under PSO even when P1 parks mid-batch!
 * 2) 3-Tier Elastic Batch Dispatch Soft-Cap (`active_p < half_p` ramp vs `>= half_p`
 * zero parked-core wake + awake-owner affinity + local coalescing).
 * 3) Unified Elastic Sleeper Wakeup (`fiber_io_wake_sleeper_elastic`) hysteresis
 * (`backlog < 3 && active_p >= half_p` -> 0 wake; `backlog >= 3` -> burst expand;
 * `active_p < half_p && backlog >= 1` -> fast ramp).
 * 4) End-of-Batch Elastic Surplus Wakeup (`woken >= 3 ? 1: 0`).
 *
 * Verify:
 * cbmc --mm pso --unwind 8 fiber_elastic_io_concurrency_softcap_pso.c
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

static inline int half_p_of(int pc) {
  return (pc > 1) ? ((pc + 1) >> 1) : 1;
}

static inline int popcount8(uint32_t m) {
  return (int)(((m >> 0) & 1u) + ((m >> 1) & 1u) + ((m >> 2) & 1u) + ((m >> 3) & 1u) +
               ((m >> 4) & 1u) + ((m >> 5) & 1u) + ((m >> 6) & 1u) + ((m >> 7) & 1u));
}

static inline int first_set_bit8(uint64_t m) {
  if (m & 1ULL) return 0;
  if (m & 2ULL) return 1;
  if (m & 4ULL) return 2;
  if (m & 8ULL) return 3;
  if (m & 16ULL) return 4;
  if (m & 32ULL) return 5;
  if (m & 64ULL) return 6;
  if (m & 128ULL) return 7;
  return -1;
}

/* ---------- Harness 1: 2-Thread PSO Dekker Awake-Owner Route vs Concurrent Owner Park ---------- */
static volatile uint32_t g_p_bits = 0u;    /* bit 1 = P1 parked */
static volatile int g_p1_inbox = 0;
static volatile int g_p1_slept_missed = 0;
static volatile int g_drv_woke_p1 = 0;
static volatile int g_p1_done = 0;
static volatile int g_drv_done = 0;

static void t_owner_p1_park(void) {
  /* P1 transitions from awake to parked: publish bit 1, SEQ_CST, check own inbox */
  g_p_bits = 2u;
#if MUTANT != 1
  pso_seq_cst();
#endif
  if (g_p1_inbox == 0) {
    g_p1_slept_missed = 1;
  }
  pso_seq_cst();
  g_p1_done = 1;
}

static void t_driver_awake_route_p1(void) {
  /* Driver observed pm_free relaxed before P1 parked, so it pushes to P1's inbox */
  g_p1_inbox = 1;
#if MUTANT != 2
  pso_seq_cst();
#endif
  /* End-of-batch SEQ_CST Dekker check: routed_mask & pm_post */
#if MUTANT == 3
  /* MUTANT 3: Omit end-of-batch pm_post Dekker check assuming awake owner never parks! */
  int wake_needed = 0;
#else
  int wake_needed = ((g_p_bits & 2u) != 0u);
#endif
  if (wake_needed) {
    g_drv_woke_p1 = 1;
  }
  pso_seq_cst();
  g_drv_done = 1;
}

static void verify_harness1_dekker_awake_route_pso(void) {
  __CPROVER_ASYNC_1: t_driver_awake_route_p1();
  t_owner_p1_park();
  __CPROVER_assume(g_p1_done == 1 && g_drv_done == 1);
  pso_seq_cst();
  /* Dekker liveness: P1 cannot sleep missing its inbox task while driver omits waking P1 */
  assert(!(g_p1_slept_missed == 1 && g_drv_woke_p1 == 0));
}

/* ---------- Harness 2: 3-Tier Elastic Batch Dispatch Soft-Cap ---------- */
/* Returns packed `(woke_new << 4) | tgt` (pointer-free for CBMC PSO). */
static int pick_elastic(int wid, int own, int pc, uint64_t pm_all, int own_ib) {
  uint64_t self_bit = (1ULL << wid);
  uint64_t pm_free = pm_all & ~self_bit;
  int hp = half_p_of(pc);
  int active_p = pc - popcount8((uint32_t)pm_all);
  if (active_p < 1) active_p = 1;
  int own_ok = (own >= 0 && own < pc && own != wid);

#if MUTANT == 4
  /* MUTANT 4 (old bug): Unconditionally wake parked P-core even when active_p >= half_p! */
  if (own_ok && (((pm_free & (1ULL << own)) != 0ULL) || own_ib == 0)) {
    int wn = ((pm_free & (1ULL << own)) != 0ULL) ? 1 : 0;
    return (wn << 4) | own;
  }
  if (pm_free != 0ULL) return (1 << 4) | first_set_bit8(pm_free);
  return wid;
#elif MUTANT == 5
  /* MUTANT 5 ( v1 bug): Never ramp parked P-cores even when active_p < half_p! */
  if (own_ok && ((pm_free & (1ULL << own)) == 0ULL) && own_ib < 2) return own;
  return wid;
#else
  if (own_ok && ((pm_free & (1ULL << own)) == 0ULL) && own_ib == 0) {
    return own;
  } else if (active_p < hp && pm_free != 0ULL) {
    if (own_ok && ((pm_free & (1ULL << own)) != 0ULL)) return (1 << 4) | own;
    return (1 << 4) | first_set_bit8(pm_free);
  } else if (own_ok && ((pm_free & (1ULL << own)) == 0ULL) && own_ib < 2) {
    return own;
  }
  return wid;
#endif
}

static void verify_harness2_elastic_dispatch(void) {
  int pc = 8, wid = 0;

  /* Case A: active_p = 4 == half_p (P4..P7 parked: 0xF0), own == wid -> MUST coalesce locally (0 wake!) */
  int rA = pick_elastic(wid, 0, pc, 0xF0ULL, 0);
  assert((rA & 15) == wid && (rA >> 4) == 0);

  /* Case B: active_p = 4 == half_p (P4..P7 parked: 0xF0), own = 5 (parked!) -> MUST NOT wake P5 */
  int rB = pick_elastic(wid, 5, pc, 0xF0ULL, 0);
  assert((rB & 15) == wid && (rB >> 4) == 0);

  /* Case C: active_p = 4 == half_p (P4..P7 parked: 0xF0), own = 1 (awake, ib=1) -> MUST route to P1 (0 wake) */
  int rC = pick_elastic(wid, 1, pc, 0xF0ULL, 1);
  assert((rC & 15) == 1 && (rC >> 4) == 0);

  /* Case D: active_p = 2 < half_p (P2..P7 parked: 0xFC), own = 5 (parked) -> MUST ramp idle owner P5 */
  int rD = pick_elastic(wid, 5, pc, 0xFCULL, 0);
  assert((rD & 15) == 5 && (rD >> 4) == 1);

  /* Case E: active_p = 2 < half_p (P2..P7 parked: 0xFC), own = 1 (awake, ib=0) -> Tier 1 zero-wake P1 */
  int rE = pick_elastic(wid, 1, pc, 0xFCULL, 0);
  assert((rE & 15) == 1 && (rE >> 4) == 0);
}

/* ---------- Harness 3: Unified Elastic Sleeper Wakeup Hysteresis ---------- */
static int should_wake_elastic(int backlog, int active_p, int pc, int searching) {
  if (backlog <= 0) return 0;
#if MUTANT == 6
  /* MUTANT 6 (pre- bug): Wake on any backlog >= 1 even when active_p >= half_p! */
  (void)active_p; (void)pc;
  return (searching == 0) ? 1 : 0;
#elif MUTANT == 7
  /* MUTANT 7: Permanently cap at half_p even when backlog >= 3 (blocks 12-core burst scaling!) */
  if (active_p >= half_p_of(pc)) return 0;
  return (searching == 0) ? 1 : 0;
#else
  if (backlog < 3 && active_p >= half_p_of(pc)) return 0;
  return (searching == 0) ? 1 : 0;
#endif
}

static void verify_harness3_elastic_hysteresis(void) {
  int pc = 8; /* half_p = 4 */
  /* Above/at soft-cap (active_p = 4), small backlog (1 or 2) MUST NOT wake */
  assert(should_wake_elastic(1, 4, pc, 0) == 0);
  assert(should_wake_elastic(2, 4, pc, 0) == 0);
  /* Above/at soft-cap, real burst (backlog >= 3, searching == 0) MUST wake */
  assert(should_wake_elastic(3, 4, pc, 0) == 1);
  assert(should_wake_elastic(8, 6, pc, 0) == 1);
  /* Below soft-cap (active_p = 2), even backlog == 1 MUST ramp immediately */
  assert(should_wake_elastic(1, 2, pc, 0) == 1);
  /* Searching > 0 suppresses redundant wake */
  assert(should_wake_elastic(5, 2, pc, 1) == 0);
}

/* ---------- Harness 4: End-of-Batch Surplus Wakeup Gate ---------- */
static int batch_surplus_wake(int woken) {
#if MUTANT == 8
  /* MUTANT 8 (old bug): Unbounded woken >> 1 blast wakeup */
  return (woken > 1) ? (woken >> 1) : 0;
#else
  return (woken >= 3) ? 1 : 0;
#endif
}

static void verify_harness4_batch_surplus(void) {
  assert(batch_surplus_wake(0) == 0);
  assert(batch_surplus_wake(1) == 0);
  assert(batch_surplus_wake(2) == 0);
  assert(batch_surplus_wake(3) == 1);
  assert(batch_surplus_wake(16) == 1);
}

int main(void) {
  verify_harness1_dekker_awake_route_pso();
  verify_harness2_elastic_dispatch();
  verify_harness3_elastic_hysteresis();
  verify_harness4_batch_surplus();
  return 0;
}
