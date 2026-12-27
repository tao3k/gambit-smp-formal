/*
 * 1-to-1 CBMC 6.11 PSO Model for protocol (runtime / runtime):
 * 1) Pre-Reattach Cooperative I/O Lease Release & Private worker_evs[wid] Disjointness:
 * - 2-thread PSO concurrent handoff: Worker 0 harvests into worker_evs[0] and clears
 * driver_sleeping=0 + driver_locked=0 (SEQ_CST) BEFORE ___END_BLOCKING_FFI;
 * Worker 1 acquires driver_locked and harvests into worker_evs[1] with zero data race.
 * 2) 4-Tier Owner-Affinity + Idle P-Core Parallel-Spill Batch Dispatch:
 * - Tier 1: idle owner P-core -> Tier 2: awake empty-inbox owner ->
 * Tier 3: idle P-core spill (incl. own==wid & inbox>=1) -> Tier 4: saturated owner (<2).
 * 3) Complete Uncovered-Shard Coverage on Sched-K Park (%io-park-edge-c-sched!):
 * - hr in {5, 10} ensures shard coverage iff driver_locked == 0; hr == 1 omits redundant wake.
 * 4) Single-Syscall Fused w_gen Snapshot Dekker Non-Loss (%io-stream-write!):
 * - 2-thread PSO Dekker proof: writer snapshots w_gen BEFORE EAGAIN, publishes waiter bit
 * (SEQ_CST) vs concurrent reactor bump_and_clear (SEQ_CST) -> zero lost wakeups.
 *
 * Verify:
 * cbmc --mm pso --unwind 8 fiber_prereattach_lease_4tier_spill_pso.c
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
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *, const char *, const char *,
                            const char *, const char *, const char *);

static inline void pso_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RWcumul");
}

static inline int first_set_bit4(uint64_t mask) {
  if (mask & 1ULL) return 0;
  if (mask & 2ULL) return 1;
  if (mask & 4ULL) return 2;
  return 3;
}

/* ---------- Harness 1: 2-Thread PSO Pre-Reattach Lease Release & worker_evs Disjointness ---------- */
static volatile uint32_t g_driver_locked = 1u; /* Worker 0 initially holds shard lease */
static volatile uint32_t g_driver_sleeping = 1u;
static volatile int32_t g_w0_ev_fd = 0;
static volatile int32_t g_w0_ev_mask = 0;
static volatile int32_t g_w1_ev_fd = 0;
static volatile int32_t g_w1_ev_mask = 0;
static volatile int32_t g_shared_ev_fd = 0;
static volatile int32_t g_shared_ev_mask = 0;
static volatile int g_w0_done = 0;
static volatile int g_w1_done = 0;

static inline int cas_driver_locked(uint32_t exp, uint32_t des) {
  int ok = 0;
  __CPROVER_atomic_begin();
  if (g_driver_locked == exp) {
    g_driver_locked = des;
    ok = 1;
  }
  __CPROVER_atomic_end();
  pso_seq_cst();
  return ok;
}

static void t_worker0_harvest_and_release(void) {
#if MUTANT == 1
  /* MUTANT 1: Write into shared shard buffer instead of private worker_evs[0] before early unlock */
  g_shared_ev_fd = 10;
  g_shared_ev_mask = 1;
  g_driver_sleeping = 0u;
  pso_seq_cst();
  g_driver_locked = 0u;
  pso_seq_cst();
#elif MUTANT == 2
  /* MUTANT 2: Keep driver_locked = 1 while entering ___END_BLOCKING_FFI (shard blackout!) */
  g_w0_ev_fd = 10;
  g_w0_ev_mask = 1;
  g_driver_sleeping = 0u;
  pso_seq_cst();
  assert(g_driver_locked == 0u);
#else
  g_w0_ev_fd = 10;
  g_w0_ev_mask = 1;
  g_driver_sleeping = 0u;
  pso_seq_cst();
  g_driver_locked = 0u;
  pso_seq_cst();
#endif
  g_w0_done = 1;
}

static void t_worker1_acquire_after_release(void) {
  if (cas_driver_locked(0u, 1u)) {
#if MUTANT == 1
    g_shared_ev_fd = 20;
    g_shared_ev_mask = 2;
#else
    g_w1_ev_fd = 20;
    g_w1_ev_mask = 2;
#endif
    pso_seq_cst();
    g_driver_locked = 0u;
    pso_seq_cst();
  }
  g_w1_done = 1;
}

static void verify_harness1_prereattach_pso(void) {
  __CPROVER_ASYNC_1: t_worker1_acquire_after_release();
  t_worker0_harvest_and_release();
  __CPROVER_assume(g_w0_done == 1 && g_w1_done == 1);
  pso_seq_cst();
#if MUTANT == 1
  assert(g_shared_ev_fd == 10 && g_shared_ev_mask == 1);
#else
  assert(g_w0_ev_fd == 10 && g_w0_ev_mask == 1);
  assert(g_driver_locked == 0u);
  assert(g_driver_sleeping == 0u);
#endif
}

/* ---------- Harness 2: 4-Tier Owner-Affinity + Idle P-Core Parallel-Spill Dispatch ---------- */
static int pick_4tier(int wid, int own, int pc, uint64_t pm_free, int own_ib) {
  int own_ok = (own >= 0 && own < pc && own != wid);
#if MUTANT == 3
  /* MUTANT 3 (old bug): Refuse to spill own == wid to idle pm_free */
  if (own_ok && (((pm_free & (1ULL << own)) != 0ULL) || own_ib < 2)) return own;
  if (own != wid && pm_free != 0ULL) return first_set_bit4(pm_free);
  return wid;
#elif MUTANT == 4
  /* MUTANT 4 ( v1 bug): Spill awake empty-inbox owner to idle peer, breaking affinity */
  if (own_ok && ((pm_free & (1ULL << own)) != 0ULL)) return own;
  if (pm_free != 0ULL) return first_set_bit4(pm_free);
  if (own_ok && own_ib < 2) return own;
  return wid;
#elif MUTANT == 5
  /* MUTANT 5: Stack 2nd task onto busy owner (inbox==1) while idle P-core sits free */
  if (own_ok && (((pm_free & (1ULL << own)) != 0ULL) || own_ib < 2)) return own;
  if (pm_free != 0ULL) return first_set_bit4(pm_free);
  return wid;
#else
  if (own_ok && (((pm_free & (1ULL << own)) != 0ULL) || own_ib == 0)) return own;
  if (pm_free != 0ULL) return first_set_bit4(pm_free);
  if (own_ok && own_ib < 2) return own;
  return wid;
#endif
}

static void verify_harness2_4tier_routing(void) {
  int pc = 3, wid = 0;

  /* Case A: own == wid overflow with idle P-core 2 -> MUST spill to 2 */
  assert(pick_4tier(wid, 0, pc, (1ULL << 2), 0) == 2);
  /* Case B: awake owner 1 with empty inbox (0) -> MUST keep owner 1 affinity */
  assert(pick_4tier(wid, 1, pc, (1ULL << 2), 0) == 1);
  /* Case C: busy owner 1 with inbox==1 and idle P-core 2 -> MUST spill to 2 */
  assert(pick_4tier(wid, 1, pc, (1ULL << 2), 1) == 2);
  /* Case D: busy owner 1 with inbox==1 and NO idle P-core -> Tier-4 owner 1 */
  assert(pick_4tier(wid, 1, pc, 0ULL, 1) == 1);
  /* Case E: idle owner 2 -> Tier-1 owner 2 */
  assert(pick_4tier(wid, 2, pc, (1ULL << 1) | (1ULL << 2), 1) == 2);
}

/* ---------- Harness 3: Sched-K Park Uncovered-Shard Coverage ---------- */
static void verify_harness3_sched_park_coverage(void) {
  int hr = nondet_int();
  __CPROVER_assume(hr == 1 || hr == 5 || hr == 10);
  int dl = nondet_int();
  __CPROVER_assume(dl == 0 || dl == 1);
  int ensure_called = 0;

#if MUTANT == 6
  /* MUTANT 6 (pre- bug): Forget ensure_shard_covered on hr == 10 (stolen jump) */
  if (hr == 5 && dl == 0) ensure_called = 1;
#else
  if ((hr == 10 || hr == 5) && dl == 0) ensure_called = 1;
#endif

  if ((hr == 10 || hr == 5) && dl == 0) assert(ensure_called == 1);
  if (hr == 1) assert(ensure_called == 0);
}

/* ---------- Harness 4: 2-Thread PSO Single-Syscall Stream Write Dekker Protocol ---------- */
static volatile int g_w_gen = 1;
static volatile int g_w_has_waiter = 0;
static volatile int g_writer_parked_missed = 0;
static volatile int g_reactor_woke = 0;
static volatile int g_wr_done = 0;
static volatile int g_re_done = 0;

static void t_writer_single_syscall_park(void) {
  /* Snapshot w_gen=1 BEFORE write returned EAGAIN (happens-before subsequent edge 1->2) */
  int seen = 1;
  int code = -1000000 - (seen + 1);
  int decoded = (-1000000 - code) - 1;
  assert(decoded == seen && code <= -1000000);

  /* Publish waiter bit with SEQ_CST RMW (modeled as store + SEQ_CST fence) */
  g_w_has_waiter = 1;
#if MUTANT != 7
  pso_seq_cst();
#endif
  int cur_gen = g_w_gen;
#if MUTANT == 8
  /* MUTANT 8: Omit Dekker gen check -> parks permanently even after concurrent edge */
  g_writer_parked_missed = 1;
  (void)cur_gen;
#else
  if (cur_gen == decoded) {
    g_writer_parked_missed = 1;
  }
#endif
  pso_seq_cst();
  g_wr_done = 1;
}

static void t_reactor_write_edge(void) {
  g_w_gen = 2;
#if MUTANT != 7
  pso_seq_cst();
#endif
  if (g_w_has_waiter != 0) {
    g_reactor_woke = 1;
  }
  pso_seq_cst();
  g_re_done = 1;
}

static void verify_harness4_dekker_write_pso(void) {
  __CPROVER_ASYNC_2: t_reactor_write_edge();
  t_writer_single_syscall_park();
  __CPROVER_assume(g_wr_done == 1 && g_re_done == 1);
  pso_seq_cst();
  /* Dekker liveness: cannot both park thinking gen==seen AND have reactor miss waking us */
  assert(!(g_writer_parked_missed == 1 && g_reactor_woke == 0));
}

int main(void) {
  verify_harness1_prereattach_pso();
  verify_harness2_4tier_routing();
  verify_harness3_sched_park_coverage();
  verify_harness4_dekker_write_pso();
  return 0;
}
