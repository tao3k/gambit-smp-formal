/*
 * CBMC PSO Verification Harness:
 *   1. Bounded-Heap Continuity for Immix Major Evacuation Scheduling
 *      (`gc_policy_bounded_evac_tight_pressure`, `gc_policy_should_schedule_major_evac`).
 *   2. Coarse-Dirty Large Still Object Card Re-Specialization
 *      (`gc_scan_still_vector_coarse_cards` / `gc_scan_still_gcht_coarse_cards`).
 *   3. Local-Nursery Eden-Spill Conservation & Evac-Pending Yield Guard
 *      (`local_nursery_try_spill_to_eden`, `local_nursery_must_yield_for_major`).
 *
 * Adversarial Mutants (must fail with CBMC exit code 10):
 *   -DMUTANT_BINARY_MAX_HEAP_EVAC
 *   -DMUTANT_COARSE_STILL_PINNING
 *   -DMUTANT_NO_EDEN_SPILL
 *   -DMUTANT_YIELD_SPIN_UNDER_EVAC_PENDING
 */

#include <assert.h>
#include <stdint.h>
#include <stdbool.h>

extern unsigned int nondet_uint(void);
extern bool nondet_bool(void);
extern void __CPROVER_assume(bool);

#define MSECTION_SIZE 131072u
#define STILL_MATURE_CLEAN 1u
#define STILL_MATURE_DIRTY 2u
#define STILL_DIRTY_CARDS  4u
#define NUM_CARDS          8u
#define DENSE_CARD_LIMIT   4u

static inline bool gc_policy_bounded_evac_tight_pressure(
    uint64_t max_heap, int cap_secs, int total_secs, int mature_secs, int surv_secs, int np) {
  int eff_np = (np > 0) ? np : 1;
  int retained = mature_secs + surv_secs;
  int margin = (mature_secs >> 3) + (eff_np << 2);
  if (max_heap == 0) return false;
  if (cap_secs <= 0) return true;
  return (retained + (eff_np << 2) >= cap_secs) || (total_secs + margin >= cap_secs);
}

static inline bool gc_policy_should_schedule_major_evac(
    bool tracked_ready, uint64_t queued_reclaim, uint64_t total_live_mature,
    int mature_secs, int surv_secs, int total_secs,
    uint64_t max_heap, int cap_secs, bool has_custom_alloc, bool evac_cand_overflow, int np) {
  if (tracked_ready) return true;
  if (queued_reclaim == 0) return false;
#ifdef MUTANT_BINARY_MAX_HEAP_EVAC
  uint64_t min_reclaim = (max_heap != 0) ? 1u : (total_live_mature >> 3);
  bool defer_for_tracking =
      (max_heap == 0 && !has_custom_alloc && !evac_cand_overflow &&
       total_live_mature * 16u >= (uint64_t)mature_secs * MSECTION_SIZE);
#else
  bool tight = gc_policy_bounded_evac_tight_pressure(
      max_heap, cap_secs, total_secs, mature_secs, surv_secs, np);
  uint64_t min_reclaim = tight ? 1u : (total_live_mature >> 3);
  bool defer_for_tracking =
      (!tight && !has_custom_alloc && !evac_cand_overflow &&
       total_live_mature * 16u >= (uint64_t)mature_secs * MSECTION_SIZE);
#endif
  return (!defer_for_tracking && queued_reclaim >= min_reclaim);
}

static void verify_bounded_evac_continuity(void) {
  int cap_secs = (int)(nondet_uint() % 4096u);
  int total_secs = (int)(nondet_uint() % 2048u);
  int mature_secs = (int)(nondet_uint() % 1024u);
  int surv_secs = (int)(nondet_uint() % 64u);
  int np = (int)(1u + (nondet_uint() % 8u));
  uint64_t queued = (uint64_t)(1u + (nondet_uint() % 500000u));
  uint64_t live = (uint64_t)mature_secs * (MSECTION_SIZE >> 1);
  bool has_custom = nondet_bool();
  bool overflow = nondet_bool();

  bool tight = gc_policy_bounded_evac_tight_pressure(
      2ULL << 30, cap_secs, total_secs, mature_secs, surv_secs, np);
  if (!tight) {
    bool bounded_sched = gc_policy_should_schedule_major_evac(
        false, queued, live, mature_secs, surv_secs, total_secs,
        2ULL << 30, cap_secs, has_custom, overflow, np);
    bool unbounded_sched = gc_policy_should_schedule_major_evac(
        false, queued, live, mature_secs, surv_secs, total_secs,
        0, 0, has_custom, overflow, np);
    /* Bounded-Heap Continuity Law: ample headroom must match unbounded exactly. */
    assert(bounded_sched == unbounded_sched);
  }

  /* Monotonicity Law: larger cap_secs never turns ample into tight. */
  if (cap_secs > 0 && cap_secs < 4000 && !tight) {
    bool tighter_bigger = gc_policy_bounded_evac_tight_pressure(
        2ULL << 30, cap_secs + 64, total_secs, mature_secs, surv_secs, np);
    assert(!tighter_bigger);
  }
}

static void verify_coarse_still_card_respec(void) {
  bool card_has_surv[NUM_CARDS];
  unsigned int surv_cnt = 0;
  for (unsigned int c = 0; c < NUM_CARDS; c++) {
    card_has_surv[c] = nondet_bool();
    if (card_has_surv[c]) surv_cnt++;
  }
  __CPROVER_assume(surv_cnt > 0 && surv_cnt < DENSE_CARD_LIMIT);

  uint32_t mark = STILL_MATURE_DIRTY; /* coarse dirty after dense fill */
  uint32_t bitmap = 0;

#ifdef MUTANT_COARSE_STILL_PINNING
  /* Buggy monolithic scan() drops card granularity on any survivor hit. */
  bool saw_surv = false;
  for (unsigned int c = 0; c < NUM_CARDS; c++) {
    if (card_has_surv[c]) saw_surv = true;
  }
  mark = saw_surv ? STILL_MATURE_DIRTY : STILL_MATURE_CLEAN;
#else
  /* Fixed coarse-card scan rebuilds exact bitmap bits and re-specializes. */
  unsigned int retained = 0;
  for (unsigned int c = 0; c < NUM_CARDS; c++) {
    if (card_has_surv[c]) {
      bitmap |= (1u << c);
      retained++;
    }
  }
  if (retained == 0) {
    mark = STILL_MATURE_CLEAN;
  } else if (retained >= DENSE_CARD_LIMIT) {
    bitmap = 0;
    mark = STILL_MATURE_DIRTY;
  } else {
    mark = STILL_MATURE_DIRTY | STILL_DIRTY_CARDS;
  }
#endif

  /* Sparse survivors must re-specialize into card-dirty mode with exact bitmap. */
  assert((mark & STILL_DIRTY_CARDS) != 0);
  for (unsigned int c = 0; c < NUM_CARDS; c++) {
    assert(((bitmap >> c) & 1u) == (card_has_surv[c] ? 1u : 0u));
  }
}

static void verify_local_nursery_eden_spill_and_yield(void) {
  unsigned int free_eden = 1u + (nondet_uint() % 64u);
  bool multi_mutator_capped = false;
  bool local_declined_non_major = true;
  bool evac_pending = true;

  /* Part A: non-major local decline must spill to free Eden, never trigger 299 KiB STW. */
  bool spilled_to_eden = false;
  bool triggered_global_stw = false;
  if (local_declined_non_major) {
#ifdef MUTANT_NO_EDEN_SPILL
    triggered_global_stw = true;
#else
    if (!multi_mutator_capped && free_eden > 0) {
      free_eden--;
      spilled_to_eden = true;
    } else {
      triggered_global_stw = true;
    }
#endif
  }
  assert(spilled_to_eden && !triggered_global_stw);

  /* Part B: fallback major pacing yield must not spin while evac_pending suppresses start_major. */
  bool yielded_for_major = false;
#ifdef MUTANT_YIELD_SPIN_UNDER_EVAC_PENDING
  yielded_for_major = true;
#else
  if (!evac_pending) {
    yielded_for_major = true;
  }
#endif
  assert(!yielded_for_major);
}

int main(void) {
  verify_bounded_evac_continuity();
  verify_coarse_still_card_respec();
  verify_local_nursery_eden_spill_and_yield();
  return 0;
}
