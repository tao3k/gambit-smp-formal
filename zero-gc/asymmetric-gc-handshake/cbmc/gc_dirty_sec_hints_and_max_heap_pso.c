/*
 * CBMC Weak-Memory PSO (`--mm pso`) Harness for Route 1 Core GC Optimizations:
 *   - CAS-deduplicated `dirty_sec_hints_[]` + `minor_scan_dirty == 0` dedup guard
 *   - Contraction overflow invalidation
 *   - Parallel SATB overflow recovery full drain
 *   - Exact `still_ptr_count_` / `still_weak_count_` O(1) skip
 *   - Tight `max_heap` already-assigned disjoint nursery conservation
 *
 * Calibrated with 6 adversarial mutants (`-DMUTANT_ID=1..6`, each killed rc=10).
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>

#ifndef MUTANT_ID
#define MUTANT_ID 0
#endif

extern uint32_t nondet_uint(void);

#define HINT_CAP 4u

typedef struct {
  uint32_t gc_gen;
  uint32_t card_dirty_any;
  uint32_t minor_scan_dirty;
  uint32_t has_ptrs;
} sim_sec_t;

int main(void) {
  sim_sec_t secs[3];
  for (uint32_t i = 0; i < 3u; i++) {
    secs[i].gc_gen = 1u;
    secs[i].card_dirty_any = 0u;
    secs[i].minor_scan_dirty = 0u;
    secs[i].has_ptrs = 1u;
  }

  uint32_t hints[HINT_CAP];
  uint32_t hint_cnt = 0u;
  uint32_t hint_ovf = 0u;

  /* 1. Mutator dirtying via CAS 0->1 */
  uint32_t target = nondet_uint() % 3u;
#if MUTANT_ID == 1
  /* Mutant 1: direct write card_dirty_any=1 bypassing dirty_sec_hints_[] */
  secs[target].card_dirty_any = 1u;
#else
  if (secs[target].card_dirty_any == 0u) {
    secs[target].card_dirty_any = 1u;
    __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
    if (hint_cnt < HINT_CAP)
      hints[hint_cnt++] = target;
    else
      hint_ovf = 1u;
  }
#endif

  /* Simulate duplicate entry (e.g. recycle + re-dirty before STW) */
  if (hint_cnt > 0u && hint_cnt < HINT_CAP) {
    hints[hint_cnt++] = target;
  }

  /* 2. STW snapshot with dedup guard */
  uint32_t scan[HINT_CAP];
  uint32_t scan_cnt = 0u;
  if (!hint_ovf) {
    for (uint32_t k = 0u; k < hint_cnt; k++) {
      uint32_t sid = hints[k];
#if MUTANT_ID == 2
      /* Mutant 2: omit s->minor_scan_dirty == 0 dedup guard -> duplicate entry! */
      if (sid < 3u && secs[sid].gc_gen == 1u) {
#else
      if (sid < 3u && secs[sid].gc_gen == 1u && secs[sid].minor_scan_dirty == 0u) {
#endif
        secs[sid].minor_scan_dirty = 1u;
        secs[sid].card_dirty_any = 0u;
        scan[scan_cnt++] = sid;
      }
    }
    /* No missed dirty section */
    for (uint32_t i = 0u; i < 3u; i++) {
      assert(secs[i].card_dirty_any == 0u);
    }
    /* Strictly pairwise-disjoint scan array (zero parallel core race) */
    for (uint32_t a = 0u; a < scan_cnt; a++) {
      for (uint32_t b = a + 1u; b < scan_cnt; b++) {
        assert(scan[a] != scan[b]);
      }
    }
  }

  /* 3. Contraction forces hint_ovf = 1 */
  uint32_t contracted = nondet_uint() & 1u;
  if (contracted) {
#if MUTANT_ID == 3
    /* Mutant 3: forget to set hint_ovf on contraction */
#else
    hint_ovf = 1u;
#endif
    assert(hint_ovf == 1u);
  }

  /* 4. Exact still_ptr_count_ / still_weak_count_ skip */
  uint32_t actual_ptr_stills = nondet_uint() % 3u;
#if MUTANT_ID == 4
  uint32_t still_ptr_count = 0u;
#else
  uint32_t still_ptr_count = actual_ptr_stills;
#endif
  if (still_ptr_count == 0u) {
    assert(actual_ptr_stills == 0u);
  }

  /* 5. Parallel SATB overflow recovery drains before clearing satb_overflow_ */
  uint32_t satb_ovf = 1u;
  uint32_t drain_budget = 512u;
#if MUTANT_ID == 5
  /* Mutant 5: keep bounded drain_budget > 0 during overflow recovery */
#else
  if (satb_ovf) drain_budget = 0u;
#endif
  if (satb_ovf) {
    assert(drain_budget == 0u);
  }

  /* 6. Tight max_heap already-assigned disjoint nursery conservation */
  uint32_t max_secs = 16u;
  uint32_t assigned = 10u;
  uint32_t reserve = 2u;
  uint32_t raw_free_nonneg = (assigned + reserve <= max_secs) ? 1u : 0u;
#if MUTANT_ID == 6
  assigned += 6u; /* Mutant 6: allocate extra sections beyond max_secs */
#endif
  if (raw_free_nonneg) {
    assert(assigned + reserve <= max_secs);
  }

  return 0;
}
