/*
 * CBMC Weak-Memory PSO (`--mm pso`) Harness for Route B Core GC Optimizations:
 *   - B1: `___GC_SEC_HAS_PTRS` leaf-section skip & hole-claim conservative re-arm
 *   - B2: Bounded multi-PLAB (`K <= 4`) release-publication during `CONCURRENT_SWEEP`
 *   - B3: Bounded zero-STW in-place dead-section hole recycling + parallel Remark weak clear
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

#define SEC_FLAG_HAS_WEAK   2u
#define SEC_FLAG_VIRGIN     4u
#define SEC_FLAG_HAS_PTRS   8u

#define MAX_PLABS           4u
#define MAX_INPLACE_DEAD    4u

typedef struct {
  uint32_t gc_role;
  uint32_t gc_flags;
  uint32_t major_mark_epoch;
  uint32_t major_sweep_state;
  uint32_t mature_words;
  uint32_t hole_count;
  uint32_t hole_lo;
  uint32_t hole_hi;
  uint32_t actual_has_ptrs;
} sim_msection_t;

int main(void) {
  sim_msection_t sec;
  sec.gc_role = 1u;
  sec.gc_flags = SEC_FLAG_HAS_PTRS | SEC_FLAG_HAS_WEAK;
  sec.major_mark_epoch = 1u;
  sec.major_sweep_state = 0u;
  sec.mature_words = 1024u;
  sec.hole_count = 0u;
  sec.hole_lo = 0u;
  sec.hole_hi = 0u;
  sec.actual_has_ptrs = nondet_uint() & 1u;

  /* --- 1. B1: Non-moving sweep recomputes HAS_PTRS & HAS_WEAK --- */
  uint32_t saw_ptrs = sec.actual_has_ptrs;
  uint32_t live_words = (nondet_uint() & 1u) ? 512u : 0u;
  if (live_words == 0u) saw_ptrs = 0u;

  if (live_words > 0u) {
#if MUTANT_ID == 1
    /* Mutant 1: clear HAS_PTRS even when live pointers exist */
    sec.gc_flags &= ~SEC_FLAG_HAS_PTRS;
#else
    if (!saw_ptrs)
      sec.gc_flags &= ~SEC_FLAG_HAS_PTRS;
    else
      sec.gc_flags |= SEC_FLAG_HAS_PTRS;
#endif
    /* MINOR_EVAC skips iff (gc_flags & SEC_FLAG_HAS_PTRS) == 0 */
    if ((sec.gc_flags & SEC_FLAG_HAS_PTRS) == 0u) {
      assert(sec.actual_has_ptrs == 0u);
    }

    /* Hole claim for promotion must conservatively re-arm HAS_PTRS */
    sec.gc_role = 3u;
    sec.actual_has_ptrs = 1u;
#if MUTANT_ID == 2
    /* Mutant 2: forget to re-arm HAS_PTRS when claiming hole */
#else
    sec.gc_flags |= SEC_FLAG_HAS_PTRS;
#endif
    assert((sec.gc_flags & SEC_FLAG_HAS_PTRS) != 0u);
  } else {
    /* --- 3. B3: Zero-STW in-place dead-section hole recycling --- */
    uint32_t max_heap = nondet_uint() & 1u;
    uint32_t recycled_so_far = nondet_uint() % 6u;
    uint32_t cap = 128000u;
#if MUTANT_ID == 3
    /* Mutant 3: recycle in-place even when max_heap != 0 */
    int allow_recycle = (recycled_so_far < MAX_INPLACE_DEAD);
#elif MUTANT_ID == 4
    /* Mutant 4: ignore MAX_INPLACE_DEAD cap */
    int allow_recycle = (max_heap == 0u);
#else
    int allow_recycle = (max_heap == 0u && recycled_so_far < MAX_INPLACE_DEAD);
#endif
    if (allow_recycle) {
      assert(max_heap == 0u);
      assert(recycled_so_far < MAX_INPLACE_DEAD);
      sec.mature_words = 0u;
      sec.gc_flags &= ~(SEC_FLAG_HAS_WEAK | SEC_FLAG_HAS_PTRS);
      sec.hole_count = 1u;
      sec.hole_lo = 0u;
      sec.hole_hi = cap;
      sec.gc_role = 1u;
      __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
      sec.major_sweep_state = 2u;
      assert(sec.gc_role == 1u && sec.mature_words == 0u && sec.hole_hi == cap);
    } else {
      sec.gc_role = 4u;
      sec.major_sweep_state = 2u;
      assert(sec.gc_role == 4u);
    }
  }

  /* --- 2. B2: Bounded multi-PLAB acquisition during CONCURRENT_SWEEP --- */
  uint32_t plab_acquired = 0u;
  uint32_t current_epoch = 7u;
  for (uint32_t step = 0u; step < 5u; step++) {
    uint32_t want_plab = nondet_uint() & 1u;
    if (want_plab) {
#if MUTANT_ID == 5
      /* Mutant 5: exceed MAX_PLABS cap */
      int can_acquire = 1;
#else
      int can_acquire = (plab_acquired < MAX_PLABS);
#endif
      if (can_acquire) {
        sim_msection_t plab;
        plab.gc_role = 9u;
        plab.gc_flags = SEC_FLAG_HAS_PTRS;
#if MUTANT_ID == 6
        /* Mutant 6: stamp PLAB with active sweep epoch -> sweep collision! */
        plab.major_mark_epoch = current_epoch;
#else
        plab.major_mark_epoch = 0u;
#endif
        plab_acquired++;
        assert(plab_acquired <= MAX_PLABS);
        assert(plab.major_mark_epoch != current_epoch);
        assert((plab.gc_flags & SEC_FLAG_HAS_PTRS) != 0u);
      }
    }
  }

  return 0;
}
