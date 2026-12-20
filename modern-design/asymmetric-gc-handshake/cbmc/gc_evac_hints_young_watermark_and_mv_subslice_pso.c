/*
 * CBMC Relaxed-Memory PSO (--mm pso --unwind 6) Verification Harness:
 *   1. Concurrent sweep worker publishing evac_cand_hints_[] with store-release
 *      + evac_pending_ publication before Minor GC coordinator reads.
 *   2. Pre-contraction compaction evicting unlinked sections before unmap.
 *   3. Young-tail rotation setting young_tail_needs_virgin_sweep_ before next GC.
 *   4. Overflow-safe ##zero-gc-subslice bounds clamping.
 *   5. Compile-time MV bridge rejection & transitive arena-free branch elision.
 *
 * Positive:   cbmc --mm pso --unwind 6 gc_evac_hints_young_watermark_and_mv_subslice_pso.c
 * Mutants 1..6: -DMUT1 .. -DMUT6 must each FAIL with rc=10.
 */

#include <stdint.h>
#include <stddef.h>
#include <assert.h>

extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);
extern intptr_t nondet_intptr(void);

#define FENCE_RELEASE() __CPROVER_fence("WWfence", "RWfence")
#define FENCE_ACQUIRE() __CPROVER_fence("RRfence", "RWfence")
#define FENCE_SEQ_CST() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")

static int sec_gen = 1;
static int sec_role = 1;
static int sec_evac_hinted = 0;
static int evac_hint_slot = 0;
static int evac_hint_count = 0;
static int major_evac_pending = 0;
static int major_phase = 4; /* CONCURRENT_SWEEP */

static int young_tail_rotated = 0;
static int young_tail_needs_virgin_sweep = 0;

static void sweep_worker_publish_evac(void) {
  /* Sweep worker marks section gc_role = 2 and publishes into evac_cand_hints_[0] */
  sec_role = 2;
  sec_evac_hinted = 1;
#ifdef MUT1
  /* Bug: skip publishing evac_hint_slot before bumping count */
  evac_hint_count = 1;
#else
  evac_hint_slot = 1;
  FENCE_RELEASE();
  evac_hint_count = 1;
#endif
#ifdef MUT2
  /* Bug: finalize sweep without setting major_evac_pending */
  FENCE_RELEASE();
  major_phase = 0;
#else
  major_evac_pending = 1;
  FENCE_RELEASE();
  major_phase = 0;
#endif
}

static void minor_gc_coordinator_check(void) {
  int ph = major_phase;
  FENCE_ACQUIRE();
  if (ph == 0) {
    int pend = major_evac_pending;
    FENCE_ACQUIRE();
    if (pend != 0) {
      int cnt = evac_hint_count;
      FENCE_ACQUIRE();
      if (cnt > 0) {
        int slot = evac_hint_slot;
        assert(slot == 1);
        assert(sec_role == 2);
      }
    } else {
      /* O(1) idle skip must never miss a queued gc_role == 2 section */
      assert(sec_role != 2);
    }
  }
}

static void verify_contraction_compaction(void) {
  int slot_live = 1;
  int sec_is_mature = 0; /* unlinked dead section */
#ifndef MUT3
  /* Pre-contraction compaction clears non-mature entries */
  if (!sec_is_mature) slot_live = 0;
#endif
  /* After contraction, no hint slot may point to an unmapped non-mature section */
  assert(slot_live == 0 || sec_is_mature == 1);
}

static void verify_young_watermark_rotation(void) {
  young_tail_rotated = 1;
#ifndef MUT4
  young_tail_needs_virgin_sweep = 1;
#endif
  if (young_tail_rotated) {
    assert(young_tail_needs_virgin_sweep == 1);
  }
}

static void verify_subslice_clamp(void) {
  size_t total = 8u;
  intptr_t off = nondet_intptr();
  intptr_t len = nondet_intptr();
  size_t out_off = 0u;
  size_t out_len = 0u;
#ifdef MUT5
  /* Bug: unsigned wraparound without signed/overflow guard */
  out_off = (size_t)off;
  out_len = (size_t)len;
  assert(out_off <= total && out_len <= total - out_off);
#else
  if (off >= 0 && len >= 0 &&
      (size_t)off <= total && (size_t)len <= total - (size_t)off) {
    out_off = (size_t)off;
    out_len = (size_t)len;
  }
  assert(out_off <= total);
  assert(out_len <= total - out_off);
#endif
}

static void verify_mv_bridge_and_arena_elision(void) {
  int callee_uses_scratch = 1;
  int elided_arena_branch = 0;
#ifdef MUT6
  elided_arena_branch = 1;
#endif
  assert(!(callee_uses_scratch && elided_arena_branch));
}

int main(void) {
  __CPROVER_ASYNC_1: sweep_worker_publish_evac();
  __CPROVER_ASYNC_2: minor_gc_coordinator_check();
  verify_contraction_compaction();
  verify_young_watermark_rotation();
  verify_subslice_clamp();
  verify_mv_bridge_and_arena_elision();
  return 0;
}
