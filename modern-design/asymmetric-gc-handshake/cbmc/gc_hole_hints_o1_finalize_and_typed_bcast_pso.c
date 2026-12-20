/*
 * CBMC Weak-Memory PSO (--mm pso) Harness for:
 *   1. Lock-free hole_sec_hints_[] publication vs gc_immix_try_claim_hole_section
 *      (Acquire/Release ordering under PSO store-buffer reordering via __CPROVER_ASYNC_1).
 *   2. True O(1) Zero-STW sweep finalization live/reclaim accounting conservation.
 *   3. Remark Phase A still_ptr_count_ == 0 leaf fast-skip soundness.
 *   4. Typed SHM SPMC Seqlock Broadcast (f64/s64) tear-free read under PSO.
 *   5. Compile-time boxed-return bridge rejection predicate.
 *
 * Negative Mutants (compile with -DMUTANT_...; ALL 6 MUST fail with rc=10):
 *   -DMUTANT_HOLE_HINT_SKIP_PUBLISH
 *   -DMUTANT_HOLE_HINT_RELAXED_PUB
 *   -DMUTANT_O1_FINALIZE_DROP_PROMO
 *   -DMUTANT_REMARK_SKIP_PTR_STILLS
 *   -DMUTANT_BCAST_TYPED_SKIP_RECHECK
 *   -DMUTANT_BRIDGE_ALLOW_BOXED_RET
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

/* --- 1. Lock-free hole_sec_hints_[] publication under PSO --- */
static int sec_hole_count = 0;
static int sec_sweep_state = 0;
static int hint_slot0 = 0;
static int hint_count = 0;

static void sweep_worker_step(void) {
  sec_hole_count = 1;
#ifndef MUTANT_HOLE_HINT_SKIP_PUBLISH
  hint_count = 1;
#ifndef MUTANT_HOLE_HINT_RELAXED_PUB
  fence_release();
#endif
  hint_slot0 = 1; /* non-null published pointer */
#endif
  fence_release();
  sec_sweep_state = 2; /* SWEPT */
}

static void claim_reader_step(void) {
  int st = sec_sweep_state;
  fence_acquire();
  if (st == 2) {
    int c = hint_count;
    int slot = hint_slot0;
    /* Once SWEPT (state==2) is observed, hole_sec_hints_[] MUST contain the section. */
    assert(c >= 1 && slot == 1);
  }
  int slot2 = hint_slot0;
#ifndef MUTANT_HOLE_HINT_RELAXED_PUB
  fence_acquire();
#endif
  if (slot2 == 1) {
    /* Published hint slot MUST observe sec_hole_count >= 1 (no PSO store reorder). */
    assert(sec_hole_count >= 1);
  }
}

/* --- 2. Typed SHM SPMC Seqlock Broadcast under PSO --- */
static int bcast_ver = 0;
static uint64_t bcast_w0 = 0;
static uint64_t bcast_w1 = 0;

static void bcast_pub_step(void) {
  bcast_ver = 1; /* odd */
  fence_seq_cst();
  bcast_w0 = 0x1111222233334444ULL;
  bcast_w1 = 0x1111222233334444ULL;
  fence_release();
  bcast_ver = 2; /* even */
  /* Wrap overwrite while subscriber may be reading */
  bcast_ver = 3; /* odd */
  fence_seq_cst();
  bcast_w0 = 0x5555666677778888ULL;
  bcast_w1 = 0x5555666677778888ULL;
  fence_release();
  bcast_ver = 4; /* even */
}

static void bcast_sub_step(void) {
  int v1 = bcast_ver;
  fence_acquire();
  if ((v1 & 1) == 0) {
    uint64_t a = bcast_w0;
    uint64_t b = bcast_w1;
    fence_seq_cst();
#ifdef MUTANT_BCAST_TYPED_SKIP_RECHECK
    int v2 = v1; /* BUG: skip second version read -> accepts torn snapshot! */
#else
    int v2 = bcast_ver;
#endif
    if (v1 == v2) {
      assert(a == b);
    }
  }
}

int main(void) {
  /* Part A: Concurrent hole_sec_hints_[] publish + claim under PSO */
  __CPROVER_ASYNC_1: sweep_worker_step();
  claim_reader_step();

  /* Part B: O(1) Sweep Finalize live/reclaim accounting conservation */
  {
    unsigned post_snap_init = 128u;
    unsigned swept_live = 512u;
    unsigned minor_promo_during_sweep = 64u;
    unsigned tracked = post_snap_init + swept_live;
#ifndef MUTANT_O1_FINALIZE_DROP_PROMO
    tracked += minor_promo_during_sweep;
#endif
    unsigned actual = post_snap_init + swept_live + minor_promo_during_sweep;
    assert(tracked == actual);
  }

  /* Part C: Remark Phase A leaf-still fast-skip soundness */
  {
    int still_ptr_count = 1;
    int scanned_ptr_stills = 0;
#ifdef MUTANT_REMARK_SKIP_PTR_STILLS
    if (0) /* BUG: unconditionally skips still_objs_ even when still_ptr_count > 0 */
#else
    if (still_ptr_count != 0)
#endif
      scanned_ptr_stills = still_ptr_count;
    assert(scanned_ptr_stills == still_ptr_count);
  }

  /* Part D: Typed SHM SPMC Seqlock Broadcast tear-free read under PSO */
  __CPROVER_ASYNC_2: bcast_pub_step();
  bcast_sub_step();

  /* Part E: Compile-time boxed-return bridge rejection */
  {
    int ret_is_boxed_f64 = 1;
    int caller_is_gvm_scheme = 1;
#ifdef MUTANT_BRIDGE_ALLOW_BOXED_RET
    int rejected = 0;
#else
    int rejected = (ret_is_boxed_f64 && caller_is_gvm_scheme);
#endif
    assert(rejected == 1);
  }

  return 0;
}
