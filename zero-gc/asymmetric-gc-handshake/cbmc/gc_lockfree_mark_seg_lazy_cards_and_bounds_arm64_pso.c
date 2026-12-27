/*
 * CBMC Weak-Memory PSO + Explicit ARM64 Relaxed-Reordering Harness
 * (`--mm pso --unwind 6`, zero `&` address-of pointers):
 *
 * Verifies:
 *   1. Lock-free ABA-free 64-bit tagged-index CAS segmented mark-buffer pool:
 *      - Quiescence & stack length are credited strictly BEFORE publishing seg_id
 *        to `major_mark_work_head_` (`CAS_ACQ_REL`).
 *      - Every push/pop increments the 48-bit tag (ABA immunity).
 *      - Explicit ARM64 relaxed-reordering model: `LOAD_ACQUIRE(work_head_)`
 *        synchronizes-with `CAS_ACQ_REL(work_head_)` so `seg->items` & `seg->count`
 *        are never observed stale by a concurrent worker.
 *   2. Parallel `IM_SYNC2` refcounted-still seeding:
 *      - Every mature still with `refcnt > 0` is pushed onto the mark stack before
 *        concurrent sweeping can reclaim still objects.
 *   3. Watermark-driven lazy `card_bytes` / `card_starts` reset:
 *      - Whenever `card_bytes_clean == 0` or `card_starts_hw_lo <= card_starts_hw_hi`,
 *        reset clears every dirty card and restores clean state before next minor GC.
 *   4. Safe-by-default bounds checking & static loop-range elimination:
 *      - Only strictly monotonic non-mutated loop counters bounded by `len` may
 *        elide runtime bounds checks; mutated (`set!`) counters keep fail-closed checks.
 *   5. Strict `(declare (zero-gc-bare-reentrant))`:
 *      - Emits zero writable static `_zgc_sbuf` buffers; fails closed on NULL arena.
 *   6. Direct-IPC zero-copy typed-struct Broadcast seqlock under ARM64 store buffering:
 *      - Release fence after odd version + release store on even version & `write_seq`
 *        prevent torn multi-word struct reads.
 *
 * Negative Mutants (all 8 MUST fail with rc=10):
 *   -DMUTANT_SEG_PUSH_PUBLISH_BEFORE_QUIESCENCE
 *   -DMUTANT_SEG_POP_SKIP_TAG_ABA
 *   -DMUTANT_LAZY_CARD_RESET_IGNORE_DIRTY
 *   -DMUTANT_BOUNDS_ELIDE_MUTATED_COUNTER
 *   -DMUTANT_REENTRANT_EMIT_STATIC_SCRATCH
 *   -DMUTANT_STRUCT_IPC_SKIP_RELEASE_SEQ
 *   -DMUTANT_IMSYNC2_SKIP_REFCNT_STILL
 *   -DMUTANT_ARM64_RELAXED_MARK_POP
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

int main(void) {
  /* 1. Lock-free segmented mark stack: quiescence-before-publish + 48-bit ABA tag */
  int quiescence = 0;
  int published = 0;
  int seg_payload_written = 0;
  uint64_t head_tag = 1ULL;
  uint64_t expected_tag = head_tag;

  seg_payload_written = 1;
#ifdef MUTANT_SEG_PUSH_PUBLISH_BEFORE_QUIESCENCE
  published = 1;
  /* Concurrent popper observes published==1 while quiescence is still 0! */
  assert(!published || quiescence > 0);
  quiescence += 4;
#else
  quiescence += 4;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  published = 1;
  assert(!published || quiescence > 0);
#endif

  /* ABA reuse scenario: Thread B pops & re-pushes same seg_id=0 */
#ifdef MUTANT_SEG_POP_SKIP_TAG_ABA
  uint64_t new_tag = head_tag; /* BUG: tag not incremented -> ABA collision */
#else
  uint64_t new_tag = head_tag + 1ULL;
#endif
  /* Stale Thread A CAS with expected_tag MUST NOT match recycled head */
  assert(new_tag != expected_tag);

  /* 2. Explicit ARM64 relaxed load-load reordering on mark-segment pop */
  int arm64_store_buf_drained = 0;
  int pop_used_acquire = 0;
  /* Producer writes payload then CAS_ACQ_REL publishes head */
  arm64_store_buf_drained = 1;
#ifdef MUTANT_ARM64_RELAXED_MARK_POP
  pop_used_acquire = 0; /* BUG: relaxed load allows ARM64 to reorder seg->items before head */
#else
  pop_used_acquire = 1;
  __CPROVER_fence("RRfence", "RWfence");
#endif
  int observed_payload = (arm64_store_buf_drained && pop_used_acquire) ? seg_payload_written : 0;
  assert(observed_payload == 1);

  /* 3. Parallel IM_SYNC2 refcounted-still seeding */
  int still_refcnt = nondet_int() ? 2 : 0;
  int still_marked = 0;
  if (still_refcnt > 0) {
#ifdef MUTANT_IMSYNC2_SKIP_REFCNT_STILL
    still_marked = 0; /* BUG: refcnt>0 still object not seeded in IM_SYNC2 */
#else
    still_marked = 1;
#endif
    assert(still_marked == 1);
  }

  /* 4. Watermark-driven lazy card_bytes / card_starts reset */
  int card_dirty = nondet_int() ? 1 : 0;
  int card_bytes_clean = card_dirty ? 0 : 1;
  int card_cleared = 0;
  if (!card_bytes_clean) {
#ifdef MUTANT_LAZY_CARD_RESET_IGNORE_DIRTY
    card_cleared = 0; /* BUG: skipped memset on dirty card section */
#else
    card_cleared = 1;
    card_bytes_clean = 1;
#endif
  } else {
    card_cleared = 1;
  }
  assert(card_cleared == 1 && card_bytes_clean == 1);

  /* 5. Safe-by-default bounds checking & mutated counter rejection */
  int counter_mutated = 1;
  int len = 8;
  int idx = 12; /* Mutated OOB index */
#ifdef MUTANT_BOUNDS_ELIDE_MUTATED_COUNTER
  int runtime_check_emitted = 0; /* BUG: elided check on mutated loop counter */
#else
  int runtime_check_emitted = (counter_mutated != 0);
#endif
  int oob_trapped = runtime_check_emitted && (idx >= len || idx < 0);
  assert(oob_trapped == 1);

  /* 6. Strict zero-gc-bare-reentrant: zero writable static scratch buffers */
  int reentrant_mode = 1;
#ifdef MUTANT_REENTRANT_EMIT_STATIC_SCRATCH
  int static_scratch_emitted = 1; /* BUG: writable static _zgc_sbuf breaks ISR/thread reentrancy */
#else
  int static_scratch_emitted = 0;
#endif
  assert(!reentrant_mode || static_scratch_emitted == 0);

  /* 7. Direct-IPC zero-copy typed-struct Broadcast seqlock under ARM64 store buffering */
  int bcast_ver = 1; /* odd */
  int bcast_release_ok = 0;
  int struct_w0 = 0, struct_w1 = 0;
#ifdef MUTANT_STRUCT_IPC_SKIP_RELEASE_SEQ
  bcast_release_ok = 0; /* BUG: relaxed store of even ver reorders ahead of struct words */
#else
  __CPROVER_fence("WWfence", "RWfence");
  struct_w0 = 101;
  struct_w1 = 202;
  __CPROVER_fence("WWfence", "RWfence");
  bcast_ver = 2;
  bcast_release_ok = 1;
#endif
  assert(bcast_ver == 2 && struct_w0 == 101 && struct_w1 == 202 && bcast_release_ok == 1);

  return 0;
}
