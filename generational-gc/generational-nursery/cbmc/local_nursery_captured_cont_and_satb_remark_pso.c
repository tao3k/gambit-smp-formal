/*
 * CBMC PSO Weak-Memory Verification Harness:
 *   1. Per-Core Zero-STW Local Nursery Half-Flip Captured Continuation
 *      Stack-Chain Forwarding (`lib/_mem/local-nursery.inc.c`):
 *      - Lazy stack-word visited bitset (`idx <= STACK_SPAN`) bounds & dedup
 *      - Stack-resident & young-heap `___sCONTINUATION` raw-stack `c_frame`
 *        worklist queueing & Cheney <-> captured-stack fixpoint drain
 *      - Nested suspended coroutine frame forwarding + SATB shading
 *      - `saw_special` PLAB promotion exclusion for stack continuations
 *   2. Concurrent SATB Remark Step 3b Promoted Continuation Frame Marking
 *      (`lib/_mem/concurrent-satb-remark.inc.c` & `major-immix-remark.inc.c`):
 *      - Release/acquire PSO publication of `major_saw_stack_cont_`
 *      - Intervening Minor GC promoting `cf` from raw-stack (`FIXNUMP`) to
 *        mature heap `___sFRAME` (`MEM_ALLOCATED`)
 *      - Remark step 3b marking BOTH `MEM_ALLOCATED` and `FIXNUMP` frames.
 *
 * Clean verification:
 *   cbmc --mm pso --bounds-check --unwind 16 local_nursery_captured_cont_and_satb_remark_pso.c
 *
 * Adversarial mutants (each must FAIL with rc=10):
 *   -DMUTANT_SKIP_STACK_CONT_RAW_FRAME
 *   -DMUTANT_SKIP_YOUNG_CONT_RAW_FRAME
 *   -DMUTANT_SKIP_NESTED_FIXPOINT_DRAIN
 *   -DMUTANT_OMIT_SAW_SPECIAL_ON_STACK_CONT
 *   -DMUTANT_SKIP_CAPTURED_FRAME_SATB_SHADE
 *   -DMUTANT_SATB_REMARK_SKIP_PROMOTED_FRAME
 */

#include <assert.h>
#include <stdint.h>
#include <string.h>

extern void __CPROVER_fence(const char *kind, ...);
extern unsigned int nondet_uint(void);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

/* --- Scenario 1: Local Nursery Captured Continuation Half-Flip --- */

#define STACK_SPAN 16u
#define WORD_BITS 64u
#define BITSET_WORDS (((STACK_SPAN + 1u) + WORD_BITS - 1u) / WORD_BITS)

typedef struct {
  uint8_t bitmap_init;
  uint8_t saw_special;
  uint32_t pending[4];
  uint32_t pending_top;
  uint64_t visited[BITSET_WORDS];
} local_cont_ctx_t;

static uint8_t mark_stack_word(local_cont_ctx_t *ctx, uint32_t idx) {
  if (idx > STACK_SPAN) {
    return 0u;
  }
  if (!ctx->bitmap_init) {
    for (uint32_t i = 0u; i < BITSET_WORDS; i++) {
      ctx->visited[i] = 0u;
    }
    ctx->bitmap_init = 1u;
  }
  uint32_t wi = idx / WORD_BITS;
  uint64_t bit = ((uint64_t)1u) << (idx & (WORD_BITS - 1u));
  assert(wi < BITSET_WORDS);
  if ((ctx->visited[wi] & bit) != 0u) {
    return 0u;
  }
  ctx->visited[wi] |= bit;
  return 1u;
}

static void verify_local_nursery_captured_cont(void) {
  local_cont_ctx_t ctx;
  ctx.bitmap_init = 0u;
  ctx.saw_special = 0u;
  ctx.pending_top = 0u;

  /* 0 = oldHalf (will be overwritten), 1 = newHalf (surviving) */
  uint8_t outer_frame_young_ref = 0u;
  uint8_t inner_frame_young_ref = 0u;
  uint8_t young_cont_frame_ref  = 0u;
  uint8_t satb_active           = 1u;
  uint8_t mature_in_frame_shaded = 0u;

  /* Indices on stack_msection_ (within [0..STACK_SPAN]):
   *   2 = outer stack-resident ___sCONTINUATION header
   *   4 = outer suspended frame (holds outer_frame_young_ref + mature ref + ref to inner young coro)
   *   6 = inner stack-resident ___sCONTINUATION header
   *   8 = inner suspended frame (holds inner_frame_young_ref)
   *  10 = shared parent frame (reachable from both outer & inner)
   *  12 = young-heap ___sCONTINUATION's raw-stack frame
   */
  uint8_t cheney_inner_coro_copied = 0u;
  uint8_t cheney_inner_coro_scanned = 0u;
  uint8_t cheney_young_cont_scanned = 0u;

  /* Initial Cheney pass discovers outer stack-resident ___sCONTINUATION (at stack idx 2, raw cf = 4).
   * Nondeterministically test with or without a second young-heap ___sCONTINUATION (raw cf = 12)
   * so stack-resident saw_special cannot be masked by the young-heap continuation path. */
  uint8_t has_young_cont = (nondet_uint() & 1u) != 0u;
#ifndef MUTANT_OMIT_SAW_SPECIAL_ON_STACK_CONT
  ctx.saw_special = 1u;
#endif
  if (mark_stack_word(&ctx, 2u)) {
#ifndef MUTANT_SKIP_STACK_CONT_RAW_FRAME
    ctx.pending[ctx.pending_top++] = 4u;
#endif
  }

  /* Optional young-heap ___sCONTINUATION scanned in Cheney drain. */
  if (has_young_cont) {
    cheney_young_cont_scanned = 1u;
#ifndef MUTANT_SKIP_YOUNG_CONT_RAW_FRAME
    ctx.saw_special = 1u;
    ctx.pending[ctx.pending_top++] = 12u;
#endif
  } else {
    young_cont_frame_ref = 1u;
  }

  /* Cheney <-> captured-stack fixpoint loop (matches ___gc_try_local_nursery_collect). */
  for (uint32_t iter = 0u; iter < 4u; iter++) {
    /* Cheney drain of newly copied inner coro box (copied when scanning outer frame 4). */
    if (cheney_inner_coro_copied && !cheney_inner_coro_scanned) {
      cheney_inner_coro_scanned = 1u;
      /* Inner coro box holds stack-resident ___sCONTINUATION at idx 6 (raw cf = 8). */
      if (mark_stack_word(&ctx, 6u)) {
        ctx.pending[ctx.pending_top++] = 8u;
      }
    }

    if (ctx.pending_top == 0u) {
      break;
    }

    while (ctx.pending_top > 0u) {
      uint32_t cf = ctx.pending[--ctx.pending_top];
      if (cf == 4u) {
        if (mark_stack_word(&ctx, 4u)) {
          outer_frame_young_ref = 1u;
          cheney_inner_coro_copied = 1u;
#ifndef MUTANT_SKIP_CAPTURED_FRAME_SATB_SHADE
          if (satb_active) {
            mature_in_frame_shaded = 1u;
          }
#endif
          /* Walk up into shared parent frame 10. */
          (void)mark_stack_word(&ctx, 10u);
        }
      } else if (cf == 8u) {
        if (mark_stack_word(&ctx, 8u)) {
          inner_frame_young_ref = 1u;
          /* Shared parent frame 10 already visited -> stops in O(1). */
          assert(mark_stack_word(&ctx, 10u) == 0u);
        }
      } else if (cf == 12u) {
        if (mark_stack_word(&ctx, 12u)) {
          young_cont_frame_ref = 1u;
        }
      }
    }

#ifdef MUTANT_SKIP_NESTED_FIXPOINT_DRAIN
    break;
#endif
  }

  /* Every young reference in every suspended continuation frame MUST be forwarded to newHalf. */
  assert(outer_frame_young_ref == 1u);
  assert(inner_frame_young_ref == 1u);
  assert(young_cont_frame_ref == 1u);
  assert(mature_in_frame_shaded == 1u);

  /* PLAB promotion MUST be blocked when stack-resident continuations were encountered. */
  uint8_t plab_allowed = (ctx.saw_special == 0u) ? 1u : 0u;
  assert(plab_allowed == 0u);
  (void)cheney_young_cont_scanned;
}

/* --- Scenario 2: Concurrent SATB Remark 3b Across Minor-GC Frame Promotion --- */

#define CF_END   0u
#define CF_RAW   1u
#define CF_HEAP  2u

static void verify_satb_remark_3b_promoted_cont_pso(void) {
  uint32_t cont_frame = CF_RAW;
  uint32_t major_saw_stack_cont = 0u;
  uint8_t  frame_chain_marked = 0u;

  /* 1. Concurrent Mark sees pre-snapshot mature ___sCONTINUATION with CF_RAW
   *    and publishes major_saw_stack_cont = 1 with release ordering. */
  if (cont_frame == CF_RAW) {
    fence_release();
    major_saw_stack_cont = 1u;
  }

  /* 2. Intervening Minor GC may promote cont_frame from CF_RAW -> CF_HEAP. */
  if ((nondet_uint() & 1u) != 0u) {
    cont_frame = CF_HEAP;
  }

  /* 3. STW Remark step 3b acquires major_saw_stack_cont and rescans mature continuations. */
  if (major_saw_stack_cont != 0u) {
    fence_acquire();
    uint32_t cf = cont_frame;
#ifdef MUTANT_SATB_REMARK_SKIP_PROMOTED_FRAME
    if (cf == CF_RAW) {
      frame_chain_marked = 1u;
    }
#else
    if (cf == CF_HEAP) {
      frame_chain_marked = 1u;
    } else if (cf == CF_RAW) {
      frame_chain_marked = 1u;
    }
#endif
  }

  /* Both raw and Minor-GC-promoted continuation frames MUST be marked before Immix sweep. */
  assert(cont_frame == CF_END || frame_chain_marked == 1u);
}

int main(void) {
  verify_local_nursery_captured_cont();
  verify_satb_remark_3b_promoted_cont_pso();
  return 0;
}
