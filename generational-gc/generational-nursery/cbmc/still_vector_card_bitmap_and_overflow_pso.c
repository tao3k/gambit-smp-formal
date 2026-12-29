/*
 * CBMC PSO Weak-Memory Verification Harness:
 *   1. Lock-free tail-embedded 64-word dirty-card bitmaps on large `___STILL`
 *      vectors (`lib/_mem/still-card-bitmap.inc.c`, `lib/_mem/generational-card-scan.inc.c`,
 *      `include/_gambit/runtime_mem_setup_exports.h.in`) & in-place Beltway
 *      survivor-retained still-hint compaction (`still_retained_count_`).
 *   2. C/FFI post-allocation write-barrier closure (`___FIELD_SET*`,
 *      `lib/os_setup.c`, `lib/_mem/hash-table-ops.inc.c`) & non-deferred
 *      `words_still_objs` accounting (`lib/_mem/still-and-object-allocation.inc.c`).
 *   3. Bounded-heap (`-:h`) physical-section free-space accounting with
 *      unsigned-underflow guard (`lib/_mem/heap-parameters.inc.c`,
 *      `lib/_mem/continuation-and-resize.inc.c`).
 *
 * Clean verification:
 *   cbmc --mm pso --bounds-check --unwind 6 still_vector_card_bitmap_and_overflow_pso.c
 *
 * Adversarial mutants (each must FAIL with rc=10):
 *   -DMUTANT_CACHE_HOT_STILL_WITH_DIRTY_CARDS
 *   -DMUTANT_MUTATOR_MEMSET_RACE_CLOBBER_CARD
 *   -DMUTANT_SHRINK_FORWARD_SHIFT_DROP_CARD
 *   -DMUTANT_SURV_RETAIN_FORCE_OVERFLOW
 *   -DMUTANT_SKIP_FULL_GC_CLEAR_TAIL_BITMAP
 *   -DMUTANT_RAW_CFFI_POST_ALLOC_STORE
 *   -DMUTANT_LARGE_STILL_SKIP_WORDS_STILL_OBJS
 *   -DMUTANT_BOUNDED_FREE_SPACE_UNDERFLOW
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

#define STILL_YOUNG_CLEAN     0u
#define STILL_MATURE_CLEAN    1u
#define STILL_MATURE_DIRTY    2u
#define STILL_MAJOR_MARK_BIT  4u
#define STILL_DIRTY_CARDS     8u
#define STILL_CARD_COUNT_UNIT 16u

#define OBJ_IMMEDIATE 0u
#define OBJ_YOUNG     1u
#define OBJ_SURVIVOR  2u
#define OBJ_MATURE    3u
#define OBJ_RECLAIMED 4u

/* --- Scenario 1: Concurrent 2-Core Sparse Card Marking + Shrink + Survivor Hint --- */

/* 4-card vector with 2-word backward-indexed tail bitmap (2 cards per word here) */
static uint32_t g_vec_cards[4] = { OBJ_IMMEDIATE, OBJ_IMMEDIATE, OBJ_IMMEDIATE, OBJ_IMMEDIATE };
static uint32_t g_vec_cur_cards = 4u;
static uint32_t g_alloc_end_bitmap[2] = { 0u, 0u }; /* [1] = end-1 (cards 0..1), [0] = end-2 (cards 2..3) */
static uint32_t g_still_mark = STILL_MATURE_CLEAN | STILL_MAJOR_MARK_BIT;
static uint8_t  g_wb_hot_still_cached = 0u;
static uint32_t g_hint_entries[2] = { 0u, 0u };
static uint32_t g_hint_count = 0u;
static uint32_t g_hint_overflow = 0u;
static uint32_t g_retained_count = 0u;
static uint8_t  g_core1_done = 0u;

static inline uint32_t *tail_bitmap_word(uint32_t cur_cards, uint32_t card_idx) {
#ifdef MUTANT_SHRINK_FORWARD_SHIFT_DROP_CARD
  /* BUG: indexing relative to shrunk `cur_cards` instead of immutable `alloc_end`! */
  uint32_t base_idx = (cur_cards > 2u) ? 1u : 0u;
  uint32_t w = card_idx / 2u;
  return &g_alloc_end_bitmap[(base_idx >= w) ? (base_idx - w) : 0u];
#else
  (void)cur_cards;
  /* Backward index from fixed allocation end: immune to ##vector-shrink! */
  return &g_alloc_end_bitmap[1u - (card_idx / 2u)];
#endif
}

static void mutator_sparse_store_card(uint32_t card_idx) {
  if (g_wb_hot_still_cached != 0u) {
    /* Fast path elided barrier trap because wb_hot_still_obj_ matched! */
    g_vec_cards[card_idx] = OBJ_YOUNG;
    return;
  }

  /* Lock-free atomic fetch_or into pre-zeroed tail bitmap BEFORE/WITHOUT memset */
  uint32_t *map = tail_bitmap_word(g_vec_cur_cards, card_idx);
  uint32_t bit = 1u << (card_idx % 2u);
  uint32_t added = 0u;

  __CPROVER_atomic_begin();
  if ((*map & bit) == 0u) {
    *map |= bit;
    added = 1u;
  }
  __CPROVER_atomic_end();

  __CPROVER_atomic_begin();
  uint32_t cur = g_still_mark;
  if ((cur & 3u) == STILL_MATURE_CLEAN) {
#ifdef MUTANT_MUTATOR_MEMSET_RACE_CLOBBER_CARD
    /* BUG: mutator-side memset zeroes a sibling core's concurrent fetch_or bit! */
    g_alloc_end_bitmap[0] = 0u;
    g_alloc_end_bitmap[1] = bit;
#endif
    g_still_mark = (cur & STILL_MAJOR_MARK_BIT) |
                   STILL_MATURE_DIRTY |
                   STILL_DIRTY_CARDS |
                   (added * STILL_CARD_COUNT_UNIT);
    if (g_hint_count < 2u) {
      g_hint_entries[g_hint_count++] = 1u;
    } else {
      g_hint_overflow = 1u;
    }
  } else if ((cur & (3u | STILL_DIRTY_CARDS)) == (STILL_MATURE_DIRTY | STILL_DIRTY_CARDS)) {
    g_still_mark = cur + (added * STILL_CARD_COUNT_UNIT);
  }
  __CPROVER_atomic_end();

#ifdef MUTANT_CACHE_HOT_STILL_WITH_DIRTY_CARDS
  g_wb_hot_still_cached = 1u;
#else
  if ((g_still_mark & STILL_DIRTY_CARDS) == 0u && (g_still_mark & 3u) == STILL_MATURE_DIRTY) {
    g_wb_hot_still_cached = 1u;
  }
#endif

  fence_release();
  g_vec_cards[card_idx] = OBJ_YOUNG;
}

static void stw_minor_gc_scan_and_compact(void) {
  fence_acquire();
  g_retained_count = 0u;

  /* Concurrent SATB mark bit MUST never be clobbered by still card transitions */
  assert((g_still_mark & STILL_MAJOR_MARK_BIT) != 0u);

  if ((g_still_mark & (3u | STILL_DIRTY_CARDS)) == (STILL_MATURE_DIRTY | STILL_DIRTY_CARDS)) {
    uint32_t words_to_scan = (g_vec_cur_cards + 1u) / 2u;
    uint32_t retained = 0u;
    for (uint32_t wi = 0u; wi < words_to_scan; wi++) {
      uint32_t *map = tail_bitmap_word(g_vec_cur_cards, wi * 2u);
      uint32_t bits = *map;
      uint32_t keep = 0u;
      for (uint32_t b = 0u; b < 2u; b++) {
        uint32_t c = wi * 2u + b;
        if (c >= g_vec_cur_cards) {
          break;
        }
        if ((bits & (1u << b)) != 0u) {
          if (g_vec_cards[c] == OBJ_YOUNG) {
            g_vec_cards[c] = OBJ_SURVIVOR;
            keep |= (1u << b);
          } else if (g_vec_cards[c] == OBJ_SURVIVOR) {
            g_vec_cards[c] = OBJ_MATURE;
          }
        }
      }
      *map = keep;
      if (keep != 0u) {
        retained = 1u;
      }
    }
    if (retained != 0u) {
      g_still_mark = (g_still_mark & STILL_MAJOR_MARK_BIT) | STILL_MATURE_DIRTY | STILL_DIRTY_CARDS;
      g_hint_entries[g_retained_count++] = 1u;
    } else {
      g_still_mark = (g_still_mark & STILL_MAJOR_MARK_BIT) | STILL_MATURE_CLEAN;
    }
  }

  /* Reclaim any unscanned young object remaining inside active [0..cur_cards) */
  for (uint32_t c = 0u; c < g_vec_cur_cards; c++) {
    if (g_vec_cards[c] == OBJ_YOUNG) {
      g_vec_cards[c] = OBJ_RECLAIMED;
    }
    assert(g_vec_cards[c] != OBJ_RECLAIMED);
  }

  /* Post-GC wb cache reset: compact retained hints without forcing overflow=1 */
  g_wb_hot_still_cached = 0u;
#ifdef MUTANT_SURV_RETAIN_FORCE_OVERFLOW
  g_hint_count = 0u;
  g_hint_overflow = (g_retained_count > 0u) ? 1u : 0u;
#else
  g_hint_count = g_retained_count;
  g_hint_overflow = 0u;
#endif
  assert(g_hint_overflow == 0u);
}

static void stw_full_gc_reset(void) {
  for (uint32_t c = 0u; c < g_vec_cur_cards; c++) {
    if (g_vec_cards[c] == OBJ_YOUNG || g_vec_cards[c] == OBJ_SURVIVOR) {
      g_vec_cards[c] = OBJ_MATURE;
    }
  }
#ifndef MUTANT_SKIP_FULL_GC_CLEAR_TAIL_BITMAP
  g_alloc_end_bitmap[0] = 0u;
  g_alloc_end_bitmap[1] = 0u;
#endif
  g_still_mark = STILL_MATURE_CLEAN;
  assert(g_alloc_end_bitmap[0] == 0u && g_alloc_end_bitmap[1] == 0u);
}

/* --- Scenario 2: C/FFI Post-Alloc Barrier & Non-Deferred Still Occupancy --- */

static void verify_cffi_and_large_still_accounting(void) {
  uint32_t c_struct_slot = OBJ_IMMEDIATE;
  uint8_t  c_struct_card_dirty = 0u;
  uint32_t ps_words_still_objs = 256u;
  uint32_t ps_words_deferred = 64u;
  uint32_t large_alloc_words = 4096u;

  /* Non-deferred VM-charged still allocation */
  ps_words_still_objs += ps_words_deferred;
  ps_words_deferred = 0u;
#ifndef MUTANT_LARGE_STILL_SKIP_WORDS_STILL_OBJS
  ps_words_still_objs += large_alloc_words;
#endif

  /* Post-allocation C structure field assignment (`___FIELD_SET_PS`) */
#ifndef MUTANT_RAW_CFFI_POST_ALLOC_STORE
  c_struct_card_dirty = 1u;
#endif
  c_struct_slot = OBJ_YOUNG;

  /* Minor GC checks card & recomputes VM occupied_words_still from ps_words_still_objs */
  if (c_struct_card_dirty != 0u) {
    c_struct_slot = OBJ_MATURE;
  } else if (c_struct_slot == OBJ_YOUNG) {
    c_struct_slot = OBJ_RECLAIMED;
  }
  assert(c_struct_slot == OBJ_MATURE);
  assert(ps_words_still_objs == 256u + 64u + 4096u);
}

/* --- Scenario 3: Bounded-Heap Physical-Section Free-Space Guard --- */

static void verify_bounded_heap_free_space(void) {
  uint32_t cap_sections = 24u;
  uint32_t nb_msections_assigned = 24u; /* 23 mature + 1 stack */
  uint32_t target_processor_count = 1u;
  uint64_t msection_words = 131072ull;
  uint64_t overflow_reserve = 4096ull;
  uint64_t free_space;

#ifdef MUTANT_BOUNDED_FREE_SPACE_UNDERFLOW
  /* BUG: unguarded unsigned subtraction wraps to ~0ULL >= overflow_reserve! */
  free_space = (uint64_t)(cap_sections - nb_msections_assigned - target_processor_count) * msection_words;
#else
  free_space =
    (cap_sections > nb_msections_assigned + target_processor_count)
    ? ((uint64_t)(cap_sections - nb_msections_assigned - target_processor_count) * msection_words)
    : 0ull;
#endif

  _Bool trigger_recoverable_overflow = (free_space < overflow_reserve);
  assert(trigger_recoverable_overflow);
}

static void core1_concurrent_sparse_writer(void) {
  mutator_sparse_store_card(1u);
  fence_release();
  g_core1_done = 1u;
}

int main(void) {
  /* True 2-thread PSO concurrency: Core 1 concurrently marks card 1 while
   * Core 0 marks card 0, followed by join, card 3 write, shrink from 4 cards
   * down to 2 cards, Minor GC card scan + survivor hint compaction, and Full GC. */
  __CPROVER_ASYNC_1: core1_concurrent_sparse_writer();

  mutator_sparse_store_card(0u);
  __CPROVER_assume(g_core1_done == 1u);
  fence_acquire();

  mutator_sparse_store_card(3u);

  /* Shrink vector length from 4 cards down to 2 cards (dropping card 3) */
  g_vec_cur_cards = 2u;

  stw_minor_gc_scan_and_compact();
  stw_full_gc_reset();

  verify_cffi_and_large_still_accounting();
  verify_bounded_heap_free_space();
  return 0;
}
