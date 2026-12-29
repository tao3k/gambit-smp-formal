/*
 * CBMC PSO Weak-Memory Verification Harness:
 *   1. Per-Processor Sticky Hot-Card Controller (`lib/_mem/sticky-hot-cards.inc.c`,
 *      `lib/_mem/write-barrier.inc.c`, `lib/_mem/hint-tables.inc.c`):
 *      intra-interval mature->mature storm breaker, 3-streak -> 8-interval lease
 *      pinning, post-Minor card re-dirtying, SMP `local_young_escaped_` coherence,
 *      and `evac_tracked_state_` / `FULL_COMPACT` cache invalidation.
 *   2. Concurrent 2-Core Tail-Embedded Dirty-Card Bitmaps on Large `___STILL`
 *      `___sWEAK` Strong & Weak GC Hash Tables (`lib/_mem/still-card-bitmap.inc.c`,
 *      `lib/_mem/generational-card-scan.inc.c`, `lib/_mem/weak-table-sweep.inc.c`)
 *      with boundary-straddling `(key, val)` pair alignment & survivor dense
 *      threshold crossover (`drewc #6535`).
 *
 * Clean verification:
 *   cbmc --mm pso --bounds-check --unwind 6 sticky_hot_cards_and_gcht_bitmap_pso.c
 *
 * Adversarial mutants (each must FAIL with rc=10):
 *   -DMUTANT_STICKY_SKIP_REDIRTY_ON_MINOR
 *   -DMUTANT_STICKY_CACHE_WITHOUT_LOCAL_ESCAPE
 *   -DMUTANT_STICKY_KEEP_CACHE_UNDER_EVAC_TRACKED
 *   -DMUTANT_STICKY_KEEP_ACROSS_FULL_COMPACT
 *   -DMUTANT_STRONG_GCHT_SKIP_KEY_MOVED
 *   -DMUTANT_WEAK_GCHT_CLEAR_BITMAP_PHASE1
 *   -DMUTANT_WEAK_GCHT_DROP_STRADDLING_PAIR
 *   -DMUTANT_RETAINED_CARDS_SKIP_DENSE_CROSSOVER
 *   -DMUTANT_SAME3_SKIP_STRADDLING_END_CARD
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

#define OBJ_IMMEDIATE   0u
#define OBJ_YOUNG_ALIVE 1u
#define OBJ_YOUNG_DEAD  2u
#define OBJ_SURVIVOR    3u
#define OBJ_MATURE      4u
#define OBJ_DELETED     5u

#define STILL_MATURE_CLEAN    1u
#define STILL_MATURE_DIRTY    2u
#define STILL_MAJOR_MARK_BIT  4u
#define STILL_DIRTY_CARDS     8u
#define STILL_CARD_COUNT_UNIT 16u

/* --- Scenario 1: Sticky Hot-Card Controller + SMP Local-Nursery & EVAC_TRACKED Coherence --- */

static void verify_sticky_hot_cards_lifecycle(void) {
  uint8_t  card_byte = 0u;
  uint8_t  sec_dirty_any = 0u;
  uint8_t  wb_card_cached = 0u;
  uint8_t  wb_hot_cached = 0u;
  uint8_t  local_young_escaped = 0u;
  uint8_t  evac_tracked_state = 0u;
  uint16_t sticky_hits = 0u;
  uint8_t  sticky_streak = 0u;
  uint8_t  sticky_lease = 0u;
  uint32_t mature_slot = OBJ_MATURE;

  /* 3 consecutive Minor intervals with 4 mature->mature BTQ hits each -> pins lease=8 */
  for (unsigned interval = 0u; interval < 3u; interval++) {
    for (unsigned h = 0u; h < 4u; h++) {
      if (!wb_hot_cached) {
        sticky_hits++;
        if (sticky_hits >= 4u && evac_tracked_state == 0u) {
#ifndef MUTANT_STICKY_CACHE_WITHOUT_LOCAL_ESCAPE
          local_young_escaped = 1u;
#endif
          card_byte = 1u;
          sec_dirty_any = 1u;
          wb_card_cached = 1u;
          wb_hot_cached = 1u;
        }
      }
      mature_slot = OBJ_MATURE;
    }
    assert(wb_hot_cached == 1u);

    /* Subsequent young write takes fast inline wb_hot_cached path! */
    mature_slot = OBJ_YOUNG_ALIVE;
    if (!wb_hot_cached) {
      local_young_escaped = 1u;
      card_byte = 1u;
      sec_dirty_any = 1u;
    }

    /* Core-private local nursery GC runs only if local_young_escaped == 0: must NOT UAF! */
    if (local_young_escaped == 0u) {
      /* Local nursery GC would miss mature_slot in unrecorded mature card! */
      assert(mature_slot != OBJ_YOUNG_ALIVE);
    }

    /* Global Minor GC scans dirty cards & advances sticky lease */
    if (card_byte != 0u && sec_dirty_any != 0u) {
      if (mature_slot == OBJ_YOUNG_ALIVE)
        mature_slot = OBJ_MATURE;
    }
    assert(mature_slot == OBJ_MATURE);

    /* Minor finalize resets card_bytes & caches, then advances sticky table */
    card_byte = 0u;
    sec_dirty_any = 0u;
    wb_card_cached = 0u;
    wb_hot_cached = 0u;
    local_young_escaped = 0u;

    if (sticky_lease > 0u) {
      sticky_lease--;
      sticky_hits = 0u;
    } else if (sticky_hits >= 4u) {
      sticky_hits = 0u;
      sticky_streak++;
      if (sticky_streak >= 3u) {
        sticky_lease = 8u;
        sticky_streak = 0u;
      }
    }

    if (sticky_lease > 0u) {
#ifndef MUTANT_STICKY_SKIP_REDIRTY_ON_MINOR
      card_byte = 1u;
      sec_dirty_any = 1u;
#endif
      if (evac_tracked_state == 0u) {
#ifndef MUTANT_STICKY_CACHE_WITHOUT_LOCAL_ESCAPE
        local_young_escaped = 1u;
#endif
        wb_card_cached = 1u;
        wb_hot_cached = 1u;
      }
    }
  }

  /* Now sticky_lease == 8 and card is pre-cached across Minor GC!
   * Verify young store on the very first op of interval 4 is NOT lost by Minor GC! */
  assert(sticky_lease == 8u);
  assert(wb_hot_cached == 1u);
  mature_slot = OBJ_YOUNG_ALIVE;
  if (!wb_hot_cached) {
    card_byte = 1u;
    sec_dirty_any = 1u;
  }
  if (card_byte != 0u && sec_dirty_any != 0u && mature_slot == OBJ_YOUNG_ALIVE) {
    mature_slot = OBJ_MATURE;
  }
  assert(mature_slot == OBJ_MATURE);

  /* Arming EVAC_TRACKED cohort MUST flush wb_card_cached & wb_hot_cached so
   * mature -> evac_tracked inbound stores enter the cold barrier! */
  evac_tracked_state = 1u;
#ifndef MUTANT_STICKY_KEEP_CACHE_UNDER_EVAC_TRACKED
  wb_card_cached = 0u;
  wb_hot_cached = 0u;
#endif
  assert(wb_card_cached == 0u && wb_hot_cached == 0u);

  /* Full Cheney compaction moves mature sections and MUST reset sticky table! */
#ifndef MUTANT_STICKY_KEEP_ACROSS_FULL_COMPACT
  sticky_lease = 0u;
  sticky_streak = 0u;
  sticky_hits = 0u;
  wb_card_cached = 0u;
  wb_hot_cached = 0u;
#endif
  assert(sticky_lease == 0u);
}

/* --- Scenario 2: Concurrent 2-Core Weak & Strong ___sWEAK GC Hash Table Card Bitmap --- */

/* 4-card GCHT body (cards of 2 words each for tractable model checking):
 *   slots 0..1 (card 0): header metadata (KEY0 = 1, so pair 0 straddles slot 1 [card 0] & slot 2 [card 1]!)
 *   slot 1 (card 0) = key0, slot 2 (card 1) = val0 (boundary-straddling pair!)
 *   slot 3 (card 1) = key1, slot 4 (card 2) = val1
 *   slot 5 (card 2) = key2, slot 6 (card 3) = val2 */
static uint32_t g_gcht_slots[8] = {
  OBJ_IMMEDIATE,
  OBJ_MATURE, OBJ_MATURE,
  OBJ_MATURE, OBJ_MATURE,
  OBJ_MATURE, OBJ_MATURE,
  OBJ_IMMEDIATE
};
static uint32_t g_gcht_bitmap = 0u;
static uint32_t g_gcht_mark = STILL_MATURE_CLEAN | STILL_MAJOR_MARK_BIT;
static uint8_t  g_gcht_key_moved = 0u;
static uint8_t  g_worker_done = 0u;

static void gcht_atomic_dirty_slot(uint32_t slot_idx) {
  uint32_t card = slot_idx / 2u;
  uint32_t bit = 1u << card;
  uint32_t added = 0u;

  __CPROVER_atomic_begin();
  if ((g_gcht_bitmap & bit) == 0u) {
    g_gcht_bitmap |= bit;
    added = 1u;
  }
  __CPROVER_atomic_end();

  __CPROVER_atomic_begin();
  uint32_t cur = g_gcht_mark;
  if ((cur & 3u) == STILL_MATURE_CLEAN) {
    g_gcht_mark = (cur & STILL_MAJOR_MARK_BIT) |
                  STILL_MATURE_DIRTY |
                  STILL_DIRTY_CARDS |
                  (added * STILL_CARD_COUNT_UNIT);
  } else if ((cur & (3u | STILL_DIRTY_CARDS)) == (STILL_MATURE_DIRTY | STILL_DIRTY_CARDS)) {
    g_gcht_mark = cur + (added * STILL_CARD_COUNT_UNIT);
  }
  __CPROVER_atomic_end();
}

static void core1_weak_straddling_val_writer(void) {
  /* Core 1 writes a dead-to-be young weak value into slot 2 (card 1), whose
   * paired key0 sits at slot 1 (card 0 — CLEAN!) */
  g_gcht_slots[2] = OBJ_YOUNG_DEAD;
  fence_release();
  gcht_atomic_dirty_slot(2u);
  fence_release();
  g_worker_done = 1u;
}

/* --- Scenario 1b: 256-Slot GF(2)-Striped Ring & Card-Straddling BTQ SAME3 --- */

static inline uint32_t wb_hot_card_ring_idx(uintptr_t addr) {
  uintptr_t u = addr >> 9u;
  return (uint32_t)((u ^ (u >> 6u)) & 255u);
}

static void verify_gf2_striped_256_ring_and_straddling_same3(void) {
  uintptr_t hot_ring[256] = {0};

  /* Two distinct 1 MiB self-aligned sections (stack_msection_ at 0x100000,
   * mature_msection_ at 0x200000) both using card offset 0 (+0x000) MUST map
   * to disjoint 32-slot stripes in the 256-slot GF(2)-striped ring! */
  uintptr_t stack_card0  = (uintptr_t)0x100000u;
  uintptr_t mature_card0 = (uintptr_t)0x200000u;
  uint32_t idx_stack  = wb_hot_card_ring_idx(stack_card0);
  uint32_t idx_mature = wb_hot_card_ring_idx(mature_card0);
  assert(idx_stack != idx_mature);
  hot_ring[idx_stack]  = stack_card0;
  hot_ring[idx_mature] = mature_card0;
  assert(hot_ring[idx_stack] == stack_card0 && hot_ring[idx_mature] == mature_card0);

  /* Card-straddling BTQ SAME3 store: s1 sits on sticky-cached mature_card0 (0x2001F8),
   * while s3 straddles onto clean mature_card1 (0x200208)! */
  uintptr_t a1 = mature_card0 + 0x1F8u;
  uintptr_t a3 = mature_card0 + 0x208u;
  uint8_t card1_dirty = 0u;
  uintptr_t hc1 = hot_ring[wb_hot_card_ring_idx(a1)];
  uintptr_t hc3 = hot_ring[wb_hot_card_ring_idx(a3)];
#ifdef MUTANT_SAME3_SKIP_STRADDLING_END_CARD
  /* BUG: checks only start endpoint a1 against hc1, missing clean straddling card C+1! */
  uint8_t need_trap = (((a1 ^ hc1) >> 9u) != 0u) ? 1u : 0u;
#else
  uint8_t need_trap = ((((a1 ^ hc1) | (a3 ^ hc3)) >> 9u) != 0u) ? 1u : 0u;
#endif
  if (need_trap != 0u) {
    card1_dirty = 1u;
  }
  assert(card1_dirty == 1u);
}

int main(void) {
  verify_sticky_hot_cards_lifecycle();
  verify_gf2_striped_256_ring_and_straddling_same3();

  /* Launch Core 1 writing boundary-straddling weak value at slot 2 (card 1) */
  __CPROVER_ASYNC_1: core1_weak_straddling_val_writer();

  /* Core 0 concurrently writes a live young key at slot 5 (card 2) that survives into Beltway survivor */
  g_gcht_slots[5] = OBJ_YOUNG_ALIVE;
  g_gcht_slots[6] = OBJ_MATURE;
  fence_release();
  gcht_atomic_dirty_slot(5u);

  if (g_worker_done == 1u) {
    fence_acquire();

    /* First verify Strong-Key KEY_MOVED flag on single-pass strong GCHT card scan */
    {
      uint8_t strong_key_moved = 0u;
      if ((g_gcht_bitmap & (1u << 2u)) != 0u && g_gcht_slots[5] == OBJ_YOUNG_ALIVE) {
#ifndef MUTANT_STRONG_GCHT_SKIP_KEY_MOVED
        strong_key_moved = 1u;
#endif
      }
      assert(strong_key_moved == 1u);
    }

    /* Now verify 2-Phase Weak-Keys + Weak-Vals GCHT Minor GC card scan (KEY0 = 1):
     * Phase 1 claims g_gcht_mark -> MATURE_CLEAN | STILL_DIRTY_CARDS while preserving g_gcht_bitmap! */
    uint32_t saved_mark = g_gcht_mark;
    assert((saved_mark & (3u | STILL_DIRTY_CARDS)) == (STILL_MATURE_DIRTY | STILL_DIRTY_CARDS));
    g_gcht_mark = (saved_mark & STILL_MAJOR_MARK_BIT) | STILL_MATURE_CLEAN | STILL_DIRTY_CARDS;
#ifdef MUTANT_WEAK_GCHT_CLEAR_BITMAP_PHASE1
    g_gcht_bitmap = 0u;
#endif

    /* Phase 2 (`process_still_gcht_dirty_cards`) sweeps aligned `(key, val)` pairs
     * overlapping set card bits in `g_gcht_bitmap`, with dense_card_limit = 1 here
     * so 1 retained survivor card triggers dense crossover check! */
    uint32_t bits = g_gcht_bitmap;
    uint32_t keep = 0u;
    uint32_t retained_cards = 0u;
    for (uint32_t c = 0u; c < 4u; c++) {
      if ((bits & (1u << c)) != 0u) {
        uint32_t lo = c * 2u;
        uint32_t hi = lo + 2u;
        if (lo < 1u) lo = 1u;
        if (hi > 7u) hi = 7u;
        if (lo >= hi) continue;
#ifdef MUTANT_WEAK_GCHT_DROP_STRADDLING_PAIR
        /* BUG: fails to align downward to KEY0=1 parity, skipping pair (1, 2) when c=1 (lo=2)! */
        uint32_t pair_lo = lo + ((lo - 1u) & 1u);
#else
        uint32_t pair_lo = lo - ((lo - 1u) & 1u);
#endif
        uint32_t pair_hi = hi + ((hi - 1u) & 1u);
        if (pair_hi > 7u) pair_hi = 7u;
        for (uint32_t pi = pair_lo; pi + 1u < pair_hi; pi += 2u) {
          if (g_gcht_slots[pi] == OBJ_YOUNG_ALIVE) {
            g_gcht_slots[pi] = OBJ_SURVIVOR;
            g_gcht_key_moved = 1u;
          }
          if (g_gcht_slots[pi] == OBJ_YOUNG_DEAD || g_gcht_slots[pi + 1u] == OBJ_YOUNG_DEAD) {
            g_gcht_slots[pi] = OBJ_DELETED;
            g_gcht_slots[pi + 1u] = OBJ_IMMEDIATE;
          }
        }
        for (uint32_t idx = lo; idx < hi; idx++) {
          if (g_gcht_slots[idx] == OBJ_SURVIVOR) {
            keep |= (1u << c);
            retained_cards++;
            break;
          }
        }
      }
    }
    g_gcht_bitmap = keep;

    /* Straddling pair (slot 1, slot 2) MUST have been tombstoned even though card 0 was clean! */
    assert(g_gcht_slots[1] == OBJ_DELETED && g_gcht_slots[2] == OBJ_IMMEDIATE);
    /* Surviving young key at slot 5 MUST be forwarded to survivor with KEY_MOVED set! */
    assert(g_gcht_slots[5] == OBJ_SURVIVOR && g_gcht_key_moved == 1u);
    assert(retained_cards == 1u);

    /* Retained-card dense crossover (`drewc #6535`): when retained_cards >= dense_card_limit (1),
     * must clear tail bitmap and switch to whole-object STILL_MATURE_DIRTY! */
    uint32_t dense_card_limit = 1u;
#ifdef MUTANT_RETAINED_CARDS_SKIP_DENSE_CROSSOVER
    g_gcht_mark = (g_gcht_mark & STILL_MAJOR_MARK_BIT) | STILL_MATURE_DIRTY | STILL_DIRTY_CARDS;
#else
    if (retained_cards >= dense_card_limit) {
      g_gcht_bitmap = 0u;
      g_gcht_mark = (g_gcht_mark & STILL_MAJOR_MARK_BIT) | STILL_MATURE_DIRTY;
    }
#endif
    assert((g_gcht_mark & (3u | STILL_DIRTY_CARDS)) == STILL_MATURE_DIRTY);
    assert(g_gcht_bitmap == 0u);
    assert((g_gcht_mark & STILL_MAJOR_MARK_BIT) != 0u);
  }

  return 0;
}
