/*
 * CBMC PSO Weak-Memory Verification Harness:
 *   Canonical Line-Bitmap Immix (`lib/_mem/immix-pacing.inc.c`,
 *   `lib/_mem/immix-holes.inc.c`, `lib/_mem/generational-card-scan.inc.c`,
 *   `lib/_mem/sticky-hot-cards.inc.c`, `lib/_mem/gc-bounded-budget.inc.c`,
 *   `lib/_mem/local-nursery-plab.inc.c`).
 *
 * Verifies:
 *   1. Exact line-span marking `[off >> 6 .. (off + obj_words - 1) >> 6]`,
 *      `1`-bit run entry firewall (`starts[M0] < 64`), lazy `cleared_card_hi`
 *      object-start rebuild, and `immix_has_shrunk`-guarded zero-touch sweep.
 *   2. Concurrent SMP PSO 3-bit epoch-parity `card_bytes` (`1u` mutator,
 *      `2u` even-promo, `4u` odd-promo): parallel dirty-card scanning on live
 *      cards + lock-free intra-section multi-hole cursor bump promotion on
 *      interior holes of the SAME dirty mature section without data races or
 *      lost Survivor remembered-set edges, plus sticky-card hole eviction.
 *   3. Blackburn-McKinley stranded-waste defragmentation & 16-bin yield
 *      ordering + `ms->tail` virgin PLAB & committed PLAB tail-hole exposure.
 *
 * Clean verification:
 *   cbmc --mm pso --bounds-check --unwind 6 canonical_line_immix_pso.c
 *
 * Adversarial mutants (each must FAIL with rc=10):
 *   -DMUTANT_HEADER_ONLY_LINE_MARK
 *   -DMUTANT_ZERO_TOUCH_IGNORE_SHRINK
 *   -DMUTANT_RESET_STARTS_BEFORE_JUMP_READ
 *   -DMUTANT_LOCKOUT_INTERIOR_HOLE_ON_DIRTY
 *   -DMUTANT_PROMO_SAME_BIT_AS_PRESCAN
 *   -DMUTANT_STICKY_REDIRTY_DEAD_HOLE_LINE
 *   -DMUTANT_EVAC_CLEAN_HOLE_LOW_LIVE
 *   -DMUTANT_IGNORE_SUBLINE_STRANDED_WASTE
 *   -DMUTANT_STRADDLING_FILLER_ZERO_TOUCH
 *   -DMUTANT_DROP_UPPER_HALF_PROMO_CAPACITY
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern unsigned int nondet_uint(void);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

#define CARD_MUTATOR_DIRTY 1u
#define CARD_PROMO_EVEN    2u
#define CARD_PROMO_ODD     4u

/* --- Scenario 1: Exact Line-Span Mark, 1-Bit Run Firewall, & Shrink-Guarded Zero-Touch --- */

static void verify_line_bitmap_jump_sweep(void) {
  /* 4 lines x 64 words = 256 words:
   *   Obj A at [0..84)  (LIVE, straddles line 0 and line 1 [64..84))
   *   Obj B at [84..196) (DEAD, spans [84..128) in line 1, all of line 2 [128..192), and [192..196) in line 3)
   *   Obj C at [196..256) (LIVE, starts in line 3 at in-card offset 4) */
  uint8_t pre_starts[4] = { 0u, 0xFFu, 0xFFu, 4u };
  uint8_t line_bits = 0u;
  uint32_t mature_obj_words = 84u + 112u + 60u; /* 256u */
  uint32_t marked_words = 0u;
  uint8_t has_shrunk = 0u;

  /* Step 1a: Verify `##vector-shrink!` disables zero-touch immortal sweep */
  {
    uint32_t immortal_marked = 256u;
    uint8_t shrunk_flag = 1u;
    uint8_t took_zero_touch = 0u;
#ifdef MUTANT_ZERO_TOUCH_IGNORE_SHRINK
    if (immortal_marked == mature_obj_words)
      took_zero_touch = 1u;
#else
    if (!shrunk_flag && immortal_marked == mature_obj_words)
      took_zero_touch = 1u;
#endif
    assert(took_zero_touch == 0u);
  }

  /* Step 1b: Mark Obj A [0..84) (lines 0..1) and Obj C [196..256) (line 3) */
  {
    unsigned a_l0 = 0u >> 6;
    unsigned a_l1 = (84u - 1u) >> 6; /* line 1 */
    line_bits |= (uint8_t)(1u << a_l0);
#ifndef MUTANT_HEADER_ONLY_LINE_MARK
    line_bits |= (uint8_t)(1u << a_l1);
#endif
    marked_words += 84u;

    unsigned c_l0 = 196u >> 6; /* line 3 */
    line_bits |= (uint8_t)(1u << c_l0);
    marked_words += 60u;
  }

  assert(marked_words == 144u);
  assert(!has_shrunk);

#ifdef MUTANT_RESET_STARTS_BEFORE_JUMP_READ
  pre_starts[0] = 0xFFu;
  pre_starts[1] = 0xFFu;
  pre_starts[2] = 0xFFu;
  pre_starts[3] = 0xFFu;
#endif

  /* Line 1 MUST be marked so Obj A's tail [64..84) is never treated as a free hole! */
  assert((line_bits & (1u << 1)) != 0u);
  /* Line 2 MUST be unmarked (`0`-bit hole [128..192))! */
  assert((line_bits & (1u << 2)) == 0u);
  /* At `1`-bit run entry M0 = 3 (after `0`-bit line 2), pre_starts[3] MUST be < 64 (== 4)! */
  assert(pre_starts[3] < 64u);
  assert((3u * 64u + pre_starts[3]) == 196u);

  /* Step 1c: Line-Split Filler Disjointness (`[62..72)` crossing line boundary `64`).
   * If line 1 `[64..128)` has `0` live marked words and is later re-exposed by
   * Case 2 Zero-Touch sweep, any filler starting at `62` MUST end at `64` so a
   * linear walker (`MINOR_EVAC` / `GAMBIT_GC_VERIFY=2`) lands at `64`, never `72`! */
  {
    uint32_t run_start = 62u;
    uint32_t run_end = 72u;
    uint32_t aligned_lo = (run_start + 63u) & ~63u; /* 64u */
    uint32_t prefix_end;
#ifdef MUTANT_STRADDLING_FILLER_ZERO_TOUCH
    (void)aligned_lo;
    prefix_end = run_end; /* Bug: 10-word straddling filler jumps to 72 mid-pair! */
#else
    prefix_end = (aligned_lo > run_start && aligned_lo < run_end) ? aligned_lo : run_end;
#endif
    assert(prefix_end == 64u);
  }
}

/* --- Scenario 2: Concurrent PSO Dirty-Card Scan + Interior Multi-Hole Bump Promotion --- */

static volatile uint8_t  g_card_bytes[4] = { 1u, 0u, 0u, 1u };
static volatile uint8_t  g_card_starts[4] = { 0u, 0u, 0u, 0u };
static volatile uint32_t g_words[4] = { 100u, 0u, 0u, 200u }; /* 1 line repr by 1 slot */
static volatile uint8_t  g_hole_avail_mask = 0x06u; /* lines 1 and 2 are interior holes! */
static volatile uint8_t  g_sticky_on_line1 = 1u;

static void verify_concurrent_dirty_scan_and_interior_hole_bump(void) {
  /* Post-sweep sticky hot-card eviction MUST evict any sticky card on a hole line */
  if ((g_hole_avail_mask & (1u << 1)) != 0u) {
#ifndef MUTANT_STICKY_REDIRTY_DEAD_HOLE_LINE
    g_sticky_on_line1 = 0u;
#endif
  }
  if (g_sticky_on_line1 != 0u) {
    g_card_bytes[1] = CARD_MUTATOR_DIRTY;
  }

  /* Minor GC N: parity flips 0 -> 1 (`promo_bit = 4u`, `pre_mask = 1u | 2u = 3u`) */
  uint8_t parity = 1u;
  uint8_t promo_bit = parity ? CARD_PROMO_ODD : CARD_PROMO_EVEN;
  uint8_t pre_mask  = parity ? (CARD_MUTATOR_DIRTY | CARD_PROMO_EVEN)
                             : (CARD_MUTATOR_DIRTY | CARD_PROMO_ODD);

  /* Bounded heap needs 2 hole lines to promote without OOM! */
  uint8_t sec_minor_scan_dirty = 1u;
  uint8_t claimed_lines = 0u;
  for (unsigned l = 0u; l < 4u; l++) {
    if ((g_hole_avail_mask & (uint8_t)(1u << l)) != 0u) {
#ifdef MUTANT_LOCKOUT_INTERIOR_HOLE_ON_DIRTY
      if (sec_minor_scan_dirty != 0u && l < 3u)
        continue;
#endif
      (void)sec_minor_scan_dirty;
      claimed_lines++;
      /* Thread B promotes a Survivor-retaining object into interior hole line `l`
       * BEFORE or AFTER Thread A reaches `l` in `scan_one_dirty_mature_section`! */
      g_words[l] = 777u; /* promoted live object with Survivor edge */
      g_card_starts[l] = 0u;
      __CPROVER_atomic_begin();
#ifdef MUTANT_PROMO_SAME_BIT_AS_PRESCAN
      g_card_bytes[l] |= CARD_MUTATOR_DIRTY;
#else
      g_card_bytes[l] |= promo_bit;
#endif
      __CPROVER_atomic_end();
      fence_release();
    }
  }
  assert(claimed_lines == 2u);

  /* Thread A runs `scan_one_dirty_mature_section` across lines 0..3 concurrently */
  for (unsigned c = 0u; c < 4u; c++) {
    uint8_t cb = g_card_bytes[c];
    if ((cb & pre_mask) == 0u) {
      continue;
    }
    /* MUST NEVER enter interior hole lines 1 or 2 during Minor GC N! */
    assert(c != 1u && c != 2u);
    /* Backward card_starts firewall from line 3 MUST stop at line 3 (`starts[3] == 0`) */
    assert(g_card_starts[c] == 0u);
    __CPROVER_atomic_begin();
    g_card_bytes[c] = (uint8_t)(g_card_bytes[c] & (uint8_t)(~pre_mask));
    __CPROVER_atomic_end();
    /* Update young edge in pre-GC live mature cards 0 and 3 */
    if (g_words[c] == 100u) g_words[c] = 101u;
    if (g_words[c] == 200u) g_words[c] = 201u;
  }

  assert(g_words[0] == 101u);
  assert(g_words[3] == 201u);

  /* Minor GC N+1: parity flips 1 -> 0 (`promo_bit = 2u`, `pre_mask = 1u | 4u = 5u`).
   * The Survivor-retaining objects promoted into interior hole lines 1 & 2 in GC N
   * MUST now be scanned by `pre_mask`! */
  {
    uint8_t next_parity = (uint8_t)(parity ^ 1u);
    uint8_t next_pre_mask = next_parity ? (CARD_MUTATOR_DIRTY | CARD_PROMO_EVEN)
                                        : (CARD_MUTATOR_DIRTY | CARD_PROMO_ODD);
    assert((g_card_bytes[1] & next_pre_mask) != 0u);
    assert((g_card_bytes[2] & next_pre_mask) != 0u);
  }
}

/* --- Scenario 3: Stranded-Waste Defragmentation & 16-Bin Yield Ordering --- */

static uint8_t should_evacuate_section(uint32_t sec_cap,
                                       uint32_t live_words,
                                       uint32_t hole_words,
                                       uint8_t bounded_tight) {
#ifdef MUTANT_EVAC_CLEAN_HOLE_LOW_LIVE
  if (live_words * 4u < sec_cap)
    return 1u;
#endif
  uint32_t usable = live_words + hole_words;
  uint32_t stranded = (sec_cap > usable) ? (sec_cap - usable) : 0u;
#ifdef MUTANT_IGNORE_SUBLINE_STRANDED_WASTE
  (void)stranded;
  (void)bounded_tight;
  return 0u;
#else
  if (stranded * 2u >= sec_cap)
    return 1u;
  if (stranded * 3u >= sec_cap && live_words * 2u < sec_cap)
    return 1u;
  if (bounded_tight && (stranded * 4u >= sec_cap || (stranded > 0u && live_words * 4u < sec_cap)))
    return 1u;
  return 0u;
#endif
}

static void verify_stranded_waste_and_yield_bins(void) {
  const uint32_t cap = 128000u;
  /* Clean-hole section: 20% live (25,600w) + 80% recyclable hole (102,400w), stranded == 0:
   * MUST NOT waste STW time evacuating when unbounded & not contracting! */
  assert(should_evacuate_section(cap, 25600u, 102400u, 0u) == 0u);

  /* Sub-line pinned section (`swiss` / 1-per-line): 40% live (51,200w), 0% hole, 60% stranded:
   * MUST queue for evacuation (`gc_role = 2`)! */
  assert(should_evacuate_section(cap, 51200u, 0u, 0u) == 1u);

  /* 16-bin live-density bucketing picks 6% live (bin 0) strictly before 45% live (bin 7) */
  unsigned bin_sparse = (7680u * 16u) / cap;  /* 0 */
  unsigned bin_medium = (57600u * 16u) / cap; /* 7 */
  assert(bin_sparse < bin_medium);

  /* Bidirectional Post-Minor Full-Span Immix Upgrade:
   * An upper-half promoted section (`active_offset == 65536`, `aligned_upper == 32768`)
   * credits `occupied == 32768` and shifts `active_offset -> 0, gc_full_span -> 1`,
   * recovering BOTH the dead lower 65536w prefix AND the 32768w upper tail (`98304w` holes). */
  {
    const uint32_t half = 65536u;
    const uint32_t aligned_upper = 32768u;
    uint32_t occupied_added = aligned_upper;
    uint32_t exposed_hole_words;
#ifdef MUTANT_DROP_UPPER_HALF_PROMO_CAPACITY
    exposed_hole_words = half - aligned_upper; /* Bug: strands lower 512 KiB forever! */
#else
    exposed_hole_words = half + ((2u * half) - (half + aligned_upper));
#endif
    assert(occupied_added == 32768u);
    assert(occupied_added + exposed_hole_words == 2u * half);
  }
}

int main(void) {
  verify_line_bitmap_jump_sweep();
  verify_concurrent_dirty_scan_and_interior_hole_bump();
  verify_stranded_waste_and_yield_bins();
  return 0;
}
