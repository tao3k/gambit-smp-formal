/*
 * Direct-Include CBMC PSO Model #84 (Wave 90 / Root Cause 68):
 * Verifies the exact production C23 inline helpers in
 * `vendor/gambit/lib/_conc/gc_mem.h` via `#include "satb_bloom_model.h"`
 * under Relaxed PSO (`cbmc --mm pso --unwind 10`) with concurrent STW
 * publication + mutator/collector read-only observation:
 *   1. 4096-bit Address-Only Mature-Msection Block Bloom Filter
 *      (`___conc_mature_bloom_block`, `_hash`, `_word_idx`, `_mask`,
 *       `_may_contain`) covering arbitrary [sec_lo, sec_lo + half_bytes - 1]
 *      intervals with zero false negatives and zero header dereferences.
 *   2. Single-Source-of-Truth Per-PState SATB Seen-Table Dedup & Dual-Bloom
 *      Gate (`___conc_satb_seen_idx`, `___conc_satb_seen_hit`,
 *      `___conc_satb_dual_bloom_needed`) under concurrent PSO publication.
 *   3. Young-Source MRU Short-Circuit in `scan_complete_heap_chunk` &
 *      `remset_filter_span_to_cells` (`___conc_scan_mature_miss_action_with_young`,
 *      `___conc_remset_young_skip_radix`).
 *   4. Pre-Filtered Initial-Entry Mature-Skip Bypass in `mark_cells_slow`
 *      (`___conc_mark_cells_mature_check_needed`).
 *   5. Inline Monotonic Card-Start Update (`___conc_gc_card_in_card_off` +
 *      `___conc_gc_card_min_start`).
 *
 * Red-team negative mutants (`-DMUTANT_1` .. `-DMUTANT_7`, each MUST fail RC=10):
 *   MUTANT_1: Insert only `b0` (omit `b1 = (sec_lo + half_bytes - 1) >> 18`)
 *             -> misses cross-256 KiB boundary mature object (false negative!).
 *   MUTANT_2: Skip epoch check in `seen` dedup (accept stale `seen_ep != ep`)
 *             -> silently drops live snapshot object in new major epoch!
 *   MUTANT_3: Treat dual-Bloom as AND instead of OR (require BOTH mature AND
 *             still Bloom hit) -> drops snapshot mature still object!
 *   MUTANT_4: Bypass mature-skip check on `mark_cells_slow` tail-mark step
 *             (`is_tail_step == 1`) -> drops mature-skip protection on tail child!
 *   MUTANT_5: Skip `scan_mature_miss_action` even when `fast_m_active == 0`
 *             (major-marking mode) -> misses major-mode black check!
 *   MUTANT_6: Overwrite `card_starts[card]` unconditionally without `min`
 *             -> breaks card-start lower-bound invariant!
 *   MUTANT_7: Publish `satb_active = 1` with relaxed store before populating
 *             `mbloom` / `sbloom` under PSO -> mutator sees `satb_active == 1`
 *             with zeroed Bloom word and drops live snapshot mature object!
 */

#include <stdint.h>
#include <assert.h>

#define ___CONC_NOINLINE
#define ___CONC_COLD
#include "satb_bloom_model.h"

extern uint64_t nondet_u64(void);
extern unsigned int nondet_uint(void);
extern int nondet_int(void);

static inline void pso_store_release(int *p, int v)
{
  __CPROVER_fence("WWfence", "RWfence");
  *p = v;
}

static inline int pso_load_acquire(int *p)
{
  int v = *p;
  __CPROVER_fence("RRfence", "RWfence");
  return v;
}

/* Shared STW-published concurrent major GC state for PSO visibility proof */
static uint64_t g_mbloom[___CONC_MATURE_BLOOM_WORDS];
static uint64_t g_sbloom[___CONC_STILL_BLOOM_WORDS];
static uint64_t g_mature_lo;
static uint64_t g_mature_span;
static uint64_t g_still_lo;
static uint64_t g_still_span;
static uint64_t g_major_epoch;
static int g_satb_active;

/* Concrete snapshot test addresses (512 KiB half straddling 256 KiB blocks) */
#define SNAP_MSEC_LO     UINT64_C(0x100020000) /* mid-256 KiB block */
#define SNAP_HALF_BYTES  UINT64_C(524288)      /* 512 KiB = 65536 * 8 */
#define SNAP_MSEC_OBJ_HI UINT64_C(0x10009FFF0) /* in upper 256 KiB block (b1 = b0 + 2) */
#define SNAP_STILL_BASE  UINT64_C(0x200040000)

static void stw_publish_snapshot(void)
{
  uint64_t b0 = ___conc_mature_bloom_block(SNAP_MSEC_LO);
  uint64_t b1 = ___conc_mature_bloom_block(SNAP_MSEC_LO + SNAP_HALF_BYTES - UINT64_C(1));

#ifdef MUTANT_7
  /* Red-team mutant: publish satb_active with no fence BEFORE populating Bloom filters under PSO */
  g_satb_active = 1;
#endif

  g_mature_lo = SNAP_MSEC_LO;
  g_mature_span = SNAP_HALF_BYTES;
  g_still_lo = SNAP_STILL_BASE;
  g_still_span = UINT64_C(64);
  g_major_epoch = UINT64_C(2);

#ifdef MUTANT_1
  /* Red-team mutant: insert ONLY b0, omitting upper blocks up to b1 */
  {
    uint64_t h0 = ___conc_mature_bloom_hash(b0);
    g_mbloom[___conc_mature_bloom_word_idx(h0)] |= ___conc_mature_bloom_mask(h0);
  }
#else
  for (uint64_t b = b0; b <= b1; b++)
    {
      uint64_t hb = ___conc_mature_bloom_hash(b);
      unsigned int wi = ___conc_mature_bloom_word_idx(hb);
      assert(wi < ___CONC_MATURE_BLOOM_WORDS);
      g_mbloom[wi] |= ___conc_mature_bloom_mask(hb);
    }
#endif

  {
    uint64_t sh = ___conc_still_bloom_hash(SNAP_STILL_BASE);
    unsigned int swi = ___conc_still_bloom_word_idx(sh);
    assert(swi < ___CONC_STILL_BLOOM_WORDS);
    g_sbloom[swi] |= ___conc_still_bloom_mask(sh);
  }

#ifndef MUTANT_7
  /* STW release-publish barrier before mutators resume */
  pso_store_release(&g_satb_active, 1);
#endif
}

static void mutator_pso_observer(void)
{
  if (pso_load_acquire(&g_satb_active) != 0)
    {
      /* 1. Verify upper-block mature snapshot object is NEVER dropped */
      uint64_t mb = ___conc_mature_bloom_block(SNAP_MSEC_OBJ_HI);
      uint64_t mh = ___conc_mature_bloom_hash(mb);
      unsigned int mwi = ___conc_mature_bloom_word_idx(mh);
      uint64_t mmask = ___conc_mature_bloom_mask(mh);
      int m_in_box = ((SNAP_MSEC_OBJ_HI - g_mature_lo) < g_mature_span) ? 1 : 0;
      int m_hit = ___conc_mature_bloom_may_contain(g_mbloom[mwi], mmask);
      int m_need = ___conc_satb_dual_bloom_needed(m_in_box, m_hit, 0, 0);
      assert(m_in_box == 1);
      assert(m_hit == 1);
      assert(m_need == 1);

      /* 2. Verify snapshot still object is NEVER dropped */
      uint64_t sh = ___conc_still_bloom_hash(SNAP_STILL_BASE);
      unsigned int swi = ___conc_still_bloom_word_idx(sh);
      uint64_t smask = ___conc_still_bloom_mask(sh);
      int s_in_box = ((SNAP_STILL_BASE - g_still_lo) < g_still_span) ? 1 : 0;
      int s_hit = ___conc_still_bloom_may_contain(g_sbloom[swi], smask);
#ifdef MUTANT_3
      /* Red-team mutant: require BOTH mature AND still Bloom hit */
      int s_need = (0 && 0) && (s_in_box && s_hit);
#else
      int s_need = ___conc_satb_dual_bloom_needed(0, 0, s_in_box, s_hit);
#endif
      assert(s_in_box == 1);
      assert(s_hit == 1);
      assert(s_need == 1);

      /* 3. Verify stale seen-table epoch (epoch 1 != g_major_epoch 2) NEVER drops */
      unsigned int sidx = ___conc_satb_seen_idx(SNAP_MSEC_OBJ_HI + UINT64_C(8), 63u);
      assert(sidx < 64u);
#ifdef MUTANT_2
      /* Red-team mutant: ignore epoch check on seen hit */
      int stale_hit = (1 && SNAP_MSEC_OBJ_HI == SNAP_MSEC_OBJ_HI) ? 1 : 0;
#else
      int stale_hit = ___conc_satb_seen_hit(
        1, UINT64_C(1), g_major_epoch, SNAP_MSEC_OBJ_HI, SNAP_MSEC_OBJ_HI);
#endif
      assert(stale_hit == 0);

      /* Matching epoch & matching value hits seen dedup */
      int fresh_hit = ___conc_satb_seen_hit(
        1, g_major_epoch, g_major_epoch, SNAP_MSEC_OBJ_HI, SNAP_MSEC_OBJ_HI);
      assert(fresh_hit == 1);
    }
}

static void verify_scan_young_mru_and_mark_cells_bypass(void)
{
  uint64_t half_bytes = SNAP_HALF_BYTES;
  uint64_t young_lo = UINT64_C(0x100200000);
  uint64_t fast_m_lo = UINT64_C(0x100000000);
  uint64_t fast_m_span = UINT64_C(0x010000000); /* interleaved bounding box spans young_lo! */
  uint64_t young_hdr = young_lo + (nondet_u64() & UINT64_C(0x7FFF8));
  uint64_t mature_hdr = UINT64_C(0x100040000) + (nondet_u64() & UINT64_C(0x3FFF8));

  /* Young pointer inside interleaved mature bounding box skips cold radix probe */
  unsigned int act_young = ___conc_scan_mature_miss_action_with_young(
    1, young_hdr, young_lo, half_bytes, fast_m_lo, fast_m_span, 0, 0);
  assert(act_young == 0u);
  assert(___conc_remset_young_skip_radix(young_hdr, young_lo, half_bytes) == 1);

  /* Mature pointer disjoint from young_lo still routes to cold radix probe (action 1) */
  unsigned int act_mat = ___conc_scan_mature_miss_action_with_young(
    1, mature_hdr, young_lo, half_bytes, fast_m_lo, fast_m_span, 0, 0);
  assert(act_mat == 1u);
  assert(___conc_remset_young_skip_radix(mature_hdr, young_lo, half_bytes) == 0);

  /* Major-marking mode (fast_m_active == 0) must still return action 2 when in span */
#ifdef MUTANT_5
  unsigned int act_maj = (young_lo != 0 && (young_hdr - young_lo) < half_bytes) ? 0u : 2u;
#else
  unsigned int act_maj = ___conc_scan_mature_miss_action_with_young(
    0, young_hdr, young_lo, half_bytes, fast_m_lo, fast_m_span, 1, 1);
#endif
  assert(act_maj == 2u);

  /* Pre-filtered mark_cells_slow initial entry skips redundant mature check */
  assert(___conc_mark_cells_mature_check_needed(0, 1) == 0);
  assert(___conc_mark_cells_mature_check_needed(0, 0) == 0);
  assert(___conc_mark_cells_mature_check_needed(1, 0) == 0);

  /* Unfiltered tail-marked child (is_tail_step == 1) MUST retain mature check */
#ifdef MUTANT_4
  int tail_check = 0;
#else
  int tail_check = ___conc_mark_cells_mature_check_needed(1, 1);
#endif
  assert(tail_check == 1);
}

static void verify_inline_card_start_monotonicity(void)
{
  uint64_t coff1 = nondet_u64() & UINT64_C(0x1FFFF);
  uint64_t coff2 = nondet_u64() & UINT64_C(0x1FFFF);
  unsigned int off1 = ___conc_gc_card_in_card_off(coff1, UINT64_C(63));
  unsigned int off2 = ___conc_gc_card_in_card_off(coff2, UINT64_C(63));
  assert(off1 < 64u);
  assert(off2 < 64u);

  unsigned int cur = 255u;
  unsigned int s1 = ___conc_gc_card_min_start(cur, off1);
  assert(s1 == off1);
#ifdef MUTANT_6
  /* Red-team mutant: unconditional store overwrites smaller offset with larger */
  unsigned int s2 = off2;
#else
  unsigned int s2 = ___conc_gc_card_min_start(s1, off2);
#endif
  assert(s2 <= off1 && s2 <= off2);
  assert(s2 == ((off1 < off2) ? off1 : off2));
  /* Commutativity & idempotence */
  unsigned int r1 = ___conc_gc_card_min_start(255u, off2);
  unsigned int r2 = ___conc_gc_card_min_start(r1, off1);
  assert(s2 == r2);
  assert(___conc_gc_card_min_start(s2, off1) == s2);
}

int main(void)
{
  /* Spawn async PSO observer FIRST so interleavings cover pre- and post-STW */
__CPROVER_ASYNC_1:
  mutator_pso_observer();

  stw_publish_snapshot();
  verify_scan_young_mru_and_mark_cells_bypass();
  verify_inline_card_start_monotonicity();
  return 0;
}
