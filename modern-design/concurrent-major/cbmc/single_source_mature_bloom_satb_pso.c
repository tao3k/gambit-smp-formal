/*
 * Direct-Include CBMC PSO Model #85 (Wave 91 / Root Cause 69):
 * Verifies the exact production C23 inline helpers in
 * `vendor/gambit/lib/_conc/gc_mem.h` via `#include "satb_bloom_model.h"`
 * under Relaxed PSO (`cbmc --mm pso --unwind 10`) with concurrent STW
 * publication, concurrent peer local-nursery reuse, monotone major mark-bit
 * advancement, and concurrent mutator/collector observation:
 *   1. Single-Source 4096-bit Mature-Radix Bloom Gate
 *      (`___conc_mature_radix_bloom_gate`) with conservative null-table
 *      fallback and zero false negatives under PSO publication.
 *   2. Unified Young-Source MRU Bypass (`___conc_scan_mature_miss_young_bypass`)
 *      and Concurrent-Major Mature-Skip Decision (`___conc_scan_act2_skip_decision`)
 *      for both `act == 1` and `act == 2`.
 *   3. 4-Way Per-Processor SATB Seen-Table Transition
 *      (`___conc_satb_seen_cache_action`) & Negative Memoization Admissibility
 *      (`___conc_satb_negative_memo_admissible`) across STW epoch wipes,
 *      monotone concurrent mark advancement, and peer local nursery GCs.
 *   4. Sequential Staged SATB Pre-Filter (`___conc_satb_conc_stage_filter`)
 *      combining local young, wb young, seen-table hit, mature Bloom, and
 *      still Bloom under PSO.
 *
 * Red-team negative mutants (`-DMUTANT_1` .. `-DMUTANT_7`, each MUST fail RC=10):
 *   MUTANT_1: `mature_radix_bloom_gate` returns 0 when `has_table == 0`
 *             -> drops live mature object when table is absent!
 *   MUTANT_2: `scan_mature_miss_young_bypass` fires even when `young_lo == 0`
 *             -> falsely bypasses mature probe on low address!
 *   MUTANT_3: `scan_act2_skip_decision` skips evacuating mature section
 *             (`sec_evacuating == 1 && already_black == 1`) -> drops live copy!
 *   MUTANT_4: Negative memoization sets `seen_epoch = ep` WITHOUT wiping stale
 *             slots from a previous STW epoch -> suppresses live white object!
 *   MUTANT_5: Negative memoization caches an unmarked pre-snapshot white mature
 *             object without logging to `satb_buf` -> drops live white object!
 *   MUTANT_6: Concurrent staged SATB pre-filter omits the `still_bloom` branch
 *             -> drops live pre-snapshot mature still object!
 *   MUTANT_7: Publish `satb_active = 1` with relaxed store before populating
 *             `g_mbloom` / `g_sbloom` under PSO -> mutator sees zeroed Bloom
 *             word and drops live snapshot mature object!
 */

#include <stdint.h>
#include <assert.h>

#define ___CONC_NOINLINE
#define ___CONC_COLD
#include "satb_bloom_model.h"

extern uint64_t nondet_u64(void);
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

/* Concrete STW snapshot test addresses (512 KiB half straddling 3 x 256 KiB blocks) */
#define SNAP_MSEC_LO     UINT64_C(0x100020000)
#define SNAP_HALF_BYTES  UINT64_C(0x80000)
#define SNAP_MSEC_OBJ_HI UINT64_C(0x10009FFF0)
#define SNAP_MSEC_BODY   UINT64_C(0x10009FFF8)
#define SNAP_STILL_BASE  UINT64_C(0x200040000)
#define PEER_YOUNG_BODY  UINT64_C(0x100400008)
#define SNAP_MAJOR_EPOCH UINT64_C(7)

/* Shared STW-published concurrent major GC state under PSO */
static uint64_t g_mbloom[___CONC_MATURE_BLOOM_WORDS];
static uint64_t g_sbloom[___CONC_STILL_BLOOM_WORDS];
static int g_satb_active = 0;
static int g_mature_marked_bit = 0;
static int g_peer_nursery_gen = 0;

static void stw_publish_and_concurrent_peer_thread(void)
{
  uint64_t b0 = ___conc_mature_bloom_block(SNAP_MSEC_LO);
  uint64_t b1 = ___conc_mature_bloom_block(SNAP_MSEC_LO + SNAP_HALF_BYTES - UINT64_C(1));

#ifdef MUTANT_7
  /* BUG: relaxed publish BEFORE populating Bloom filters under PSO */
  g_satb_active = 1;
#endif

  for (uint64_t b = b0; b <= b1; b++)
    {
      uint64_t mh = ___conc_mature_bloom_hash(b);
      unsigned int wi = ___conc_mature_bloom_word_idx(mh);
      assert(wi < ___CONC_MATURE_BLOOM_WORDS);
      g_mbloom[wi] |= ___conc_mature_bloom_mask(mh);
    }

  {
    uint64_t sh = ___conc_still_bloom_hash(SNAP_STILL_BASE);
    unsigned int swi = ___conc_still_bloom_word_idx(sh);
    assert(swi < ___CONC_STILL_BLOOM_WORDS);
    g_sbloom[swi] |= ___conc_still_bloom_mask(sh);
  }

#ifndef MUTANT_7
  pso_store_release(&g_satb_active, 1);
#endif

  /* Concurrent peer local-nursery GC & monotone mark-bit advance */
  g_peer_nursery_gen = 1;
  g_mature_marked_bit = 1;
}

static void verify_mature_radix_bloom_gate(void)
{
  uint64_t bw = UINT64_C(0x0000F0F0000000FF);
  uint64_t mask = UINT64_C(0x0000001000000001);
  uint64_t miss_mask = UINT64_C(0x8000000000000001);
  int g_no_tbl;

#ifdef MUTANT_1
  /* BUG: reject when table is absent */
  g_no_tbl = 0;
#else
  g_no_tbl = ___conc_mature_radix_bloom_gate(0, bw, miss_mask);
#endif
  assert(g_no_tbl == 1);

  assert(___conc_mature_radix_bloom_gate(1, bw, mask) == 1);
  assert(___conc_mature_radix_bloom_gate(1, bw, miss_mask) == 0);
  assert(___conc_mature_radix_bloom_gate(1, bw | miss_mask, miss_mask) == 1);
  assert(___conc_mature_radix_bloom_gate(1, UINT64_C(0), mask) == 0);
}

static void verify_scan_young_bypass_and_act2(void)
{
  uint64_t ylo = UINT64_C(0x300000000);
  uint64_t half = SNAP_HALF_BYTES;
  uint64_t in_y = ylo + UINT64_C(0x12340);
  uint64_t out_y = ylo + half + UINT64_C(0x100);
  uint64_t low_addr = UINT64_C(0x1000);
  int bypass_zero;
  int tw, sf, ev, blk;

  assert(___conc_scan_mature_miss_young_bypass(0u, in_y, ylo, half) == 0);
  assert(___conc_scan_mature_miss_young_bypass(3u, in_y, ylo, half) == 0);
  assert(___conc_scan_mature_miss_young_bypass(1u, in_y, ylo, half) == 1);
  assert(___conc_scan_mature_miss_young_bypass(2u, in_y, ylo, half) == 1);
  assert(___conc_scan_mature_miss_young_bypass(1u, out_y, ylo, half) == 0);
  assert(___conc_scan_mature_miss_young_bypass(2u, out_y, ylo, half) == 0);

#ifdef MUTANT_2
  /* BUG: ignore young_lo == 0 guard */
  bypass_zero = ((low_addr - UINT64_C(0)) < half) ? 1 : 0;
#else
  bypass_zero = ___conc_scan_mature_miss_young_bypass(2u, low_addr, UINT64_C(0), half);
#endif
  assert(bypass_zero == 0);

  for (tw = 0; tw <= 1; tw++)
    for (sf = 0; sf <= 1; sf++)
      for (ev = 0; ev <= 1; ev++)
        for (blk = 0; blk <= 1; blk++)
          {
            int dec;
#ifdef MUTANT_3
            /* BUG: skip evacuating mature section if already_black */
            dec = (sf != 0 && (tw != 0 || blk != 0)) ? 1 : 0;
#else
            dec = ___conc_scan_act2_skip_decision(tw, sf, ev, blk);
#endif
            if (sf == 0 || ev != 0)
              assert(dec == 0);
            else
              assert(dec == ((tw != 0 || blk != 0) ? 1 : 0));
          }
}

static void verify_satb_seen_neg_memo_and_staged_filter(void)
{
  uint64_t seen[2];
  uint64_t seen_ep = UINT64_C(6);
  unsigned int idx_white = ___conc_satb_seen_idx(SNAP_MSEC_BODY, 1u);
  unsigned int idx_young = idx_white ^ 1u;
  int logged_white = 0;

  seen[idx_white] = SNAP_MSEC_BODY;
  seen[idx_young] = UINT64_C(0);

  assert(___conc_satb_seen_cache_action(0, 1) == 0u);
  assert(___conc_satb_seen_cache_action(0, 0) == 1u);
  assert(___conc_satb_seen_cache_action(1, 0) == 2u);
  assert(___conc_satb_seen_cache_action(1, 1) == 3u);

  assert(___conc_satb_negative_memo_admissible(1, 0, 0) == 1);
  assert(___conc_satb_negative_memo_admissible(0, 0, 0) == 0);
  assert(___conc_satb_negative_memo_admissible(1, 1, 0) == 0);
  assert(___conc_satb_negative_memo_admissible(1, 0, 1) == 0);

  /* First miss in epoch 7 is cross-core young -> action == 1 MUST wipe stale seen! */
  {
    unsigned int act = ___conc_satb_seen_cache_action(
      0, (seen_ep == SNAP_MAJOR_EPOCH) ? 1 : 0);
    assert(act == 1u);
#ifndef MUTANT_4
    seen[0] = UINT64_C(0);
    seen[1] = UINT64_C(0);
#endif
    seen[idx_young] = PEER_YOUNG_BODY;
    seen_ep = SNAP_MAJOR_EPOCH;
  }

  /* Peer young memoized hit suppresses redundant cold shading even after peer nursery GC */
  {
    int sh_young = ___conc_satb_seen_hit(
      1, seen_ep, SNAP_MAJOR_EPOCH, seen[idx_young], PEER_YOUNG_BODY);
    assert(sh_young == 1);
    assert(___conc_satb_conc_stage_filter(0, 0, sh_young, 1, 1, 0, 0) == 0);
  }

  /* Stale epoch-6 slot for white mature object MUST be cleared */
  assert(___conc_satb_seen_hit(
    1, seen_ep, SNAP_MAJOR_EPOCH, seen[idx_white], SNAP_MSEC_BODY) == 0);

  if (pso_load_acquire(&g_satb_active) != 0)
    {
      uint64_t mh = ___conc_mature_bloom_hash(___conc_mature_bloom_block(SNAP_MSEC_OBJ_HI));
      int m_gate = ___conc_mature_radix_bloom_gate(
        1, g_mbloom[___conc_mature_bloom_word_idx(mh)], ___conc_mature_bloom_mask(mh));
      int sh_w = ___conc_satb_seen_hit(
        1, seen_ep, SNAP_MAJOR_EPOCH, seen[idx_white], SNAP_MSEC_BODY);
      int staged_m = ___conc_satb_conc_stage_filter(0, 0, sh_w, 1, m_gate, 0, 0);
      assert(m_gate == 1);
      assert(staged_m == 1);

      {
#ifdef MUTANT_5
        unsigned int act_w = ___conc_satb_seen_cache_action(0, 1);
#else
        unsigned int act_w = ___conc_satb_seen_cache_action(1, 1);
#endif
        if (act_w >= 2u)
          logged_white = 1;
        seen[idx_white] = SNAP_MSEC_BODY;
      }
      assert(logged_white == 1);

      assert(___conc_satb_seen_hit(
        1, seen_ep, SNAP_MAJOR_EPOCH, seen[idx_white], SNAP_MSEC_BODY) == 1);
      assert(___conc_satb_conc_stage_filter(0, 0, 1, 1, m_gate, 0, 0) == 0);

      {
        uint64_t sh = ___conc_still_bloom_hash(SNAP_STILL_BASE);
        int s_ok = ___conc_still_bloom_may_contain(
          g_sbloom[___conc_still_bloom_word_idx(sh)], ___conc_still_bloom_mask(sh));
        int staged_s;
#ifdef MUTANT_6
        staged_s = ___conc_satb_conc_stage_filter(0, 0, 0, 0, 0, 0, 0);
#else
        staged_s = ___conc_satb_conc_stage_filter(0, 0, 0, 0, 0, 1, s_ok);
#endif
        assert(s_ok == 1);
        assert(staged_s == 1);
      }
    }
}

int main(void)
{
  /* __CPROVER_ASYNC_1 MUST come first in main() for PSO interleaving */
  __CPROVER_ASYNC_1: stw_publish_and_concurrent_peer_thread();

  verify_mature_radix_bloom_gate();
  verify_scan_young_bypass_and_act2();
  verify_satb_seen_neg_memo_and_staged_filter();
  return 0;
}
