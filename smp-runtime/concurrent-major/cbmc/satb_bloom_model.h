/*
 * Standalone pure-C inline model of the address-only Dual-Bloom SATB filters,
 * per-processor SATB seen-table deduplication, young-source MRU short-circuit,
 * and monotonic card-start update helpers verified under CBMC --mm pso.
 */
#ifndef GAMBIT_FORMAL_SATB_BLOOM_MODEL_H
#define GAMBIT_FORMAL_SATB_BLOOM_MODEL_H

#include <stdint.h>

#ifndef ___CONC_ALWAYS_INLINE
#define ___CONC_ALWAYS_INLINE static inline
#endif

#define ___CONC_STILL_BLOOM_WORDS 64u
#define ___CONC_MATURE_BLOOM_WORDS 64u
#define ___CONC_MATURE_BLOOM_SHIFT 18u

___CONC_ALWAYS_INLINE unsigned int ___conc_gc_card_min_start(
    unsigned int cur_start,
    unsigned int in_card)
{
  return (in_card < cur_start) ? in_card : cur_start;
}

___CONC_ALWAYS_INLINE uint64_t ___conc_still_bloom_hash(uint64_t addr)
{
  return (addr >> 3) * UINT64_C(0x9E3779B97F4A7C15);
}

___CONC_ALWAYS_INLINE unsigned int ___conc_still_bloom_word_idx(uint64_t h)
{
  return (unsigned int)((h >> 58) & UINT64_C(63));
}

___CONC_ALWAYS_INLINE uint64_t ___conc_still_bloom_mask(uint64_t h)
{
  unsigned int b1 = (unsigned int)((h >> 52) & UINT64_C(63));
  unsigned int b2 = (unsigned int)((h >> 46) & UINT64_C(63));
  return (UINT64_C(1) << b1) | (UINT64_C(1) << b2);
}

___CONC_ALWAYS_INLINE int ___conc_still_bloom_may_contain(
    uint64_t bloom_word,
    uint64_t mask)
{
  return ((bloom_word & mask) == mask) ? 1 : 0;
}

___CONC_ALWAYS_INLINE uint64_t ___conc_mature_bloom_block(uint64_t addr)
{
  return addr >> ___CONC_MATURE_BLOOM_SHIFT;
}

___CONC_ALWAYS_INLINE uint64_t ___conc_mature_bloom_hash(uint64_t block)
{
  return block * UINT64_C(0x9E3779B97F4A7C15);
}

___CONC_ALWAYS_INLINE unsigned int ___conc_mature_bloom_word_idx(uint64_t h)
{
  return (unsigned int)((h >> 58) & UINT64_C(63));
}

___CONC_ALWAYS_INLINE uint64_t ___conc_mature_bloom_mask(uint64_t h)
{
  unsigned int b1 = (unsigned int)((h >> 52) & UINT64_C(63));
  unsigned int b2 = (unsigned int)((h >> 46) & UINT64_C(63));
  return (UINT64_C(1) << b1) | (UINT64_C(1) << b2);
}

___CONC_ALWAYS_INLINE int ___conc_mature_bloom_may_contain(
    uint64_t bloom_word,
    uint64_t mask)
{
  return ((bloom_word & mask) == mask) ? 1 : 0;
}

___CONC_ALWAYS_INLINE unsigned int ___conc_satb_seen_idx(
    uint64_t body_a,
    unsigned int seen_cap_mask)
{
  return (unsigned int)(((body_a >> 4) ^ (body_a >> 13)) & (uint64_t)seen_cap_mask);
}

___CONC_ALWAYS_INLINE int ___conc_satb_seen_hit(
    int has_buf,
    uint64_t seen_ep,
    uint64_t major_ep,
    uint64_t seen_val,
    uint64_t obj_val)
{
  return (has_buf != 0 && seen_ep == major_ep && seen_val == obj_val) ? 1 : 0;
}

___CONC_ALWAYS_INLINE int ___conc_satb_dual_bloom_needed(
    int mature_in_box,
    int mature_bloom_hit,
    int still_in_box,
    int still_bloom_hit)
{
  if (mature_in_box != 0 && mature_bloom_hit != 0)
    return 1;
  if (still_in_box != 0 && still_bloom_hit != 0)
    return 1;
  return 0;
}

___CONC_ALWAYS_INLINE unsigned int ___conc_scan_mature_miss_action_with_young(
    int fast_m_active,
    uint64_t hdr_addr,
    uint64_t young_lo,
    uint64_t half_bytes,
    uint64_t fast_m_lo,
    uint64_t fast_m_span,
    int major_marking,
    int major_in_span)
{
  if (fast_m_active != 0)
    {
      if (young_lo != UINT64_C(0) && (hdr_addr - young_lo) < half_bytes)
        return 0u;
      return ((hdr_addr - fast_m_lo) < fast_m_span) ? 1u : 0u;
    }
  return (major_marking != 0 && major_in_span != 0) ? 2u : 0u;
}

___CONC_ALWAYS_INLINE int ___conc_remset_young_skip_radix(
    uint64_t hdr_addr,
    uint64_t young_lo,
    uint64_t half_bytes)
{
  return (young_lo != UINT64_C(0) && (hdr_addr - young_lo) < half_bytes) ? 1 : 0;
}

___CONC_ALWAYS_INLINE int ___conc_mark_cells_mature_check_needed(
    int is_tail_step,
    int fast_m_active)
{
  return (is_tail_step != 0 && fast_m_active != 0) ? 1 : 0;
}

___CONC_ALWAYS_INLINE unsigned int ___conc_gc_card_in_card_off(
    uint64_t coff,
    uint64_t card_words_mask)
{
  return (unsigned int)(coff & card_words_mask);
}

___CONC_ALWAYS_INLINE int ___conc_mature_radix_bloom_gate(
    int has_table,
    uint64_t bloom_word,
    uint64_t mask)
{
  if (has_table == 0)
    return 1;
  return ___conc_mature_bloom_may_contain(bloom_word, mask);
}

___CONC_ALWAYS_INLINE int ___conc_scan_mature_miss_young_bypass(
    unsigned int act,
    uint64_t hdr_addr,
    uint64_t young_lo,
    uint64_t half_bytes)
{
  if ((act != 1u && act != 2u) || young_lo == UINT64_C(0))
    return 0;
  return ((hdr_addr - young_lo) < half_bytes) ? 1 : 0;
}

___CONC_ALWAYS_INLINE int ___conc_scan_act2_skip_decision(
    int traverse_weak,
    int sec_found,
    int sec_evacuating,
    int already_black)
{
  if (sec_found == 0 || sec_evacuating != 0)
    return 0;
  return (traverse_weak != 0 || already_black != 0) ? 1 : 0;
}

___CONC_ALWAYS_INLINE unsigned int ___conc_satb_seen_cache_action(
    int needs_log,
    int epoch_match)
{
  if (needs_log == 0)
    return (epoch_match != 0) ? 0u : 1u;
  return (epoch_match != 0) ? 3u : 2u;
}

___CONC_ALWAYS_INLINE int ___conc_satb_negative_memo_admissible(
    int stw_epoch_match,
    int unmarked_mature_movable,
    int unmarked_mature_still)
{
  return (stw_epoch_match != 0 &&
          unmarked_mature_movable == 0 &&
          unmarked_mature_still == 0) ? 1 : 0;
}

___CONC_ALWAYS_INLINE int ___conc_satb_conc_stage_filter(
    int local_young,
    int wb_young,
    int seen_hit,
    int mature_box,
    int mature_bloom_ok,
    int still_box,
    int still_bloom_ok)
{
  if (local_young != 0 || wb_young != 0 || seen_hit != 0)
    return 0;
  return ___conc_satb_dual_bloom_needed(
      mature_box, mature_bloom_ok, still_box, still_bloom_ok);
}

#endif /* GAMBIT_FORMAL_SATB_BLOOM_MODEL_H */
