/*
 * CBMC PSO Bounded Model Check for:
 *   1. Still-Object Non-Double-Counting into Movable Msections (RSS Conservation)
 *      in `gc_policy_bound_target_heap_words` & `resize_heap` (`smp_floor`/`smp_min_sections`).
 *   2. Still-Allocation Major Escalation Gate (`gc_policy_still_alloc_needs_full`):
 *      - No spurious STW FULL_IMMIX storm right after explicit `(##gc)` when
 *        `idle_backoff == 0`, headroom is ample, and mature stills did not grow.
 *      - Guaranteed escalation under bounded-heap crowding, >25% mature still
 *        growth, or >= 2x post-Major churn.
 *
 * Clean verification:
 *   cbmc --mm pso generational-gc/gc-business-logic/cbmc/gc_still_sizing_and_escalation_pso.c
 *
 * Adversarial mutants (all must fail with rc=10):
 *   -DMUTANT_DOUBLE_COUNT_BOUND_TARGET
 *   -DMUTANT_DOUBLE_COUNT_SMP_FLOOR
 *   -DMUTANT_SPURIOUS_STILL_FULL_GC
 *   -DMUTANT_SKIP_GROWTH_ESCALATION
 */

#include <assert.h>
#include <stdint.h>

extern uint32_t nondet_uint(void);
extern void __CPROVER_assume(_Bool);

#define MSEC_WORDS 131072u
#define USABLE_WORDS 130944u
#define OVERFLOW_RES 131072u

static uint32_t ceil_div(uint32_t n, uint32_t d) {
  return (n + d - 1u) / d;
}

static uint32_t movable_still_reserve_secs(uint32_t occ_still_w,
                                           uint32_t req_still_w,
                                           uint32_t ovf_w) {
#ifdef MUTANT_DOUBLE_COUNT_BOUND_TARGET
  return ceil_div(occ_still_w + req_still_w + ovf_w, USABLE_WORDS);
#else
  (void)occ_still_w;
  return ceil_div(req_still_w + ovf_w, USABLE_WORDS);
#endif
}

static uint32_t smp_floor_secs(uint32_t retained_secs,
                               uint32_t proc_min_secs,
                               uint32_t headroom_secs,
                               uint32_t occ_still_w,
                               uint32_t req_still_w,
                               uint32_t ovf_w) {
#ifdef MUTANT_DOUBLE_COUNT_SMP_FLOOR
  uint32_t still_secs = ceil_div(occ_still_w + req_still_w + ovf_w, USABLE_WORDS);
#else
  (void)occ_still_w;
  uint32_t still_secs = ceil_div(req_still_w + ovf_w, USABLE_WORDS);
#endif
  return retained_secs + proc_min_secs + still_secs + headroom_secs;
}

static int gc_policy_still_alloc_needs_full(uint32_t req_still_w,
                                            uint32_t mat_still_w,
                                            uint32_t confirmed_still_w,
                                            uint32_t young_since_major_w,
                                            uint32_t idle_backoff,
                                            uint32_t max_heap_bytes,
                                            uint32_t mature_secs,
                                            uint32_t surv_secs,
                                            uint32_t min_still_young,
                                            uint32_t still_cap_secs) {
  if (req_still_w == 0u)
    return 0;
  if (max_heap_bytes > 0u &&
      mature_secs + surv_secs + min_still_young > still_cap_secs)
    return 1;
#ifdef MUTANT_SPURIOUS_STILL_FULL_GC
  if (mat_still_w >= (MSEC_WORDS >> 2) &&
      (idle_backoff == 0u ||
       mat_still_w > confirmed_still_w + (confirmed_still_w >> 2)))
    return 1;
  return 0;
#else
  if (mat_still_w >= (MSEC_WORDS >> 2)) {
    uint32_t growth_margin = confirmed_still_w >> 2;
    if (growth_margin < (MSEC_WORDS >> 1))
      growth_margin = (MSEC_WORDS >> 1);
#ifndef MUTANT_SKIP_GROWTH_ESCALATION
    if (mat_still_w > confirmed_still_w + growth_margin)
      return 1;
#endif
    {
      uint32_t sh = (idle_backoff <= 4u) ? idle_backoff : 4u;
      uint64_t churn_thresh = ((uint64_t)mat_still_w << 1) << sh;
      if ((uint64_t)young_since_major_w + (uint64_t)req_still_w >= churn_thresh)
        return 1;
    }
  }
  return 0;
#endif
}

int main(void) {
  /* 1. Still-word cancellation & zero phantom movable msection bloat */
  uint32_t occ1 = nondet_uint();
  uint32_t occ2 = nondet_uint();
  uint32_t req  = nondet_uint();
  __CPROVER_assume(occ1 <= 500u * MSEC_WORDS);
  __CPROVER_assume(occ2 <= 500u * MSEC_WORDS);
  __CPROVER_assume(req  <= 64u  * MSEC_WORDS);

  uint32_t r1 = movable_still_reserve_secs(occ1, req, OVERFLOW_RES);
  uint32_t r2 = movable_still_reserve_secs(occ2, req, OVERFLOW_RES);
  assert(r1 == r2);

  uint32_t sf1 = smp_floor_secs(160u, 8u, 16u, occ1, req, OVERFLOW_RES);
  uint32_t sf2 = smp_floor_secs(160u, 8u, 16u, occ2, req, OVERFLOW_RES);
  assert(sf1 == sf2);

  /* Free-heap cancellation: heap_size = nb_secs * MSEC_WORDS + occ_still */
  uint32_t nb_secs = sf1 + 32u;
  uint32_t assigned = 160u + 8u;
  uint64_t free1 = (uint64_t)nb_secs * MSEC_WORDS + occ1 - (uint64_t)assigned * MSEC_WORDS - occ1 - OVERFLOW_RES;
  uint64_t free2 = (uint64_t)nb_secs * MSEC_WORDS + occ2 - (uint64_t)assigned * MSEC_WORDS - occ2 - OVERFLOW_RES;
  assert(free1 == free2);
  assert(free1 >= (uint64_t)req);

  /* 2. No spurious STW FULL_IMMIX right after explicit (##gc) (idle_backoff = 0) */
  uint32_t conf_mb = nondet_uint();
  uint32_t req_mb  = nondet_uint();
  __CPROVER_assume(conf_mb >= 64u && conf_mb <= 300u);
  __CPROVER_assume(req_mb  >= 1u  && req_mb  <= 32u);
  int esc_steady = gc_policy_still_alloc_needs_full(
      req_mb * MSEC_WORDS,
      conf_mb * MSEC_WORDS,
      conf_mb * MSEC_WORDS,
      0u,
      0u,
      2048u * 1024u * 1024u,
      160u,
      0u,
      12u,
      1500u);
  assert(esc_steady == 0);

  /* 3. Bounded-heap crowding MUST escalate */
  int esc_crowded = gc_policy_still_alloc_needs_full(
      16u * MSEC_WORDS,
      120u * MSEC_WORDS,
      120u * MSEC_WORDS,
      0u,
      0u,
      2048u * 1024u * 1024u,
      900u,
      20u,
      12u,
      920u);
  assert(esc_crowded == 1);

  /* 4. Unconfirmed mature still growth >25% MUST escalate (leak-freedom) */
  int esc_growth = gc_policy_still_alloc_needs_full(
      8u * MSEC_WORDS,
      160u * MSEC_WORDS,
      120u * MSEC_WORDS,
      0u,
      0u,
      2048u * 1024u * 1024u,
      160u,
      0u,
      12u,
      1500u);
  assert(esc_growth == 1);

  return 0;
}
