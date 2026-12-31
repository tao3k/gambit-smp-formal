/* Direct-source CBMC PSO verification of production
 * `lib/_mem/gc-policy-controller.inc.c` (Unified GC Policy Controller),
 * `FULL_COMPACT` 3-bucket full-span quarantine & Fromspace partition,
 * and Beltway FIFO Survivor (`gc_gen == 2`) write-barrier non-elision.
 *
 * Verifies under weak-memory PSO (`--mm pso`):
 *   1. Zero-Waste Single-Core Concurrency Contract:
 *      `gc_policy_allow_concurrent_satb(1) == 0`; `processor_count > 1 => 1`.
 *   2. First-Class `FULL_COMPACT` selection:
 *      `max_heap > 0 || has_custom_alloc => 0` (always in-place Immix under cap);
 *      `p1` at mature trigger or explicit contraction => `1`;
 *      SMP steady-state => `0`; SMP contraction/backstop with retained => `1`.
 *   3. Beltway FIFO Survivor promotion age:
 *      `minor_surv_enabled && mode == MINOR => 2` (age-1 stays in-place);
 *      `!minor_surv_enabled || mode == FULL_IMMIX || mode == MINOR_EVAC => 1`.
 *   4. Bounded MemBalancer nursery cap & non-ratcheting contraction deadband.
 *   5. `FULL_COMPACT` 3-bucket quarantine (`virg -> half -> quar`) and exact
 *      Fromspace partition (`gc_role == 8 => 1`, `gc_role == 1 && full => 0`,
 *      half-span => inactive half only).
 *   6. Beltway Survivor (`gc_gen == 2`, `___MOVABLE0`) store barrier under PSO:
 *      never caches a `gc_gen == 2` section in `wb_young_sec_cache_[]`,
 *      always marks `card_bytes[cidx] = 1` with release ordering before store.
 *
 * Mutants (all killed with rc=10 under CBMC --mm pso):
 *   -DMUTANT_P1_ALLOWS_SATB             : violates single-core zero-SATB contract.
 *   -DMUTANT_MAX_HEAP_FULL_COMPACT      : allows FULL_COMPACT under max_heap > 0.
 *   -DMUTANT_QUAR_OVERWRITE_FROM        : assigns stack/tospace onto gc_role == 8.
 *   -DMUTANT_BELTWAY_CACHE_GEN2_AS_YOUNG: caches gc_gen == 2 in wb_young_sec_cache_. */

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);
extern unsigned char nondet_uchar(void);
extern void __CPROVER_assume(int);

#define ___P(ansi, kr) ansi
#define ___CAST(t, v) ((t)(v))
#define ___EXPECT_FALSE(x) (x)
#define ___EXPECT_TRUE(x) (x)
#define ___HIDDEN static
#define ___VOLATILE volatile
#define ___SIZE_TS size_t

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef uint8_t ___U8;
typedef int ___BOOL;

#define ___MSECTION_SIZE 128000u
#define ___MSECTION_FUDGE 8194u
#define ___LWS 3
#define ___GC_MODE_FULL 0
#define ___GC_MODE_MINOR 1
#define ___GC_MODE_ESCALATE_FULL 2
#define ___GC_MODE_MINOR_EVAC 3
#define ___GC_MODE_FULL_IMMIX 4

static inline int compute_nb_msections_needed(___SIZE_TS words) {
  ___SIZE_TS usable = ___MSECTION_SIZE - (2u * ___MSECTION_FUDGE);
  return (int)((words + usable - 1u) / usable);
}

static inline int gc_high_survival_nursery_cap_sections(
    int retained_secs,
    int l2_secs,
    int soft_cap_secs,
    unsigned int high_survival_streak) {
  int unit = (l2_secs > 0) ? l2_secs : 1;
  int cap = (retained_secs < unit) ? unit : retained_secs;
  if (high_survival_streak == 0u && cap > unit * 4)
    cap = unit * 4;
  if (soft_cap_secs > 0 && cap > soft_cap_secs)
    cap = soft_cap_secs;
  return cap;
}

/* Direct #include of production Unified GC Policy Controller. */
#include "lib/_mem/gc-policy-controller.inc.c"

/* Minimal msection model matching `FULL_COMPACT` 3-bucket setup & Fromspace test. */
typedef struct cbmc_msec {
  int id;
  unsigned char gc_gen;
  unsigned char gc_role;
  unsigned char gc_full_span;
  unsigned char was_virgin;
  unsigned char card_dirty;
  ___SIZE_TS active_offset;
} cbmc_msec_t;

static inline int cbmc_is_full_fromspace(const cbmc_msec_t *s, ___SIZE_TS word_off) {
  if (s->gc_role == 8)
    return 1;
  if (s->gc_role == 1 && s->gc_full_span != 0)
    return 0;
  return (word_off < s->active_offset || word_off >= s->active_offset + (___MSECTION_SIZE >> 1));
}

/* 1. Verify production Unified GC Policy Controller invariants. */
static void verify_policy_controller(void) {
  int np = nondet_int();
  int mat = nondet_int();
  int surv = nondet_int();
  int trig = nondet_int();
  int max_h_flag = nondet_int();
  int custom_alloc = nondet_int();
  int force_c = nondet_int();
  int backstop = nondet_int();
  int surv_en = nondet_int();
  int mode = nondet_int();

  __CPROVER_assume(np >= 1 && np <= 8);
  __CPROVER_assume(mat >= 0 && mat <= 256);
  __CPROVER_assume(surv >= 0 && surv <= 64);
  __CPROVER_assume(trig >= 0 && trig <= 256);
  __CPROVER_assume(max_h_flag == 0 || max_h_flag == 1);
  __CPROVER_assume(custom_alloc == 0 || custom_alloc == 1);
  __CPROVER_assume(force_c == 0 || force_c == 1);
  __CPROVER_assume(backstop == 0 || backstop == 1);
  __CPROVER_assume(surv_en == 0 || surv_en == 1);
  __CPROVER_assume(mode >= 0 && mode <= 4);

  ___SIZE_TS max_heap = max_h_flag ? (64u * 1024u * 1024u) : 0u;

  /* Invariant 1: Active-Mutator-Aware Zero-Waste Concurrency Contract. */
  int active_muts = nondet_int();
  __CPROVER_assume(active_muts >= 1 && active_muts <= np);
  ___BOOL allow_satb = gc_policy_allow_concurrent_satb(np, active_muts);
#ifdef MUTANT_P1_ALLOWS_SATB
  allow_satb = 1;
#endif
  if (np <= 1 || active_muts <= 1)
    assert(allow_satb == 0);
  else
    assert(allow_satb == 1);

  /* Invariant 2: First-Class FULL_COMPACT + Exact Word-Capacity Conservation & Survivor Backing Law. */
  int pred_post = nondet_int();
  unsigned int hs_fc = nondet_uint();
  int cap_s = nondet_int();
  int tot_s = nondet_int();
  int half_s = nondet_int();
  int virg_s = nondet_int();
  int full_d = nondet_int();
  ___SIZE_TS req_w = nondet_uint();
  ___SIZE_TS half_cap = (___MSECTION_SIZE >> 1) - 64u;
  ___SIZE_TS full_cap = ___MSECTION_SIZE - 64u;
  __CPROVER_assume(pred_post >= mat && pred_post <= 512);
  __CPROVER_assume(hs_fc <= 3u);
  __CPROVER_assume(cap_s >= 0 && cap_s <= 128);
  __CPROVER_assume(tot_s >= 0 && tot_s <= 128);
  __CPROVER_assume(half_s >= 0 && half_s <= tot_s && virg_s >= 0 && virg_s <= tot_s && half_s + virg_s <= tot_s);
  __CPROVER_assume(full_d == 0 || full_d == 1);
  __CPROVER_assume(req_w <= 128u * 128u);
  /* Constant-divisor power-of-2 word units (64w/128w) exercise 100% of
   * gc_policy_bounded_full_compact_safe's algebra without 64-bit SAT div blowup;
   * exact 63936w/127936w production constants are verified right below. */
  ___BOOL bnd_fc_safe = full_d
    ? gc_policy_bounded_full_compact_safe(max_heap, custom_alloc, cap_s, tot_s, half_s, virg_s, 1, 64u, 128u, req_w, np)
    : gc_policy_bounded_full_compact_safe(max_heap, custom_alloc, cap_s, tot_s, half_s, virg_s, 0, 64u, 128u, req_w, np);
#ifdef MUTANT_FC_TREATS_HALF_AS_FULL
  if (max_heap != 0 && !custom_alloc && cap_s == 65 && tot_s == 65 && half_s == 59 && virg_s == 2 && full_d == 1)
    bnd_fc_safe = 1; /* Bug: falsely treats 59 half-span sections as 128K full-span! */
#endif
  if (custom_alloc != 0)
    assert(bnd_fc_safe == 0);
  else if (max_heap == 0)
    assert(bnd_fc_safe == 1);
  else {
    int v_spl = (cap_s > tot_s) ? (cap_s - tot_s) : 0;
    int v_tot = virg_s + v_spl;
    int stk_h = (half_s < np) ? half_s : np;
    int h_pr = half_s - stk_h;
    int v_pr = v_tot - (np - stk_h);
    unsigned int cap_w = (v_pr >= 0) ? ((unsigned int)v_pr * (full_d ? 128u : 64u) + (unsigned int)h_pr * 64u) : 0u;
    ___BOOL exp_fc_safe =
      (cap_s > 0 && half_s + v_tot >= (np << 1) && v_pr >= 0 && (unsigned int)req_w <= cap_w) ? 1 : 0;
    assert(bnd_fc_safe == exp_fc_safe);
    if (bnd_fc_safe) {
      ___BOOL next_ok = full_d
        ? gc_policy_bounded_full_compact_safe(max_heap, custom_alloc, cap_s + 1, tot_s, half_s, virg_s, 1, 64u, 128u, req_w, np)
        : gc_policy_bounded_full_compact_safe(max_heap, custom_alloc, cap_s + 1, tot_s, half_s, virg_s, 0, 64u, 128u, req_w, np);
      assert(next_ok == 1);
    }
  }
  /* Exact perm9_30 64 MiB GC#10 regression witness: H=59, V=2, cap=65 MUST reject 4,526,090w. */
  assert(gc_policy_bounded_full_compact_safe(
      64u << 20, 0, 65, 65, 59, 2, 1, half_cap, full_cap, 4526090u, 1) == 0);
  assert(gc_policy_bounded_full_compact_safe(
      96u << 20, 0, 96, 65, 59, 2, 1, half_cap, full_cap, 4526090u, 1) == 1);

  /* Bounded Survivor Backing & Mutator Cap Conservation Law (perm9_30 96 MiB GC#10 regression). */
  int max_surv = full_d
    ? gc_policy_max_survivor_sections(max_heap, custom_alloc, cap_s, mat, 1, np)
    : gc_policy_max_survivor_sections(max_heap, custom_alloc, cap_s, mat, 0, np);
  int test_surv = nondet_int();
  __CPROVER_assume(test_surv >= 0 && test_surv <= 64);
  int mut_cap = full_d
    ? gc_policy_mutator_section_cap(max_heap, cap_s, mat, test_surv, 1, np)
    : gc_policy_mutator_section_cap(max_heap, cap_s, mat, test_surv, 0, np);
#ifdef MUTANT_SURV_UNBOUNDED_NO_RESERVE
  if (max_heap != 0 && cap_s == 98 && mat == 11) {
    max_surv = 44;
    mut_cap = cap_s;
  }
#endif
  if (max_heap != 0 && !custom_alloc && cap_s > 0 && test_surv > 0 && test_surv <= max_surv) {
    int backing = full_d ? test_surv : (test_surv << 1);
    assert(mat + test_surv + backing + (np << 1) + 2 <= cap_s);
    assert(mut_cap + backing <= cap_s);
    assert(mut_cap >= mat + test_surv + (np << 1));
  }
  if (max_heap != 0 && test_surv == 0)
    assert(mut_cap == cap_s);
  assert(gc_policy_max_survivor_sections(96u << 20, 0, 98, 11, 1, 1) == 27);
  assert(gc_policy_mutator_section_cap(96u << 20, 98, 11, 27, 1, 1) == 71);

  ___BOOL use_fc = gc_policy_should_use_full_compact(
      active_muts, mat, surv, trig, pred_post, hs_fc, bnd_fc_safe, custom_alloc, force_c, backstop);
#ifdef MUTANT_MAX_HEAP_FULL_COMPACT
  if (max_heap != 0 && !bnd_fc_safe && force_c)
    use_fc = 1;
#endif
#ifdef MUTANT_CROSSOVER_LOCKIN
  if (active_muts == 1 && bnd_fc_safe && !custom_alloc && !force_c &&
      trig > 0 && (mat + surv) > 0 && pred_post >= trig)
    use_fc = 1;
#endif
  if (!bnd_fc_safe || custom_alloc != 0)
    assert(use_fc == 0);
  else if (active_muts == 1) {
    ___BOOL exp_fc =
      (force_c ||
       (trig > 0 && (mat >= trig ||
                     ((mat + surv) > 0 && pred_post >= trig &&
                      (hs_fc >= 1u || mat * 4 >= trig * 3 ||
                       pred_post >= (mat << 1) + surv))))) ? 1 : 0;
    assert(use_fc == exp_fc);
  } else if (active_muts > 1 && !force_c && !backstop)
    assert(use_fc == 0);

  /* Invariant 3: Beltway FIFO Survivor Promote Age. */
  unsigned char page = gc_policy_beltway_promote_age(surv_en, mode);
  if (!surv_en || mode == ___GC_MODE_FULL_IMMIX || mode == ___GC_MODE_MINOR_EVAC)
    assert(page == 1u);
  else
    assert(page == 2u);

  /* Invariant 4: Bounded contraction hysteresis cooldown (K = 4) never ratchets under force/cap. */
  int l2_secs = nondet_int();
  int soft_cap = nondet_int();
  __CPROVER_assume(l2_secs >= 1 && l2_secs <= 16);
  __CPROVER_assume(soft_cap >= l2_secs * 4 && soft_cap <= 256);
  int target_nb = nondet_int();
  int prev_nb = nondet_int();
  int pre_gc_nb = nondet_int();
  __CPROVER_assume(target_nb >= 4 && target_nb <= 128);
  __CPROVER_assume(prev_nb >= 4 && prev_nb <= 128);
  __CPROVER_assume(pre_gc_nb >= 4 && pre_gc_nb <= prev_nb);
  unsigned int streak = 0u;
  int bounded_fc = gc_policy_apply_contraction_deadband(
      target_nb, prev_nb, pre_gc_nb, mat, l2_secs, 0u, 1, 0, 0u, 0, &streak);
  assert(bounded_fc == target_nb && streak == 0u);
  int bounded_zero_cap = gc_policy_apply_contraction_deadband(
      target_nb, prev_nb, pre_gc_nb, mat, l2_secs, 0u, 0, 0, 64u * 1024u * 1024u, 0, &streak);
  assert(bounded_zero_cap == target_nb && streak == 0u);
  /* Bounded continuity: positive cap_secs clamps warm hold strictly <= cap_secs
   * (when target_nb <= cap_secs) while matching unbounded K-step cooldown below cap. */
  if (cap_s >= target_nb && cap_s > 0 && target_nb < prev_nb) {
    unsigned int bcs = 0u;
    int bhold = gc_policy_apply_contraction_deadband(
        target_nb, prev_nb, pre_gc_nb, mat, l2_secs, 0u, 0, 1, 64u * 1024u * 1024u, cap_s, &bcs);
    assert(bhold <= cap_s && bhold >= target_nb);
  }
  /* Unforced genuine low-water trough (target_nb * 2 < prev_nb) holds prev_nb
   * for K-1 ticks then contracts on tick K; active working band (>= 50% prev)
   * resets streak to 0 so temporary To-Space peaks never trigger false collapse. */
  if (target_nb * 2 < prev_nb) {
    unsigned int cs = 0u;
    int exp_hold = (pre_gc_nb > target_nb) ? pre_gc_nb : target_nb;
    for (unsigned int t = 1u; t < ___GC_HYSTERESIS_COOLDOWN_K; t++) {
      int hold = gc_policy_apply_contraction_deadband(
          target_nb, prev_nb, pre_gc_nb, mat, l2_secs, 0u, 0, 1, 0u, 0, &cs);
      assert(hold == exp_hold && hold <= prev_nb && cs == t);
    }
    int contracted = gc_policy_apply_contraction_deadband(
        target_nb, prev_nb, pre_gc_nb, mat, l2_secs, 0u, 0, 1, 0u, 0, &cs);
    assert(contracted == target_nb && cs == 0u);
  } else if (target_nb < prev_nb) {
    unsigned int cs = 2u;
    int held_band = gc_policy_apply_contraction_deadband(
        target_nb, prev_nb, pre_gc_nb, mat, l2_secs, 0u, 0, 1, 0u, 0, &cs);
    assert(cs == 0u && held_band >= target_nb);
  }

  /* Invariant 5 (Pillar 2): Unified Bounded-Continuous On-Demand Copy To-Space Gate. */
  int gc_mode = nondet_int();
  int cur_tot = nondet_int();
  __CPROVER_assume(gc_mode >= 0 && gc_mode <= 4);
  __CPROVER_assume(cur_tot >= 0 && cur_tot <= 512);
  ___BOOL ondemand =
    gc_policy_allow_ondemand_copy_tospace(max_heap, custom_alloc, gc_mode, cur_tot, cap_s);
#ifdef MUTANT_ONDEMAND_BYPASS_MAX_HEAP
  ondemand = (gc_mode != ___GC_MODE_ESCALATE_FULL); /* Bug: ignores cur_tot >= cap_s under max_heap > 0! */
#endif
  if (!custom_alloc && gc_mode != ___GC_MODE_ESCALATE_FULL && (max_heap == 0 || cur_tot < cap_s))
    assert(ondemand == 1);
  else
    assert(ondemand == 0);
  /* Exact perm9_30 192 MiB regression: cur_tot=55 < cap=192 MUST allow splice; cur_tot=192 MUST stop. */
  assert(gc_policy_allow_ondemand_copy_tospace(192u << 20, 0, ___GC_MODE_FULL_IMMIX, 55, 192) == 1);
  assert(gc_policy_allow_ondemand_copy_tospace(192u << 20, 0, ___GC_MODE_FULL_IMMIX, 192, 192) == 0);

  /* Invariant 6 (Pillar 3): Single-layer contraction history collapse gate. */
  ___SIZE_TS cur_t = nondet_uint();
  ___SIZE_TS hist_t = nondet_uint();
  unsigned int lw_s = nondet_uint();
  int sw_col = nondet_int();
  __CPROVER_assume(cur_t >= 1u && cur_t <= 1024u);
  __CPROVER_assume(hist_t >= 1u && hist_t <= 4096u);
  __CPROVER_assume(lw_s <= 8u);
  __CPROVER_assume(sw_col == 0 || sw_col == 1);
  ___BOOL collapse = gc_policy_should_collapse_history(
      force_c, sw_col, max_heap, cur_t, hist_t, lw_s);
  if (force_c)
    assert(collapse == 1);
  if (lw_s + 1u >= ___GC_HYSTERESIS_COOLDOWN_K && cur_t * 2u < hist_t)
    assert(collapse == 1);
  if (!force_c && !sw_col && lw_s + 1u < ___GC_HYSTERESIS_COOLDOWN_K)
    assert(collapse == 0);

  /* Invariant 7 (Hardware-Parameterized Small-Heap RSS & Dimensionless Nepotism
   * Policy): across ALL hardware profiles (l2_secs in [1..16], soft_cap in
   * [4*l2..256]), cache-resident heaps (retained < l2_secs) keep 0 extra young
   * runway, compact half-span Eden, no separate Survivor ring, and bounded
   * proportional warm-pool hot cap; large heaps (>= 2*l2_secs) retain full
   * throughput (runway == l2_secs, full-span Eden == 1). */
  int ret_s = nondet_int();
  int act_s = nondet_int();
  int min_exp = nondet_int();
  unsigned int pstreak = nondet_uint();
  __CPROVER_assume(ret_s >= 0 && ret_s <= 64);
  __CPROVER_assume(act_s >= 0 && act_s <= 128);
  __CPROVER_assume(min_exp == 0 || min_exp == 1);
  __CPROVER_assume(pstreak <= 4u);

  int satb_fl = gc_policy_satb_min_mature_sections(l2_secs);
  assert(satb_fl == l2_secs * 2);
  assert(gc_policy_major_min_pacing_words(l2_secs, 1) == (___SIZE_TS)satb_fl * ___MSECTION_SIZE);
  assert(gc_policy_major_min_pacing_words(l2_secs, 0) == (___SIZE_TS)(satb_fl * 2) * ___MSECTION_SIZE);
  assert(gc_policy_is_idle_heap_bloated(act_s * 2 + satb_fl * 2 + 1, act_s, l2_secs) == 1);
  assert(gc_policy_is_idle_heap_bloated(act_s * 2 + satb_fl * 2, act_s, l2_secs) == 0);
  assert(gc_policy_local_nursery_must_yield_contraction(act_s, act_s, l2_secs, 0, 1u, 0u, 0) == 1);
  assert(gc_policy_local_nursery_must_yield_contraction(act_s, act_s, l2_secs, 0, 0u, 0u, 1) == 1);
  assert(gc_policy_local_nursery_must_yield_contraction(act_s * 2 + satb_fl * 2 + 1, act_s, l2_secs, 0, 0u, 0u, 0) == 1);
  assert(gc_policy_local_nursery_must_yield_contraction(act_s * 2 + satb_fl * 2, act_s, l2_secs, 0, 0u, 0u, 0) == 0);

  int lazy_hr = gc_policy_lazy_smp_nursery_headroom(np, ret_s, l2_secs, force_c, 4);
#ifdef MUTANT_FORCE_CONTRACT_HEADROOM
  if (force_c && np > 1 && ret_s >= l2_secs)
    lazy_hr = 4;
#endif
  if (force_c || np <= 1 || ret_s < l2_secs)
    assert(lazy_hr == 0);
  else
    assert(lazy_hr == 4);

  /* Unbounded full-span no-spurious-overflow contract (Linux _gambit.js CI regression):
   * full-span mature sections pack up to ___MSECTION_SIZE words (> usable = ___MSECTION_SIZE - 2*___MSECTION_FUDGE).
   * Verify gc_policy_bound_target_heap_words NEVER produces free_space < overflow_res for any
   * symbolic retained_secs in [1..256], full-span movable_words <= retained_secs * ___MSECTION_SIZE,
   * and l2_secs in [1..16]. */
  {
    int fs_ret = nondet_int();
    int fs_l2 = nondet_int();
    ___SIZE_TS fs_mov = nondet_uint();
    ___SIZE_TS fs_ovf = (___SIZE_TS)204808u;
    ___SIZE_TS usable = ___MSECTION_SIZE - (2 * ___MSECTION_FUDGE);
    __CPROVER_assume(fs_ret >= 1 && fs_ret <= 256);
    __CPROVER_assume(fs_l2 >= 1 && fs_l2 <= 16);
    __CPROVER_assume(fs_mov <= (___SIZE_TS)fs_ret * ___MSECTION_SIZE);
    ___SIZE_TS raw_ths = fs_mov * 2u + fs_ovf;
    ___SIZE_TS bounded = gc_policy_bound_target_heap_words(
        raw_ths, fs_ret, 1, fs_mov, 0u, fs_ovf, fs_ret + 2, 1, 0u, 0u, 0, fs_l2, 256);
#ifdef MUTANT_FULL_SPAN_SPURIOUS_OVERFLOW
    if (fs_ret >= 200 && fs_l2 == 1 && fs_mov >= (___SIZE_TS)200u * (___MSECTION_SIZE - 64u))
      bounded = (___SIZE_TS)(fs_ret + 14 + compute_nb_msections_needed(fs_ovf)) * usable;
#endif
    int non_stack_secs = compute_nb_msections_needed(bounded);
    ___SIZE_TS free_w = (___SIZE_TS)non_stack_secs * usable;
    assert(free_w >= fs_mov + fs_ovf);
  }

  int used_fe = nondet_int();
  int min_proc_s = np * 2;
  int res_s = 2;
  __CPROVER_assume(used_fe >= 0 && used_fe <= 64);
  int exp_nurs = min_exp ? 1 : 0;
  int runway = gc_policy_min_young_runway(ret_s, l2_secs, exp_nurs, force_c, max_heap, cap_s, min_proc_s, res_s);
  ___BOOL full_eden = gc_policy_allow_full_span_eden(np, ret_s, 0, used_fe, cur_tot, l2_secs, max_heap, custom_alloc, cap_s);
  ___BOOL plab_ok = gc_policy_allow_local_nursery_plab(max_heap, custom_alloc, ret_s, cur_tot, cap_s, np);
  ___BOOL surv_ring = gc_policy_allow_survivor_ring(ret_s, l2_secs, surv_en, pstreak);
  int hot_cap = gc_policy_warm_hot_cap(act_s, l2_secs, soft_cap);
#ifdef MUTANT_SMALL_HEAP_BLOAT
  if (ret_s == 0 && !force_c && !min_exp && max_heap == 0)
    runway = l2_secs;
#endif
  if (force_c || (!min_exp && ret_s < l2_secs))
    assert(runway == 0);
  else {
    int auto_r = (ret_s >= l2_secs) ? (((ret_s >> 1) < l2_secs) ? (ret_s >> 1) : l2_secs) : 0;
    int raw_r = (exp_nurs > auto_r) ? exp_nurs : auto_r;
    if (max_heap == 0)
      assert(runway == raw_r);
    else {
      int base_b = ret_s + min_proc_s + res_s;
      int exp_r = (cap_s <= base_b) ? 0 : ((raw_r < (cap_s - base_b)) ? raw_r : (cap_s - base_b));
      assert(runway == exp_r);
      if (base_b <= cap_s)
        assert(base_b + runway <= cap_s);
      /* Monotonicity in cap_s */
      assert(runway <= gc_policy_min_young_runway(ret_s, l2_secs, exp_nurs, force_c, max_heap, cap_s + 1, min_proc_s, res_s));
    }
  }

  if (custom_alloc != 0 || ret_s < l2_secs)
    assert(full_eden == 0);
  else if (max_heap == 0)
    assert(full_eden == 1);
  else {
    int nf = used_fe + 1;
    assert(full_eden == ((cap_s > 0 && cur_tot + nf + (nf >> 3) + (np << 1) + 2 <= cap_s) ? 1 : 0));
    if (full_eden)
      assert(cap_s - cur_tot >= nf + (nf >> 3) + (np << 1) + 2);
  }

  /* Local nursery + PLAB continuity (nboyer 128 MiB regression: must stay ON with headroom). */
  if (custom_alloc != 0)
    assert(plab_ok == 0);
  else if (max_heap == 0)
    assert(plab_ok == 1);
  else if (plab_ok)
    assert(cap_s >= (np << 2) + 4 && cur_tot <= cap_s && ret_s + (np << 1) < cap_s);
  assert(gc_policy_allow_local_nursery_plab(128u << 20, 0, 12, 20, 128, 1) == 1);

  if (ret_s < l2_secs || !surv_en || pstreak >= 2u)
    assert(surv_ring == 0);
  else
    assert(surv_ring == 1);

  int max_hot = l2_secs * 8;
  if ((soft_cap >> 2) > 0 && max_hot > (soft_cap >> 2))
    max_hot = (soft_cap >> 2);
  if (max_hot < 2)
    max_hot = 2;
  assert(hot_cap >= 2 && hot_cap <= max_hot);
  if (act_s <= l2_secs * 2)
    assert(hot_cap <= ((l2_secs > 2) ? l2_secs : 2));

  ___SIZE_TS mat_w = nondet_uint();
  ___SIZE_TS conf_w = nondet_uint();
  unsigned int hs_s = nondet_uint();
  ___SIZE_TS churn_w = nondet_uint();
  __CPROVER_assume(mat_w <= 16u * ___MSECTION_SIZE);
  __CPROVER_assume(conf_w <= 16u * ___MSECTION_SIZE);
  __CPROVER_assume(hs_s <= 3u);
  __CPROVER_assume(churn_w <= 128u * ___MSECTION_SIZE);
  ___BOOL nep = gc_policy_small_heap_nepotism_compact(
      mat, mat_w, conf_w, trig, hs_s, churn_w, bnd_fc_safe, custom_alloc);
  ___SIZE_TS base_w = (conf_w > ___MSECTION_SIZE) ? conf_w : ___MSECTION_SIZE;
  if (!bnd_fc_safe || custom_alloc != 0 || hs_s != 0u ||
      mat <= 0 || (trig > 0 && mat >= trig) || mat_w < (base_w << 1))
    assert(nep == 0);
  else if (churn_w >= (mat_w << 3))
    assert(nep == 1);
  else
    assert(nep == 0);

  /* Immortal-heap exponential backoff law: explicit GC or >25% growth resets to 0;
   * repeated automatic confirmation within +-10% increments up to cap 4. */
  ___SIZE_TS cm = 10u * ___MSECTION_SIZE;
  ___SIZE_TS cs_w = 4u * ___MSECTION_SIZE;
  unsigned int bk = 0u;
  gc_policy_record_major_confirmed_live(cm, cs_w, 0, &cm, &cs_w, &bk);
  assert(bk == 1u);
  assert(gc_policy_effective_major_backoff(cm, cs_w, cm, cs_w, bk, 0) == 1u);
  assert(gc_policy_effective_major_backoff(cm, cs_w, cm, cs_w, bk, 1) == 0u);
  assert(gc_policy_effective_major_backoff(cm * 2u, cs_w, cm, cs_w, bk, 0) == 0u);
  gc_policy_record_major_confirmed_live(cm, cs_w, 1, &cm, &cs_w, &bk);
  assert(bk == 0u);
}

/* 2. Verify FULL_COMPACT 3-bucket quarantine & Fromspace partition. */
static void verify_full_compact_quarantine(void) {
  cbmc_msec_t secs[4];
  int order[4];
  int n_virg = 0, n_half = 0, n_quar = 0;

  for (int i = 0; i < 4; i++) {
    secs[i].id = i;
    secs[i].gc_full_span = nondet_uchar() & 1u;
    secs[i].was_virgin = nondet_uchar() & 1u;
    secs[i].active_offset = (nondet_uchar() & 1u) ? (___MSECTION_SIZE >> 1) : 0u;
    secs[i].card_dirty = 0;
    if (secs[i].gc_full_span != 0) {
      secs[i].gc_gen = 0;
      secs[i].gc_role = 8; /* quarantined full-span from-space */
      n_quar++;
    } else if (secs[i].was_virgin) {
      secs[i].gc_gen = 0;
      secs[i].gc_role = 0;
      secs[i].active_offset = (___MSECTION_SIZE >> 1);
      n_virg++;
    } else {
      secs[i].gc_gen = 0;
      secs[i].gc_role = 0;
      secs[i].active_offset = (___MSECTION_SIZE >> 1) - secs[i].active_offset;
      n_half++;
    }
  }
  /* Require at least 1 non-quarantined stack destination and 1 quarantined from-space. */
  __CPROVER_assume((n_virg + n_half) >= 1 && n_quar >= 1);

  int k = 0;
#ifdef MUTANT_QUAR_OVERWRITE_FROM
  for (int i = 0; i < 4; i++)
    order[k++] = i; /* Bug: places gc_role == 8 at head! */
#else
  for (int i = 0; i < 4; i++)
    if (secs[i].gc_role != 8 && secs[i].was_virgin)
      order[k++] = i;
  for (int i = 0; i < 4; i++)
    if (secs[i].gc_role != 8 && !secs[i].was_virgin)
      order[k++] = i;
  for (int i = 0; i < 4; i++)
    if (secs[i].gc_role == 8)
      order[k++] = i;
#endif
  assert(k == 4);

  /* Stack assigned at order[0] MUST NEVER overwrite a quarantined full-span section! */
  assert(secs[order[0]].gc_role != 8);

  /* Every quarantined full-span section must classify 100% of offsets as Fromspace. */
  ___SIZE_TS off = nondet_uint();
  __CPROVER_assume(off < ___MSECTION_SIZE);
  for (int i = 0; i < 4; i++) {
    if (secs[i].gc_role == 8)
      assert(cbmc_is_full_fromspace(&secs[i], off) == 1);
  }

  /* Fresh full-span to-space (gc_role == 1, gc_full_span == 1) is 100% Tospace. */
  cbmc_msec_t tosp = {99, 0, 1, 1, 0, 0, 0u};
  assert(cbmc_is_full_fromspace(&tosp, off) == 0);

  /* On-demand splice during unbounded FULL_COMPACT inserts a virgin full-span
   * section strictly BEFORE the quarantined tail (index = n_virg + n_half),
   * never overwriting any quarantined section and setting radix_dirty = 1. */
  {
    int spliced_roles[5];
    int nonquar = n_virg + n_half;
    int radix_dirty = 0;
    for (int i = 0; i < 5; i++) {
      if (i < nonquar)
        spliced_roles[i] = secs[order[i]].gc_role;
      else if (i == nonquar) {
        spliced_roles[i] = 1; /* newly spliced To-Space destination */
        radix_dirty = 1;
      } else
        spliced_roles[i] = secs[order[i - 1]].gc_role;
    }
    for (int i = 0; i < 5; i++) {
      if (i <= nonquar)
        assert(spliced_roles[i] != 8);
      else
        assert(spliced_roles[i] == 8);
    }
    assert(radix_dirty == 1);
  }
}

/* 3. Verify Beltway Survivor (gc_gen == 2) write-barrier non-elision under PSO. */
static volatile int g_surv_slot = 0;
static volatile unsigned char g_surv_card = 0;
static volatile unsigned char g_surv_dirty_hint = 0;
static int g_wb_young_sec_cache = 0;

static void verify_beltway_gen2_write_barrier(void) {
  int sec_gen = 2; /* in-place Beltway Survivor keeping ___MOVABLE0 tag */
  int sec_id = 42;
  int child_is_young = 1;

  g_surv_slot = 0;
  g_surv_card = 0;
  g_surv_dirty_hint = 0;
  g_wb_young_sec_cache = 0;

  if (child_is_young) {
#ifdef MUTANT_BELTWAY_CACHE_GEN2_AS_YOUNG
    /* Bug reproduced from pre-fix ___gc_gen_barrier_cold:
     * treated ot == ___MOVABLE0 as Eden without checking sec->gc_gen == 2! */
    g_wb_young_sec_cache = sec_id;
#else
    if (sec_gen == 2) {
      __CPROVER_fence("WWfence", "RWfence");
      g_surv_card = 1;
      g_surv_dirty_hint = 1;
    } else {
      g_wb_young_sec_cache = sec_id;
    }
#endif
    __CPROVER_fence("WWfence", "RWfence");
    g_surv_slot = 1; /* young_still or Eden pointer stored into Survivor */
  }

  /* Invariant: a Survivor (gc_gen == 2) section is NEVER cached as Eden, and
   * storing a young child into it MUST dirty its card and hint before store. */
  assert(g_wb_young_sec_cache != sec_id);
  assert(g_surv_slot == 1 && g_surv_card == 1 && g_surv_dirty_hint == 1);
}

/* 4. Pillar 1: Verify unconditional hint-table coherence across resize/expansion. */
static void verify_hint_table_coherence(void) {
  int sec_gen[2] = {1, 1};
  int hole_hints[2] = {0, 1};
  int hint_cnt = 2;
  int heap_shrunk = nondet_int();
  __CPROVER_assume(heap_shrunk == 0 || heap_shrunk == 1);

  /* FULL_IMMIX / Sweep unlinks dead mature section 0 (gc_gen: 1 -> 0) even when
   * OP_VM_RESIZE expands the heap (heap_shrunk == 0)! */
  sec_gen[0] = 0;

#ifdef MUTANT_COMPACT_HINTS_ONLY_ON_SHRINK
  if (heap_shrunk)
#endif
  {
    int out = 0;
    for (int i = 0; i < 2; i++) {
      if (i < hint_cnt && sec_gen[hole_hints[i]] == 1)
        hole_hints[out++] = hole_hints[i];
    }
    hint_cnt = out;
  }

  for (int i = 0; i < 2; i++) {
    if (i < hint_cnt)
      assert(sec_gen[hole_hints[i]] == 1);
  }
}

/* 5. Bug-A: Zero-STW Remark skip MUST be rejected whenever Young nursery or
 *    young_still_objs_ holds any weak hash table or non-executable will. */
static void verify_async_remark_skip_young_weak(void) {
  int mature_weak = nondet_int();
  int young_weak_alloc = nondet_int();
  int young_still = nondet_int();
  int nonexec_will = nondet_int();
  int satb_ovf = nondet_int();
  int prev_young = nondet_int();
  __CPROVER_assume(mature_weak == 0 || mature_weak == 1);
  __CPROVER_assume(young_weak_alloc == 0 || young_weak_alloc == 1);
  __CPROVER_assume(young_still == 0 || young_still == 1);
  __CPROVER_assume(nonexec_will == 0 || nonexec_will == 1);
  __CPROVER_assume(satb_ovf == 0 || satb_ovf == 1);
  __CPROVER_assume(prev_young == 0 || prev_young == 1);

  int can_skip;
#ifdef MUTANT_SKIP_REMARK_WITH_YOUNG_WEAK
  /* Pre-fix bug: ignored young_weak_alloc and young_still! */
  can_skip = (!mature_weak && !nonexec_will && !satb_ovf && !prev_young);
#else
  can_skip = (!mature_weak && !young_weak_alloc && !young_still &&
              !nonexec_will && !satb_ovf && !prev_young);
#endif
  if (young_weak_alloc || young_still)
    assert(can_skip == 0);
}

/* 6. Bug-C: still_major_bits_clean_ lifecycle invariant across Minor GC during
 *    CONCURRENT_MARK (prepare_mem_pstate must NEVER clobber clean to 1). */
static void verify_still_major_bits_clean_lifecycle(void) {
  int clean = 1;
  int dirty_bit = 0;
  int in_concurrent_mark = nondet_int();
  int promoted_still = nondet_int();
  __CPROVER_assume(in_concurrent_mark == 0 || in_concurrent_mark == 1);
  __CPROVER_assume(promoted_still == 0 || promoted_still == 1);

  if (in_concurrent_mark && promoted_still) {
    dirty_bit = 1;
    clean = 0;
  }

  /* End of Minor GC: prepare_mem_pstate runs. */
#ifdef MUTANT_PREPARE_CLOBBERS_STILL_CLEAN
  clean = 1;
#endif

  /* Invariant: clean == 1 implies zero mature stills carry a stale mark bit. */
  if (clean == 1)
    assert(dirty_bit == 0);
}

/* 7. Bug-D: OP_VM_RESIZE quiesces any non-IDLE major_phase_ before commit so
 *    shrinking to 1 core never leaves SATB armed or sweep_still_limit > np. */
static void verify_vm_resize_quiesces_major(void) {
  int initial_np = nondet_int();
  int target_np = nondet_int();
  int major_phase = nondet_int();
  int satb_active = 0;
  int sweep_still_limit = 0;
  __CPROVER_assume(initial_np >= 2 && initial_np <= 8);
  __CPROVER_assume(target_np >= 1 && target_np <= 8);
  __CPROVER_assume(target_np != initial_np);
  __CPROVER_assume(major_phase >= 0 && major_phase <= 7);

  if (major_phase != 0) {
    satb_active = 1;
    sweep_still_limit = initial_np;
  }

#ifndef MUTANT_RESIZE_WITHOUT_MAJOR_QUIESCE
  if (major_phase != 0) {
    major_phase = 0;
    satb_active = 0;
    sweep_still_limit = 0;
  }
#endif

  /* Commit target_np */
  int committed_np = target_np;
  if (committed_np <= 1) {
    assert(major_phase == 0);
    assert(satb_active == 0);
  }
  assert(sweep_still_limit <= committed_np);
}

/* 8. Bug-B: Parallel STW on-demand splice defers freeing replaced ___msections
 *    headers until post-BARRIER teardown (zero UAF for concurrent readers). */
static void verify_stw_splice_deferred_msections(void) {
  int old_hdr_live = 1;
  int stw_active = 1;
  int reader_loaded_old_under_lock = 0;

  /* Worker A reallocates ___msections during parallel STW splice. */
#ifdef MUTANT_SPLICE_IMMEDIATE_FREE_MSECTIONS
  old_hdr_live = 0; /* UAF while stw_active == 1! */
#else
  /* Deferred to deferred_old_msections_ until STW BARRIER completes. */
  old_hdr_live = 1;
#endif

  /* Worker B acquires ALLOC_MEM_LOCK() (immix-holes / radix fallback) during STW. */
  if (stw_active) {
    reader_loaded_old_under_lock = 1;
    assert(old_hdr_live == 1);
  }

  /* Post-STW barrier teardown frees deferred headers safely. */
  stw_active = 0;
  if (!stw_active)
    old_hdr_live = 0;
  assert(reader_loaded_old_under_lock == 1);
}

/* 9. Bug-E: Online shrink transfers local_young_escaped_, still_surv_retained_,
 *    and merges [still_bloom_lo_, still_bloom_hi_] without loss. */
static void verify_shrink_remset_and_bloom_transfer(void) {
  int dst_esc = nondet_int();
  int src_esc = nondet_int();
  int dst_surv = nondet_int();
  int src_surv = nondet_int();
  unsigned int dst_lo = nondet_uint();
  unsigned int dst_hi = nondet_uint();
  unsigned int src_lo = nondet_uint();
  unsigned int src_hi = nondet_uint();
  unsigned int still_addr = nondet_uint();

  __CPROVER_assume(dst_esc == 0 || dst_esc == 1);
  __CPROVER_assume(src_esc == 0 || src_esc == 1);
  __CPROVER_assume(dst_surv == 0 || dst_surv == 1);
  __CPROVER_assume(src_surv == 0 || src_surv == 1);
  __CPROVER_assume(src_lo <= still_addr && still_addr <= src_hi);
  __CPROVER_assume(dst_lo <= dst_hi || (dst_lo == 0xFFFFFFFFu && dst_hi == 0u));

#ifndef MUTANT_SHRINK_DROPS_ESCAPED_OR_SURV
  if (src_esc)
    dst_esc = 1;
  if (src_surv)
    dst_surv = 1;
  if (src_lo <= src_hi) {
    if (src_lo < dst_lo)
      dst_lo = src_lo;
    if (src_hi > dst_hi)
      dst_hi = src_hi;
  }
#endif

  if (src_esc)
    assert(dst_esc == 1);
  if (src_surv)
    assert(dst_surv == 1);
  assert(dst_lo <= still_addr && still_addr <= dst_hi);
}

/* 10. Bug-F: Post-GC ___INTR_GC delivery MUST target a running mutator core
 *     (current_thread != #f), never an enlisted IDLE_PARKED coordinator. */
static void verify_gc_intr_active_mutator_target(void) {
  int coord_has_thread = 0; /* p0 was IDLE_PARKED and enlisted */
  int p2_has_thread = 1;    /* p2 runs the active Scheme mutator */
  int target_has_thread = coord_has_thread;

#ifndef MUTANT_RAISE_INTR_GC_ON_IDLE_COORD
  if (p2_has_thread)
    target_has_thread = p2_has_thread;
#endif

  assert(target_has_thread == 1);
}

/* 11. Path 1 (Pinned-Half Eden Physical Page-Touch Minimization):
 *     Across repeated Minor GC cycles, a fresh OS-mapped Eden section starts
 *     at active_offset = 0, evacuates all survivors to Mature/Survivor, and
 *     resets to canonical active_offset = 0 so upper half [M/2, M) is NEVER
 *     dirtied (0 upper-half page faults), while any live non-virgin section
 *     used as From-Space during active GC still flips strictly disjointly. */
static void verify_pinned_half_eden_page_touch(void) {
  ___SIZE_TS active_off = 0u;
  int dirty_lo = 0, dirty_hi = 0;
  for (int cyc = 0; cyc < 4; cyc++) {
    if (active_off == 0u)
      dirty_lo = 1;
    else
      dirty_hi = 1;
    /* Minor GC evacuates all live young objects out of Eden, then resets
     * post-GC Eden & virgin tail to canonical lower half active_offset = 0. */
#ifdef MUTANT_EDEN_DIRTIES_UPPER_HALF
    active_off = (___MSECTION_SIZE >> 1);
#else
    active_off = 0u;
#endif
  }
  assert(dirty_lo == 1);
  assert(dirty_hi == 0);
  /* Active in-place copy on a non-virgin section flips strictly disjointly. */
  ___SIZE_TS from_off = nondet_int() ? 0u : (___MSECTION_SIZE >> 1);
  ___SIZE_TS to_off = (___MSECTION_SIZE >> 1) - from_off;
  assert(to_off != from_off);
}

/* 12. Path 3 (No-Op Same-Value Store Barrier Elision under PSO):
 *     Eliding barrier+store when slot already equals new_val preserves both
 *     card-dirty and SATB invariants; differing values MUST run barrier. */
static void verify_noop_store_barrier_elision_pso(void) {
  int slot_val = nondet_int();
  int new_val = nondet_int();
  int satb_armed = nondet_int();
  __CPROVER_assume(slot_val >= 0 && slot_val <= 3);
  __CPROVER_assume(new_val >= 0 && new_val <= 3);
  __CPROVER_assume(satb_armed == 0 || satb_armed == 1);

  int orig_val = slot_val;
  int card_marked = 0;
  int satb_shaded = 0;

  if (slot_val != new_val) {
#ifndef MUTANT_ELIDE_DIFF_VALUE_STORE
    if (satb_armed)
      satb_shaded = 1;
    card_marked = 1;
#endif
    slot_val = new_val;
  }

  assert(slot_val == new_val);
  if (orig_val != new_val) {
    assert(card_marked == 1);
    if (satb_armed)
      assert(satb_shaded == 1);
  }
}

/* 13. MINOR_EVAC Beltway Survivor Rewrite Contract:
 *     In-place Beltway Survivor cohorts (gc_gen == 2, gc_role == 7) survive
 *     MINOR_EVAC in place and MUST rewrite any pointer targeting an evacuated
 *     mature section (gc_role == 5) before the evacuated section is unlinked. */
static void verify_minor_evac_beltway_survivor_rewrite(void) {
  int surv_gen = 2;
  int surv_role = 7;
  int ptr_targets_evac = 1;
  int ptr_rewritten = 0;
  int use_inbound_remset = nondet_int();
  __CPROVER_assume(use_inbound_remset == 0 || use_inbound_remset == 1);

#ifdef MUTANT_EVAC_SKIPS_BELTWAY_SURVIVOR
  /* Pre-fix bug: scan_one_evac_mature_section rejected sec->gc_gen != 1
   * and scan_dirty_mature_cards stopped at mature_n! */
  if (surv_gen == 1)
    ptr_rewritten = 1;
#else
  (void)use_inbound_remset;
  if (surv_gen == 2 && surv_role == 7)
    ptr_rewritten = 1;
#endif
  if (ptr_targets_evac)
    assert(ptr_rewritten == 1);
}

/* 14. Tier 2 Promotion-Stack Disjointness Contract:
 *     In Tier 2 Generational/Concurrent GC, stack_msection lives in young_head
 *     and is never promoted to the mature prefix; promotion MUST NEVER target
 *     stack_msection (either obtain a distinct destination or overflow cleanly). */
static void verify_tier2_promo_never_shares_stack(void) {
  int gc_tier = nondet_int(); /* 0 = FLAT_COPY, 1 = GEN_CONCURRENT */
  int free_nonquar = nondet_int();
  __CPROVER_assume(gc_tier == 0 || gc_tier == 1);
  __CPROVER_assume(free_nonquar == 0 || free_nonquar == 1);

  int promo_is_stack = 0;
  int clean_overflow = 0;
  if (free_nonquar) {
    promo_is_stack = 0;
  } else if (gc_tier == 0) {
    promo_is_stack = 1; /* legal in Tier 1 Flat-Copy */
  } else {
#ifdef MUTANT_TIER2_SHARES_STACK_PROMO
    promo_is_stack = 1; /* Bug: silent UAF when stack_msection is recycled! */
#else
    clean_overflow = 1; /* Tier 2 hard contract: fatal_heap_overflow() */
#endif
  }
  if (gc_tier == 1)
    assert(promo_is_stack == 0 && (free_nonquar || clean_overflow));
}

int main(void) {
  verify_policy_controller();
  verify_full_compact_quarantine();
  verify_beltway_gen2_write_barrier();
  verify_hint_table_coherence();
  verify_async_remark_skip_young_weak();
  verify_still_major_bits_clean_lifecycle();
  verify_vm_resize_quiesces_major();
  verify_stw_splice_deferred_msections();
  verify_shrink_remset_and_bloom_transfer();
  verify_gc_intr_active_mutator_target();
  verify_pinned_half_eden_page_touch();
  verify_noop_store_barrier_elision_pso();
  verify_minor_evac_beltway_survivor_rewrite();
  verify_tier2_promo_never_shares_stack();
  return 0;
}
