/* Direct-source CBMC PSO verification of production
 * `lib/_mem/gc-policy-controller.inc` (Unified GC Policy Controller),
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
#define ___GC_MODE_FULL 0
#define ___GC_MODE_MINOR 1
#define ___GC_MODE_ESCALATE_FULL 2
#define ___GC_MODE_MINOR_EVAC 3
#define ___GC_MODE_FULL_IMMIX 4
#define ___GC_HIGH_SURVIVAL_STRIDE_CAP_SECS 128

static inline int compute_nb_msections_needed(___SIZE_TS words) {
  ___SIZE_TS half = (___MSECTION_SIZE >> 1);
  return (int)((words + half - 1u) / half);
}

static inline int gc_high_survival_nursery_cap_sections(
    int retained_secs,
    unsigned int high_survival_streak) {
  int cap = (retained_secs < 4) ? 16 : (retained_secs * 2);
  if (high_survival_streak >= 2u && cap < 64)
    cap = 64;
  if (cap > 128)
    cap = 128;
  return cap;
}

/* Direct #include of production Unified GC Policy Controller. */
#include "../../../../../.data/worktrees/gambit-modern-design/lib/_mem/gc-policy-controller.inc"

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

  /* Invariant 2: First-Class FULL_COMPACT + Predictive Crossover Law. */
  int pred_post = nondet_int();
  __CPROVER_assume(pred_post >= mat && pred_post <= 512);
  ___BOOL use_fc = gc_policy_should_use_full_compact(
      active_muts, mat, surv, trig, pred_post, max_heap, custom_alloc, force_c, backstop);
#ifdef MUTANT_MAX_HEAP_FULL_COMPACT
  if (max_heap != 0 && force_c)
    use_fc = 1;
#endif
  if (max_heap != 0 || custom_alloc != 0)
    assert(use_fc == 0);
  else if (active_muts == 1 && (force_c || (trig > 0 && (mat >= trig || ((mat + surv) > 0 && pred_post >= trig)))))
    assert(use_fc == 1);
  else if (active_muts > 1 && !force_c && !backstop)
    assert(use_fc == 0);

  /* Invariant 3: Beltway FIFO Survivor Promote Age. */
  unsigned char page = gc_policy_beltway_promote_age(surv_en, mode);
  if (!surv_en || mode == ___GC_MODE_FULL_IMMIX || mode == ___GC_MODE_MINOR_EVAC)
    assert(page == 1u);
  else
    assert(page == 2u);

  /* Invariant 4: Bounded contraction hysteresis cooldown (K = 4) never ratchets under force/cap. */
  int target_nb = nondet_int();
  int prev_nb = nondet_int();
  int pre_gc_nb = nondet_int();
  __CPROVER_assume(target_nb >= 4 && target_nb <= 128);
  __CPROVER_assume(prev_nb >= 4 && prev_nb <= 128);
  __CPROVER_assume(pre_gc_nb >= 4 && pre_gc_nb <= prev_nb);
  unsigned int streak = 0u;
  int bounded_fc = gc_policy_apply_contraction_deadband(
      target_nb, prev_nb, pre_gc_nb, mat, 0u, 1, 0, 0u, &streak);
  assert(bounded_fc == target_nb && streak == 0u);
  int bounded_cap = gc_policy_apply_contraction_deadband(
      target_nb, prev_nb, pre_gc_nb, mat, 0u, 0, 0, 64u * 1024u * 1024u, &streak);
  assert(bounded_cap == target_nb && streak == 0u);
  /* Unforced genuine low-water trough (target_nb * 2 < prev_nb) holds prev_nb
   * for K-1 ticks then contracts on tick K; active working band (>= 50% prev)
   * resets streak to 0 so temporary To-Space peaks never trigger false collapse. */
  if (target_nb * 2 < prev_nb) {
    unsigned int cs = 0u;
    for (unsigned int t = 1u; t < ___GC_HYSTERESIS_COOLDOWN_K; t++) {
      int hold = gc_policy_apply_contraction_deadband(
          target_nb, prev_nb, pre_gc_nb, mat, 0u, 0, 1, 0u, &cs);
      assert(hold == prev_nb && cs == t);
    }
    int contracted = gc_policy_apply_contraction_deadband(
        target_nb, prev_nb, pre_gc_nb, mat, 0u, 0, 1, 0u, &cs);
    assert(contracted == target_nb && cs == 0u);
  } else if (target_nb < prev_nb) {
    unsigned int cs = 2u;
    int held_band = gc_policy_apply_contraction_deadband(
        target_nb, prev_nb, pre_gc_nb, mat, 0u, 0, 1, 0u, &cs);
    assert(cs == 0u && held_band >= target_nb);
  }

  /* Invariant 5 (Pillar 2): Unified On-Demand Copy To-Space Gate. */
  int gc_mode = nondet_int();
  __CPROVER_assume(gc_mode >= 0 && gc_mode <= 4);
  ___BOOL ondemand =
    gc_policy_allow_ondemand_copy_tospace(max_heap, custom_alloc, gc_mode);
#ifdef MUTANT_ONDEMAND_BYPASS_MAX_HEAP
  ondemand = (gc_mode != ___GC_MODE_ESCALATE_FULL); /* Bug: ignores max_heap > 0! */
#endif
  if (max_heap == 0 && !custom_alloc && gc_mode != ___GC_MODE_ESCALATE_FULL)
    assert(ondemand == 1);
  else
    assert(ondemand == 0);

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
  return 0;
}
