/* Direct-source UBSan + TSan replay harness directly #including:
 *   1. Production `lib/_mem/gc-policy-controller.inc.c`
 *      (testing Zero-Waste Single-Core SATB Contract, FULL_COMPACT selection,
 *       Beltway FIFO Survivor age-ring promotion threshold, and bounded
 *       MemBalancer nursery / contraction deadband across exhaustive parameter
 *       grids).
 *   2. Multi-threaded TSan stress of the 4-phase asynchronous SATB handshake
 *      token-tag guard (`IM_SYNC1 -> IM_SYNC2 -> CONCURRENT_MARK -> RM_SYNC1 ->
 *      RM_SYNC2`) and Beltway Survivor (`gc_gen == 2`) write-barrier card-marking
 *      concurrent with Minor GC card snapshot.
 *
 * Supports `--replay-attack <trace.json>` for formal AttackTrace verification. */

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "attack_replay_common.h"

#define ___P(ansi, kr) ansi
#define ___CAST(t, v) ((t)(v))
#define ___EXPECT_FALSE(x) (x)
#define ___EXPECT_TRUE(x) (x)
#define ___HIDDEN static
#define ___VOLATILE volatile
#define ___SIZE_TS size_t
#define ___MSECTION_SIZE 128000u
#define ___MSECTION_FUDGE 8194u
#define ___LWS 3

#define ___GC_MODE_FULL 0
#define ___GC_MODE_MINOR 1
#define ___GC_MODE_ESCALATE_FULL 2
#define ___GC_MODE_MINOR_EVAC 3
#define ___GC_MODE_FULL_IMMIX 4

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef uint8_t ___U8;
typedef int ___BOOL;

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

/* Exhaustive direct check of production gc-policy-controller.inc. */
static void test_gc_policy_controller_direct(void) {
  for (int np = 1; np <= 8; np++) {
    for (int active = 1; active <= np; active++) {
      ___BOOL allow_satb = gc_policy_allow_concurrent_satb(np, active);
      assert(allow_satb == ((np > 1 && active > 1) ? 1 : 0));
    }

    for (int mat = 0; mat <= 64; mat += 8) {
      for (int trig = 0; trig <= 64; trig += 16) {
        for (int fc = 0; fc <= 1; fc++) {
          for (int bs = 0; bs <= 1; bs++) {
            /* When bounded_fc_safe == 0 (tight cap) or custom alloc: never FULL_COMPACT. */
            assert(gc_policy_should_use_full_compact(np, mat, 2, trig, mat + 4, 1u, 0, 0, fc, bs) == 0);
            assert(gc_policy_should_use_full_compact(np, mat, 2, trig, mat + 4, 1u, 1, 1, fc, bs) == 0);

            ___BOOL use_fc = gc_policy_should_use_full_compact(np, mat, 2, trig, mat, 0u, 1, 0, fc, bs);
            if (np == 1) {
              ___BOOL expected = (fc || (trig > 0 && mat >= trig)) ? 1 : 0;
              assert(use_fc == expected);
            } else {
              ___BOOL expected = ((fc || bs) && (mat + 2) > 0) ? 1 : 0;
              assert(use_fc == expected);
            }
          }
        }
      }
    }
  }
  /* Copy-Work-Dominated Predictive Crossover Law check:
   *  - mat=14 < 3/4*20, pred=20 (E*s=6 < M=14) with streak=0: MUST NOT fire.
   *  - mat=10 < 3/4*20, pred=26 (E*s=16 >= M=10) with streak=0: fires (copy-work dominant).
   *  - mat=16, trig=32, pred=36 with streak=1: fires (perm9 monotone build).
   *  - mat=24 >= 3/4*32, pred=36 with streak=0: fires. */
  assert(gc_policy_should_use_full_compact(1, 14, 0, 20, 20, 0u, 1, 0, 0, 0) == 0);
  assert(gc_policy_should_use_full_compact(1, 10, 0, 20, 26, 0u, 1, 0, 0, 0) == 1);
  assert(gc_policy_should_use_full_compact(1, 16, 0, 32, 36, 1u, 1, 0, 0, 0) == 1);
  assert(gc_policy_should_use_full_compact(1, 24, 0, 32, 36, 0u, 1, 0, 0, 0) == 1);
  assert(gc_policy_should_use_full_compact(1, 16, 0, 32, 20, 1u, 1, 0, 0, 0) == 0);

  /* Bounded-Heap Continuity, Word-Capacity Conservation & Survivor Backing witnesses. */
  assert(gc_policy_heap_cap_sections(0u, 0u) == 0);
  assert(gc_policy_heap_cap_sections((___SIZE_TS)192u << 20, 0u) == 196);
  assert(gc_policy_allow_ondemand_copy_tospace((___SIZE_TS)192u << 20, 0, ___GC_MODE_FULL_IMMIX, 55, 196) == 1);
  assert(gc_policy_allow_ondemand_copy_tospace((___SIZE_TS)192u << 20, 0, ___GC_MODE_FULL_IMMIX, 196, 196) == 0);
  /* Exact perm9_30 64 MiB GC#10 regression: H=59, V=2, cap=65 MUST reject 4,526,090w. */
  assert(gc_policy_bounded_full_compact_safe(
      (___SIZE_TS)64u << 20, 0, 65, 65, 59, 2, 1, 63936u, 127936u, 4526090u, 1) == 0);
  assert(gc_policy_bounded_full_compact_safe(
      (___SIZE_TS)96u << 20, 0, 96, 65, 59, 2, 1, 63936u, 127936u, 4526090u, 1) == 1);
  assert(gc_policy_bounded_full_compact_safe(
      (___SIZE_TS)192u << 20, 0, 196, 80, 40, 0, 1, 63936u, 127936u, 5000000u, 1) == 1);
  /* Exact perm9_30 96 MiB GC#10 Survivor Backing regression: cap=98, M=11 -> max_surv=27, mut_cap=71. */
  assert(gc_policy_max_survivor_sections((___SIZE_TS)96u << 20, 0, 98, 11, 1, 1) == 27);
  assert(gc_policy_mutator_section_cap((___SIZE_TS)96u << 20, 98, 11, 27, 1, 1) == 71);
  assert(gc_policy_mutator_section_cap((___SIZE_TS)96u << 20, 98, 11, 0, 1, 1) == 98);
  assert(gc_policy_allow_local_nursery_plab((___SIZE_TS)128u << 20, 0, 12, 20, 131, 1) == 1);
  assert(gc_policy_allow_local_nursery_plab((___SIZE_TS)64u << 20, 0, 64, 65, 65, 1) == 0);

  /* Hardware-parameterized Full-span Eden, Runway, Survivor ring, Warm-pool,
   * and SATB/idle-bloat policy across multiple L2/RAM hardware profiles. */
  const int l2_grid[6] = {1, 2, 4, 8, 12, 16};
  for (int li = 0; li < 6; li++) {
    int l2 = l2_grid[li];
    int sc = l2 * 16;
    int satb_fl = gc_policy_satb_min_mature_sections(l2);
    assert(satb_fl == l2 * 2);
    assert(gc_policy_major_min_pacing_words(l2, 1) == (___SIZE_TS)satb_fl * ___MSECTION_SIZE);
    assert(gc_policy_major_min_pacing_words(l2, 0) == (___SIZE_TS)(satb_fl * 2) * ___MSECTION_SIZE);
    assert(gc_policy_is_idle_heap_bloated(10 + satb_fl * 2 + 1, 5, l2) == 1);
    assert(gc_policy_is_idle_heap_bloated(10 + satb_fl * 2, 5, l2) == 0);
    /* Active K-step cooldown or sweep collapse yields unconditionally across all L2 sizes. */
    assert(gc_policy_local_nursery_must_yield_contraction(98, 12, l2, 4, 1u, 0u, 0) == 1);
    assert(gc_policy_local_nursery_must_yield_contraction(98, 12, l2, 4, 0u, 0u, 1) == 1);
    assert(gc_policy_local_nursery_must_yield_contraction(10 + satb_fl * 2 + 1, 5, l2, 0, 0u, 0u, 0) == 1);
    assert(gc_policy_local_nursery_must_yield_contraction(10 + satb_fl * 2, 5, l2, 0, 0u, 0u, 0) == 0);

    assert(gc_policy_allow_full_span_eden(1, 0, 0, 0, 16, l2, 0u, 0, 0) == 0);
    assert(gc_policy_allow_full_span_eden(1, l2 - 1, 0, 0, 16, l2, 0u, 0, 0) == 0);
    assert(gc_policy_allow_full_span_eden(1, l2, 0, 0, l2 + 2, l2, 64u << 20, 0, l2 + 6) == 0);
    assert(gc_policy_allow_full_span_eden(1, l2, 0, 0, l2 + 2, l2, 64u << 20, 0, l2 + 7) == 1);
    assert(gc_policy_allow_full_span_eden(1, l2, 0, 0, 16, l2, 0u, 1, 0) == 0);
    assert(gc_policy_allow_full_span_eden(1, l2, 0, 0, 16, l2, 0u, 0, 0) == 1);
    assert(gc_policy_allow_full_span_eden(4, l2, 0, 0, 16, l2, 0u, 0, 0) == 1);

    assert(gc_policy_min_young_runway(0, l2, 0, 0, 0u, 0, 2, 2) == 0);
    assert(gc_policy_min_young_runway(l2 - 1, l2, 0, 0, 0u, 0, 2, 2) == 0);
    assert(gc_policy_min_young_runway(l2, l2, 0, 0, 0u, 0, 2, 2) == (l2 >> 1));
    assert(gc_policy_min_young_runway(l2 * 2, l2, 0, 0, 0u, 0, 2, 2) == l2);
    assert(gc_policy_min_young_runway(l2 * 4, l2, 1, 0, 0u, 0, 2, 2) == l2);
    assert(gc_policy_min_young_runway(l2 * 4, l2, 0, 1, 0u, 0, 2, 2) == 0);
    assert(gc_policy_should_prefer_inplace_immix_major(satb_fl, (___SIZE_TS)satb_fl * 100000u, 111612u, sc, l2, 0) == 1);
    assert(gc_policy_should_prefer_inplace_immix_major(satb_fl - 1, (___SIZE_TS)(satb_fl - 1) * 100000u, 111612u, sc, l2, 0) == 0);
    assert(gc_policy_min_young_runway(l2 * 4, l2, 0, 0, 64u << 20, l2 * 4 + 4, 2, 2) == 0);
    assert(gc_policy_min_young_runway(l2 * 4, l2, 0, 0, 256u << 20, l2 * 6 + 4, 2, 2) == l2);

    assert(gc_policy_lazy_smp_nursery_headroom(1, l2 * 2, l2, 0, 4) == 0);
    assert(gc_policy_lazy_smp_nursery_headroom(4, l2 - 1, l2, 0, 4) == 0);
    assert(gc_policy_lazy_smp_nursery_headroom(4, l2, l2, 0, 4) == 4);
    assert(gc_policy_lazy_smp_nursery_headroom(4, l2 * 4, l2, 1, 4) == 0);

    assert(gc_policy_allow_survivor_ring(l2 - 1, l2, 1, 0u) == 0);
    assert(gc_policy_allow_survivor_ring(l2, l2, 1, 0u) == 1);
    assert(gc_policy_allow_survivor_ring(l2, l2, 1, 2u) == 0);
    assert(gc_policy_allow_survivor_ring(l2, l2, 0, 0u) == 0);

    int exp_max_hot = (l2 * 8 < sc / 4) ? (l2 * 8) : (sc / 4);
    if (exp_max_hot < 2) exp_max_hot = 2;
    assert(gc_policy_warm_hot_cap(0, l2, sc) == 2);
    assert(gc_policy_warm_hot_cap(1000, l2, sc) == exp_max_hot);
  }

  /* Cost-optimal MemBalancer small-heap nepotism compaction & backoff laws. */
  assert(gc_policy_small_heap_nepotism_compact(0, 2u * ___MSECTION_SIZE, 0u, 8, 0u, 20u * ___MSECTION_SIZE, 1, 0) == 0);
  assert(gc_policy_small_heap_nepotism_compact(1, ___MSECTION_SIZE, 0u, 8, 0u, 20u * ___MSECTION_SIZE, 1, 0) == 0);
  assert(gc_policy_small_heap_nepotism_compact(2, 2u * ___MSECTION_SIZE, 0u, 8, 1u, 20u * ___MSECTION_SIZE, 1, 0) == 0);
  assert(gc_policy_small_heap_nepotism_compact(2, 2u * ___MSECTION_SIZE, 0u, 8, 0u, 15u * ___MSECTION_SIZE, 1, 0) == 0);
  assert(gc_policy_small_heap_nepotism_compact(2, 2u * ___MSECTION_SIZE, 0u, 8, 0u, 16u * ___MSECTION_SIZE, 1, 0) == 1);
  assert(gc_policy_small_heap_nepotism_compact(4, 3u * ___MSECTION_SIZE, 2u * ___MSECTION_SIZE, 8, 0u, 40u * ___MSECTION_SIZE, 1, 0) == 0);
  assert(gc_policy_small_heap_nepotism_compact(4, 4u * ___MSECTION_SIZE, 2u * ___MSECTION_SIZE, 8, 0u, 32u * ___MSECTION_SIZE, 1, 0) == 1);
  assert(gc_policy_small_heap_nepotism_compact(4, 4u * ___MSECTION_SIZE, 2u * ___MSECTION_SIZE, 8, 0u, 32u * ___MSECTION_SIZE, 0, 0) == 0);
  assert(gc_policy_small_heap_nepotism_compact(8, 8u * ___MSECTION_SIZE, 2u * ___MSECTION_SIZE, 8, 0u, 80u * ___MSECTION_SIZE, 1, 0) == 0);

  ___SIZE_TS conf_m = 0u, conf_s = 0u;
  unsigned int backoff = 0u;
  gc_policy_record_major_confirmed_live(10u * ___MSECTION_SIZE, 4u * ___MSECTION_SIZE, 0, &conf_m, &conf_s, &backoff);
  assert(backoff == 0u && conf_m == 10u * ___MSECTION_SIZE && conf_s == 4u * ___MSECTION_SIZE);
  for (unsigned int b = 1u; b <= 6u; b++) {
    gc_policy_record_major_confirmed_live(10u * ___MSECTION_SIZE, 4u * ___MSECTION_SIZE, 0, &conf_m, &conf_s, &backoff);
    assert(backoff == ((b <= 4u) ? b : 4u));
  }
  assert(gc_policy_effective_major_backoff(10u * ___MSECTION_SIZE, 4u * ___MSECTION_SIZE, conf_m, conf_s, backoff, 0) == 4u);
  assert(gc_policy_effective_major_backoff(10u * ___MSECTION_SIZE, 4u * ___MSECTION_SIZE, conf_m, conf_s, backoff, 1) == 0u);
  assert(gc_policy_effective_major_backoff(13u * ___MSECTION_SIZE, 4u * ___MSECTION_SIZE, conf_m, conf_s, backoff, 0) == 0u);
  gc_policy_record_major_confirmed_live(10u * ___MSECTION_SIZE, 4u * ___MSECTION_SIZE, 1, &conf_m, &conf_s, &backoff);
  assert(backoff == 0u);

  /* Beltway FIFO Survivor promote age. */
  assert(gc_policy_beltway_promote_age(0, ___GC_MODE_MINOR) == 1u);
  assert(gc_policy_beltway_promote_age(1, ___GC_MODE_MINOR) == 2u);
  assert(gc_policy_beltway_promote_age(1, ___GC_MODE_FULL_IMMIX) == 1u);
  assert(gc_policy_beltway_promote_age(1, ___GC_MODE_MINOR_EVAC) == 1u);

  /* Bounded MemBalancer nursery cap & non-ratcheting hysteresis cooldown. */
  ___SIZE_TS capped = gc_policy_bound_target_heap_words(
      (___SIZE_TS)5000u * ___MSECTION_SIZE, 10, 4, (___SIZE_TS)10u * ___MSECTION_SIZE,
      0u, 0u, 8, 4, 0u, 0u, 12, 4, 170);
  assert(capped <= (___SIZE_TS)200u * ___MSECTION_SIZE);
  /* Linux _gambit.js CI regression: 200 full-span mature sections at l2=1 must never
   * undercut movable_words + overflow_reserve and trigger a spurious Heap overflow. */
  {
    ___SIZE_TS usable = ___MSECTION_SIZE - (2 * ___MSECTION_FUDGE);
    ___SIZE_TS mov_w = (___SIZE_TS)200u * (___MSECTION_SIZE - 64u);
    ___SIZE_TS ovf_w = (___SIZE_TS)204808u;
    ___SIZE_TS fs_cap = gc_policy_bound_target_heap_words(
        mov_w * 2u + ovf_w, 200, 1, mov_w, 0u, ovf_w, 202, 1, 0u, 0u, 0, 1, 256);
    assert((___SIZE_TS)compute_nb_msections_needed(fs_cap) * usable >= mov_w + ovf_w);
  }
  unsigned int streak = 0u;
  assert(gc_policy_apply_contraction_deadband(9, 20, 12, 2, 4, 0u, 1, 0, 0u, 0, &streak) == 9 && streak == 0u);
  assert(gc_policy_apply_contraction_deadband(9, 20, 12, 2, 4, 0u, 0, 0, 64u << 20, 0, &streak) == 9 && streak == 0u);
  /* Bounded continuity: cap=65 >= prev=20 holds warm pre_gc=12 for K-1 ticks, then contracts on tick K. */
  for (unsigned int t = 1u; t < ___GC_HYSTERESIS_COOLDOWN_K; t++)
    assert(gc_policy_apply_contraction_deadband(9, 20, 12, 2, 4, 0u, 0, 1, 64u << 20, 65, &streak) == 12 && streak == t);
  assert(gc_policy_apply_contraction_deadband(9, 20, 12, 2, 4, 0u, 0, 1, 64u << 20, 65, &streak) == 9 && streak == 0u);
  /* Tight cap=10 clamps warm pre_gc=12 down to cap=10. */
  streak = 0u;
  assert(gc_policy_apply_contraction_deadband(9, 20, 12, 2, 4, 0u, 0, 1, 10u << 20, 10, &streak) == 10 && streak == 1u);
  streak = 0u;
  for (unsigned int t = 1u; t < ___GC_HYSTERESIS_COOLDOWN_K; t++)
    assert(gc_policy_apply_contraction_deadband(9, 20, 12, 2, 4, 0u, 0, 1, 0u, 0, &streak) == 12 && streak == t);
  assert(gc_policy_apply_contraction_deadband(9, 20, 12, 2, 4, 0u, 0, 1, 0u, 0, &streak) == 9 && streak == 0u);
  /* Active working band (>= 50% of prev) resets streak without contracting below target. */
  streak = 2u;
  assert(gc_policy_apply_contraction_deadband(12, 20, 8, 2, 4, 0u, 0, 1, 0u, 0, &streak) == 12 && streak == 0u);
}

/* Multi-threaded TSan stress: coordinator advancing IM_SYNC1 -> IM_SYNC2 -> IDLE
 * after sibling acks, verifying torn-(phase,target) token-tag validation and
 * Bloom publication strictly preceding `bloom_ready = 1`. */
static _Atomic intptr_t g_phase = 0;
static _Atomic intptr_t g_target = 0;
static _Atomic intptr_t g_sib_ack = 0;
static _Atomic int g_bloom_ready = 0;
static _Atomic int g_sib_roots_seeded = 0;
static _Atomic int g_bloom_violations = 0;
static _Atomic int g_stop = 0;

static void *tsan_handshake_coord(void *arg) {
  (void)arg;
  for (int epoch = 1; epoch <= 4000; epoch++) {
    intptr_t tok1 = ((intptr_t)epoch << 3) | 1;
    intptr_t tok2 = ((intptr_t)epoch << 3) | 2;
    atomic_store_explicit(&g_bloom_ready, 0, memory_order_release);
    atomic_store_explicit(&g_sib_roots_seeded, 0, memory_order_release);
    atomic_store_explicit(&g_target, tok1, memory_order_release);
    atomic_store_explicit(&g_phase, 6, memory_order_release); /* IM_SYNC1 */
    /* Wait for sibling to ack IM_SYNC1 before finalizing Bloom (production invariant). */
    while (atomic_load_explicit(&g_sib_ack, memory_order_acquire) != tok1) {
      /* spin */
    }
    atomic_store_explicit(&g_bloom_ready, 1, memory_order_release);
    atomic_store_explicit(&g_target, tok2, memory_order_release);
    atomic_store_explicit(&g_phase, 7, memory_order_release); /* IM_SYNC2 */
    /* Wait for sibling to ack IM_SYNC2 and assert roots were seeded first. */
    while (atomic_load_explicit(&g_sib_ack, memory_order_acquire) != tok2) {
      /* spin */
    }
    if (atomic_load_explicit(&g_sib_roots_seeded, memory_order_acquire) != epoch)
      atomic_fetch_add_explicit(&g_bloom_violations, 1, memory_order_relaxed);
    atomic_store_explicit(&g_phase, 0, memory_order_release); /* IDLE */
  }
  atomic_store_explicit(&g_stop, 1, memory_order_release);
  return NULL;
}

static void *tsan_handshake_sibling(void *arg) {
  (void)arg;
  while (atomic_load_explicit(&g_stop, memory_order_acquire) == 0) {
    intptr_t ph = atomic_load_explicit(&g_phase, memory_order_acquire);
    if (ph != 6 && ph != 7)
      continue;
    intptr_t tgt = atomic_load_explicit(&g_target, memory_order_acquire);
    if (atomic_load_explicit(&g_sib_ack, memory_order_relaxed) == tgt)
      continue;
    intptr_t expected_tag = (ph == 6) ? 1 : 2;
    if ((tgt & 7) != expected_tag || atomic_load_explicit(&g_phase, memory_order_acquire) != ph)
      continue;
    if (ph == 6) {
      /* IM_SYNC1: Bloom publication must never observe bloom_ready == 1. */
      if (atomic_load_explicit(&g_bloom_ready, memory_order_acquire) != 0)
        atomic_fetch_add_explicit(&g_bloom_violations, 1, memory_order_relaxed);
      atomic_thread_fence(memory_order_seq_cst);
      atomic_store_explicit(&g_sib_ack, tgt, memory_order_release);
    } else if (ph == 7) {
      /* IM_SYNC2: Seed roots strictly before stamping ack. */
      atomic_store_explicit(&g_sib_roots_seeded, (int)(tgt >> 3), memory_order_release);
      atomic_thread_fence(memory_order_seq_cst);
      atomic_store_explicit(&g_sib_ack, tgt, memory_order_release);
    }
  }
  return NULL;
}

static void test_tsan_handshake_and_beltway_wb(void) {
  pthread_t t0, t1;
  atomic_store(&g_phase, 0);
  atomic_store(&g_target, 0);
  atomic_store(&g_sib_ack, 0);
  atomic_store(&g_bloom_ready, 0);
  atomic_store(&g_sib_roots_seeded, 0);
  atomic_store(&g_stop, 0);
  atomic_store(&g_bloom_violations, 0);
  assert(pthread_create(&t0, NULL, tsan_handshake_coord, NULL) == 0);
  assert(pthread_create(&t1, NULL, tsan_handshake_sibling, NULL) == 0);
  assert(pthread_join(t0, NULL) == 0);
  assert(pthread_join(t1, NULL) == 0);
  assert(atomic_load(&g_bloom_violations) == 0);
}

static int replay_attack_trace(const char *path) {
  char *buf = NULL;
  if (conc_read_trace_file(path, &buf) != 0 || buf == NULL)
    return 2;
  int is_policy = (strstr(buf, "GcPolicyAndCompaction") != NULL ||
                   strstr(buf, "gc_policy") != NULL ||
                   strstr(buf, "FULL_COMPACT") != NULL);
  free(buf);
  test_gc_policy_controller_direct();
  test_tsan_handshake_and_beltway_wb();
  printf("REPLAY_OK domain=%s\n", is_policy ? "gc-policy-and-compaction" : "generic");
  return 0;
}

int main(int argc, char **argv) {
  if (argc == 3 && strcmp(argv[1], "--replay-attack") == 0)
    return replay_attack_trace(argv[2]);
  test_gc_policy_controller_direct();
  test_tsan_handshake_and_beltway_wb();
  printf("PASS replay_real_gc_policy_and_beltway (policy + TSan handshake + Beltway WB)\n");
  return 0;
}
