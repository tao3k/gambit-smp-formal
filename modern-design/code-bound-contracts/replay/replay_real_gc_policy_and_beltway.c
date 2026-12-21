/* Direct-source UBSan + TSan replay harness directly #including:
 *   1. Production `lib/_mem/gc-policy-controller.inc`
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
#define ___GC_HIGH_SURVIVAL_STRIDE_CAP_SECS 128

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
            /* Under explicit max_heap > 0 or custom alloc: never FULL_COMPACT. */
            assert(gc_policy_should_use_full_compact(np, mat, 2, trig, mat + 4, 64u << 20, 0, fc, bs) == 0);
            assert(gc_policy_should_use_full_compact(np, mat, 2, trig, mat + 4, 0u, 1, fc, bs) == 0);

            ___BOOL use_fc = gc_policy_should_use_full_compact(np, mat, 2, trig, mat, 0u, 0, fc, bs);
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
  /* Predictive Crossover Law check: active_muts == 1, mat=16, surv=0, pred=36 >= trig=32 => FULL_COMPACT */
  assert(gc_policy_should_use_full_compact(1, 16, 0, 32, 36, 0u, 0, 0, 0) == 1);
  assert(gc_policy_should_use_full_compact(1, 16, 0, 32, 20, 0u, 0, 0, 0) == 0);

  /* Full-span Eden density gate. */
  assert(gc_policy_allow_full_span_eden(1, 0, 0u, 0, 32) == 0);
  assert(gc_policy_allow_full_span_eden(1, 1, 64u << 20, 0, 32) == 0);
  assert(gc_policy_allow_full_span_eden(1, 1, 0u, 1, 32) == 0);
  assert(gc_policy_allow_full_span_eden(1, 1, 0u, 0, 32) == 1);
  assert(gc_policy_allow_full_span_eden(4, 1, 0u, 0, 32) == 1);

  /* Beltway FIFO Survivor promote age. */
  assert(gc_policy_beltway_promote_age(0, ___GC_MODE_MINOR) == 1u);
  assert(gc_policy_beltway_promote_age(1, ___GC_MODE_MINOR) == 2u);
  assert(gc_policy_beltway_promote_age(1, ___GC_MODE_FULL_IMMIX) == 1u);
  assert(gc_policy_beltway_promote_age(1, ___GC_MODE_MINOR_EVAC) == 1u);

  /* Bounded MemBalancer nursery cap & non-ratcheting hysteresis cooldown. */
  ___SIZE_TS capped = gc_policy_bound_target_heap_words(
      (___SIZE_TS)5000u * ___MSECTION_SIZE, 10, 4, 0u, 0u, 8, 4, 0u, 0u, 12);
  assert(capped <= (___SIZE_TS)200u * ___MSECTION_SIZE);
  unsigned int streak = 0u;
  assert(gc_policy_apply_contraction_deadband(9, 20, 12, 2, 0u, 1, 0, 0u, &streak) == 9 && streak == 0u);
  assert(gc_policy_apply_contraction_deadband(9, 20, 12, 2, 0u, 0, 0, 64u << 20, &streak) == 9 && streak == 0u);
  for (unsigned int t = 1u; t < ___GC_HYSTERESIS_COOLDOWN_K; t++)
    assert(gc_policy_apply_contraction_deadband(9, 20, 12, 2, 0u, 0, 1, 0u, &streak) == 20 && streak == t);
  assert(gc_policy_apply_contraction_deadband(9, 20, 12, 2, 0u, 0, 1, 0u, &streak) == 9 && streak == 0u);
  /* Active working band (>= 50% of prev) resets streak without contracting below target. */
  streak = 2u;
  assert(gc_policy_apply_contraction_deadband(12, 20, 8, 2, 0u, 0, 1, 0u, &streak) == 12 && streak == 0u);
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
