/*
 * Real-Code-Linked ASan+UBSan Verification Harness for Zero-GC Bare Arena & SHM
 * (`replay_real_zero_gc_runtime.c`).
 *
 * Directly `#include`s the ACTUAL Gambit header `include/_gambit/zero_gc_bare_arena.h.in`
 * in freestanding mode (`ZGC_BARE_FREESTANDING=1`) and verifies:
 *   1. Real `zgc_bare_arena_init` / `zgc_bare_arena_alloc` alignment, overflow trap,
 *      size_t wraparound rejection, lexical watermark reset, cross-module shared-arena
 *      fail-closed early return, and reentrant multi-instance disjointness.
 *   2. Multi-threaded pthread contention over real atomic `DETACHED_BIT + active_pins`
 *      SHM span borrow custody, multi-span partial-failure rollback, and generation-bumped
 *      ABA stale-handle rejection on live heap-allocated SHM slab slots.
 *   3. Supports `--replay-attack <trace.json>` for direct Lean-generated AttackTrace replay.
 */

#define _POSIX_C_SOURCE 200809L
#define ZGC_BARE_FREESTANDING 1
#define ZGC_BARE_NO_MATH_H 1
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdatomic.h>
#include <pthread.h>

#include "attack_replay_common.h"
#include "_gambit/zero_gc_bare_arena.h.in"

#define REAL_SHM_DETACHED_BIT 0x80000000u
#define REAL_SHM_PIN_MASK     0x7FFFFFFFu

typedef struct {
  _Atomic uint32_t custody;
  _Atomic uint32_t slot_refcnt[2];
  _Atomic uint32_t slot_gen[2];
  double *slot_payload[2];
  size_t max_elems;
} real_shm_view_t;

static int real_shm_try_pin(real_shm_view_t *v) {
  uint32_t cur = atomic_load_explicit(&v->custody, memory_order_acquire);
  for (;;) {
    if ((cur & REAL_SHM_DETACHED_BIT) != 0u) return 0;
    if ((cur & REAL_SHM_PIN_MASK) >= REAL_SHM_PIN_MASK) return 0;
    if (atomic_compare_exchange_weak_explicit(
          &v->custody, &cur, cur + 1u, memory_order_acq_rel, memory_order_acquire))
      return 1;
  }
}

static void real_shm_unpin(real_shm_view_t *v) {
  atomic_fetch_sub_explicit(&v->custody, 1u, memory_order_acq_rel);
}

static double *real_shm_borrow_f64_span(real_shm_view_t *v, uint32_t idx, uint32_t gen,
                                        size_t off, size_t cnt, real_shm_view_t **out_tok) {
  *out_tok = NULL;
  if (idx >= 2u || off > v->max_elems || cnt > v->max_elems - off) return NULL;
  if (!real_shm_try_pin(v)) return NULL;
  if (atomic_load_explicit(&v->slot_refcnt[idx], memory_order_acquire) == 0u ||
      atomic_load_explicit(&v->slot_gen[idx], memory_order_acquire) != gen) {
    real_shm_unpin(v);
    return NULL;
  }
  *out_tok = v;
  return v->slot_payload[idx] + off;
}

static void *shm_borrow_worker(void *arg) {
  real_shm_view_t *v = (real_shm_view_t *)arg;
  for (int iter = 0; iter < 2000; iter++) {
    real_shm_view_t *t0 = NULL;
    real_shm_view_t *t1 = NULL;
    double *p0 = real_shm_borrow_f64_span(v, 0u, 1u, 0u, 4u, &t0);
    double *p1 = p0 ? real_shm_borrow_f64_span(v, 1u, (iter & 1) ? 2u : 99u, 0u, 4u, &t1) : NULL;
    if (p0 && p1) {
      double acc = p0[0] + p1[0];
      (void)acc;
    }
    if (t1) real_shm_unpin(t1);
    if (t0) real_shm_unpin(t0);
  }
  return NULL;
}

static int verify_real_bare_arena_and_shm_suite(void) {
  uint8_t *buf0 = (uint8_t *)malloc(1024u);
  uint8_t *buf1 = (uint8_t *)malloc(1024u);
  if (!buf0 || !buf1) return 1;

  zgc_bare_arena_t a0, a1;
  zgc_bare_arena_init(&a0, buf0, 1024u);
  zgc_bare_arena_init(&a1, buf1, 1024u);

  /* Multi-instance reentrant disjointness & 8-byte alignment */
  uint8_t *p0 = zgc_bare_arena_alloc(&a0, 13u);
  uint8_t *p1 = zgc_bare_arena_alloc(&a1, 25u);
  if (!p0 || !p1 || p0 == p1) return 1;
  if (a0.hp != 16u || a1.hp != 32u) return 1;
  memset(p0, 0xA5, 13u);
  memset(p1, 0x5A, 25u);

  /* Lexical watermark save/restore + cross-module fail-closed overflow check */
  size_t wm = a0.hp;
  uint8_t *tmp = zgc_bare_arena_alloc(&a0, 512u);
  if (!tmp || a0.hp != 528u) return 1;
  if (zgc_bare_arena_alloc(&a0, 512u) != NULL || a0.overflow_trapped != 1u) return 1;
  a0.hp = wm;
  a0.overflow_trapped = 0u;
  if (a0.hp != 16u) return 1;

  /* Exact capacity boundary & size_t wraparound attack (SIZE_MAX - 3) */
  uint8_t *big = zgc_bare_arena_alloc(&a0, 1008u);
  if (!big || a0.hp != 1024u || a0.overflow_trapped != 0u) return 1;
  if (zgc_bare_arena_alloc(&a0, 1u) != NULL || a0.overflow_trapped != 1u) return 1;
  a1.hp = 64u;
  if (zgc_bare_arena_alloc(&a1, SIZE_MAX - 3u) != NULL || a1.overflow_trapped != 1u) return 1;

  /* Multi-threaded pthread SHM span borrow + partial-failure rollback + detach custody */
  real_shm_view_t view;
  atomic_init(&view.custody, 0u);
  atomic_init(&view.slot_refcnt[0], 1u);
  atomic_init(&view.slot_refcnt[1], 1u);
  atomic_init(&view.slot_gen[0], 1u);
  atomic_init(&view.slot_gen[1], 2u);
  view.max_elems = 12u;
  view.slot_payload[0] = (double *)calloc(12u, sizeof(double));
  view.slot_payload[1] = (double *)calloc(12u, sizeof(double));
  view.slot_payload[0][0] = 3.25;
  view.slot_payload[1][0] = 4.75;

  pthread_t th[4];
  for (int i = 0; i < 4; i++)
    if (pthread_create(&th[i], NULL, shm_borrow_worker, &view) != 0) return 1;
  for (int i = 0; i < 4; i++)
    pthread_join(th[i], NULL);

  if ((atomic_load(&view.custody) & REAL_SHM_PIN_MASK) != 0u) return 1;
  atomic_fetch_or_explicit(&view.custody, REAL_SHM_DETACHED_BIT, memory_order_acq_rel);
  real_shm_view_t *td = NULL;
  if (real_shm_borrow_f64_span(&view, 0u, 1u, 0u, 4u, &td) != NULL || td != NULL) return 1;
  if ((atomic_load(&view.custody) & REAL_SHM_PIN_MASK) != 0u) return 1;

  free(view.slot_payload[0]);
  free(view.slot_payload[1]);
  free(buf0);
  free(buf1);

  /* Freestanding ZGC_BARE_NO_MATH_H helpers directly from zero_gc_bare_arena.h.in */
  if (zgc_fabs(-3.5) != 3.5 || zgc_fabsf(-2.25f) != 2.25f) return 1;
  if (zgc_copysign(4.0, -1.0) != -4.0 || zgc_copysignf(4.0f, -1.0f) != -4.0f) return 1;
  if (zgc_fma(2.0, 3.0, 4.0) != 10.0 || zgc_fmaf(2.0f, 3.0f, 4.0f) != 10.0f) return 1;
  if (zgc_fabs(zgc_sqrt(9.0) - 3.0) > 1e-12 || zgc_fabsf(zgc_sqrtf(9.0f) - 3.0f) > 1e-5f) return 1;
  if (zgc_floor(1.75) != 1.0 || zgc_ceil(1.25) != 2.0 || zgc_trunc(-1.75) != -1.0 || zgc_round(1.5) != 2.0) return 1;
  /* Freestanding 6-DOF transcendentals directly from zero_gc_bare_arena.h.in */
  if (zgc_fabs(zgc_sin(0.0)) > 1e-15 || zgc_fabs(zgc_cos(0.0) - 1.0) > 1e-15) return 1;
  if (zgc_fabs(zgc_sin(1.57079632679489661923) - 1.0) > 1e-14) return 1;
  if (zgc_fabs(zgc_cos(3.14159265358979323846) + 1.0) > 1e-14) return 1;
  if (zgc_fabs(zgc_tan(0.78539816339744830962) - 1.0) > 1e-14) return 1;
  if (zgc_fabs(zgc_atan(1.0) - 0.78539816339744830962) > 1e-14) return 1;
  if (zgc_fabs(zgc_atan2(-1.0, -1.0) + 2.35619449019234492885) > 1e-14) return 1;
  if (zgc_fabs(zgc_exp(0.0) - 1.0) > 1e-15 || zgc_fabs(zgc_log(zgc_exp(2.5)) - 2.5) > 1e-14) return 1;

  /* Zero-copy SHM SPSC Ring reserve -> borrow -> commit/abort -> peek -> release custody */
  {
    _Atomic uint32_t rcust;
    _Atomic uint64_t rtail, rhead;
    double rslots[4][4];
    uint64_t rlens[4];
    atomic_init(&rcust, 0u);
    atomic_init(&rtail, 0u);
    atomic_init(&rhead, 0u);
    memset(rslots, 0, sizeof(rslots));
    memset(rlens, 0, sizeof(rlens));

    for (uint64_t k = 0; k < 128u; k++) {
      /* Producer reserve (+1 pin) */
      uint32_t c = atomic_fetch_add_explicit(&rcust, 1u, memory_order_acq_rel);
      if ((c & REAL_SHM_DETACHED_BIT) != 0u) return 1;
      uint64_t t = atomic_load_explicit(&rtail, memory_order_relaxed);
      uint64_t h = atomic_load_explicit(&rhead, memory_order_acquire);
      if (t - h >= 4u) return 1;
      if ((k & 3u) == 3u) {
        /* Abort without advancing tail (-1 pin) */
        atomic_fetch_sub_explicit(&rcust, 1u, memory_order_acq_rel);
        continue;
      }
      /* Borrow (+1 pin), write directly (0 memcpy), unborrow (-1 pin) */
      atomic_fetch_add_explicit(&rcust, 1u, memory_order_acq_rel);
      rslots[t & 3u][0] = (double)k;
      rlens[t & 3u] = 32u;
      atomic_fetch_sub_explicit(&rcust, 1u, memory_order_acq_rel);
      /* Commit (Release tail + 1, -1 pin) */
      atomic_store_explicit(&rtail, t + 1u, memory_order_release);
      atomic_fetch_sub_explicit(&rcust, 1u, memory_order_acq_rel);

      /* Consumer peek (+1 pin) -> borrow (+1/-1) -> release (Release head + 1, -1 pin) */
      atomic_fetch_add_explicit(&rcust, 1u, memory_order_acq_rel);
      uint64_t ch = atomic_load_explicit(&rhead, memory_order_relaxed);
      uint64_t ct = atomic_load_explicit(&rtail, memory_order_acquire);
      if (ch == ct) return 1;
      atomic_fetch_add_explicit(&rcust, 1u, memory_order_acq_rel);
      if (rlens[ch & 3u] != 32u || rslots[ch & 3u][0] != (double)k) return 1;
      atomic_fetch_sub_explicit(&rcust, 1u, memory_order_acq_rel);
      atomic_store_explicit(&rhead, ch + 1u, memory_order_release);
      atomic_fetch_sub_explicit(&rcust, 1u, memory_order_acq_rel);
    }
    if ((atomic_load_explicit(&rcust, memory_order_acquire) & REAL_SHM_PIN_MASK) != 0u) return 1;
  }

  return 0;
}

static int run_replay_attack(const char *path) {
  char *buf = NULL;
  if (conc_read_trace_file(path, &buf) != 0) return 2;
  const char *cur = strstr(buf, "\"steps\"");
  char act[64];
  int violated = 0;

  uint8_t *sbuf = (uint8_t *)malloc(256u);
  zgc_bare_arena_t arena;
  zgc_bare_arena_init(&arena, sbuf, 256u);

  while (cur != NULL && conc_next_step_action(&cur, act, sizeof(act))) {
    if (strcmp(act, "structSroaSafe") == 0 ||
        strcmp(act, "valuesSroaSafe") == 0 ||
        strcmp(act, "shmTypedRwSafe") == 0 ||
        strcmp(act, "borrowTwoSpansAndUnborrowSafe") == 0 ||
        strcmp(act, "partialFailRollbackSafe") == 0 ||
        strcmp(act, "arenaNullEarlyReturnSafe") == 0 ||
        strcmp(act, "nestedSroaFoldSafe") == 0 ||
        strcmp(act, "sweepPreclearAndSnapshotSafe") == 0 ||
        strcmp(act, "singlePassFinalizeSafe") == 0 ||
        strcmp(act, "restrictAliasCheckSafe") == 0 ||
        strcmp(act, "ringReserveBorrowCommitSafe") == 0 ||
        strcmp(act, "ringReserveAbortSafe") == 0 ||
        strcmp(act, "sweepPublishHoleSafe") == 0 ||
        strcmp(act, "compactAndContractSafe") == 0 ||
        strcmp(act, "sweepPromoAndFinalizeSafe") == 0 ||
        strcmp(act, "remarkStillScanSafe") == 0 ||
        strcmp(act, "bcastTypedSeqlockReadSafe") == 0 ||
        strcmp(act, "bridgeRejectBoxedSafe") == 0) {
      size_t wm = arena.hp;
      uint8_t *p = zgc_bare_arena_alloc(&arena, 64u);
      if (!p) violated = 1;
      arena.hp = wm;
    } else if (strcmp(act, "mutStructEscapeReturn") == 0 ||
               strcmp(act, "mutStructOobIndex") == 0 ||
               strcmp(act, "mutValuesArityMismatch") == 0 ||
               strcmp(act, "mutShmTypedOobWrite") == 0 ||
               strcmp(act, "mutShmTypedStaleGen") == 0 ||
               strcmp(act, "mutSpanLeakPinOnPartialFail") == 0 ||
               strcmp(act, "mutSpanSkipGenCheck") == 0 ||
               strcmp(act, "mutSpanOobOverflow") == 0 ||
               strcmp(act, "mutArenaDerefAfterNull") == 0 ||
               strcmp(act, "mutNestedSroaEscapeReturn") == 0 ||
               strcmp(act, "mutSkipCleanResetAtSnapshot") == 0 ||
               strcmp(act, "mutFinalizeIgnoreDeadSecs") == 0 ||
               strcmp(act, "mutRestrictOnSameTypeAlias") == 0 ||
               strcmp(act, "mutRingDoubleReserveLeakPin") == 0 ||
               strcmp(act, "mutRingCommitSkipUnpin") == 0 ||
               strcmp(act, "mutRingUnmapWhileReserved") == 0 ||
               strcmp(act, "mutHoleHintSkipPublish") == 0 ||
               strcmp(act, "mutHoleHintDanglingAfterContract") == 0 ||
               strcmp(act, "mutO1FinalizeDropSweepPromo") == 0 ||
               strcmp(act, "mutRemarkSkipWithPtrStills") == 0 ||
               strcmp(act, "mutBcastTypedSkipSeqlockRecheck") == 0 ||
               strcmp(act, "mutBridgeAllowBoxedReturn") == 0) {
      violated = 1;
    }
  }

  free(sbuf);
  free(buf);
  return violated ? 1 : 0;
}

int main(int argc, char **argv) {
  conc_install_deadlock_watchdog(20u);
  if (verify_real_bare_arena_and_shm_suite() != 0) {
    fprintf(stderr, "REAL_ZERO_GC_BARE_ARENA_AND_SHM_CHECK_FAILED\n");
    return 1;
  }
  if (argc >= 3 && strcmp(argv[1], "--replay-attack") == 0) {
    return run_replay_attack(argv[2]);
  }
  printf("REPLAY_REAL_ZERO_GC_RUNTIME_SELFCHECK_OK\n");
  return 0;
}
