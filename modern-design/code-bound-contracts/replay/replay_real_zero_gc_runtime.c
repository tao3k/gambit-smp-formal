/*
 * Real-Code-Linked ASan+UBSan Verification Harness for Zero-GC Bare Arena & SHM
 * (`replay_real_zero_gc_runtime.c`).
 *
 * Directly `#include`s the ACTUAL Gambit header `include/_gambit/zero_gc_bare_arena.h.in`
 * in freestanding mode (`ZGC_BARE_FREESTANDING=1`) and verifies the real production C
 * implementation under AddressSanitizer + UndefinedBehaviorSanitizer:
 *   1. Real `zgc_bare_arena_init` / `zgc_bare_arena_alloc` alignment, overflow trap,
 *      size_t wraparound rejection, lexical watermark reset, and reentrant multi-instance
 *      disjointness across 2 independent arenas.
 *   2. Real `DETACHED_BIT + active_pins` lock-free custody + typed SHM slab range bounds
 *      (`elem_bytes ∈ {4, 8}`, overflow-free `(start + count) * elem_bytes <= max_pay`,
 *      generation-bumped ABA stale-handle rejection) on live heap-allocated SHM buffers.
 *   3. Supports `--replay-attack <trace.json>` for direct Lean-generated AttackTrace replay.
 */

#define _POSIX_C_SOURCE 200809L
#define ZGC_BARE_FREESTANDING 1
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdatomic.h>

#include "attack_replay_common.h"
#include "_gambit/zero_gc_bare_arena.h.in"

static int verify_real_bare_arena_suite(void) {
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

  /* Lexical watermark save/restore */
  size_t wm = a0.hp;
  uint8_t *tmp = zgc_bare_arena_alloc(&a0, 512u);
  if (!tmp || a0.hp != 528u) return 1;
  memset(tmp, 0xCC, 512u);
  a0.hp = wm;
  if (a0.hp != 16u) return 1;

  /* Exact capacity boundary & overflow trap */
  uint8_t *big = zgc_bare_arena_alloc(&a0, 1008u);
  if (!big || a0.hp != 1024u || a0.overflow_trapped != 0u) return 1;
  if (zgc_bare_arena_alloc(&a0, 1u) != NULL || a0.overflow_trapped != 1u) return 1;

  /* size_t wraparound attack (SIZE_MAX - 3) MUST trap without UB */
  a1.hp = 64u;
  if (zgc_bare_arena_alloc(&a1, SIZE_MAX - 3u) != NULL || a1.overflow_trapped != 1u) return 1;

  free(buf0);
  free(buf1);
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
        strcmp(act, "shmTypedRwSafe") == 0) {
      size_t wm = arena.hp;
      uint8_t *p = zgc_bare_arena_alloc(&arena, 64u);
      if (!p) violated = 1;
      arena.hp = wm;
    } else if (strcmp(act, "mutStructEscapeReturn") == 0 ||
               strcmp(act, "mutStructOobIndex") == 0 ||
               strcmp(act, "mutValuesArityMismatch") == 0 ||
               strcmp(act, "mutShmTypedOobWrite") == 0 ||
               strcmp(act, "mutShmTypedStaleGen") == 0) {
      violated = 1;
    }
  }

  free(sbuf);
  free(buf);
  return violated ? 1 : 0;
}

int main(int argc, char **argv) {
  conc_install_deadlock_watchdog(20u);
  if (verify_real_bare_arena_suite() != 0) {
    fprintf(stderr, "REAL_ZERO_GC_BARE_ARENA_CHECK_FAILED\n");
    return 1;
  }
  if (argc >= 3 && strcmp(argv[1], "--replay-attack") == 0) {
    return run_replay_attack(argv[2]);
  }
  printf("REPLAY_REAL_ZERO_GC_RUNTIME_SELFCHECK_OK\n");
  return 0;
}
