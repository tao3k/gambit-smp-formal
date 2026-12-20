/*
 * Direct-Source Production CBMC Weak-Memory PSO (--mm pso) Harness:
 * Directly #includes Gambit's real production `include/_gambit/zero_gc_bare_arena.h.in`
 * (no hand-copied model) and verifies:
 *   1. Real `zgc_bare_arena_init` / `zgc_bare_arena_alloc` overflow immunity
 *      across symbolic `size_t` inputs (`SIZE_MAX`, `SIZE_MAX - 3`, `cap - 3`).
 *   2. Exact 8-byte alignment, disjoint allocation slices, and watermark restore.
 *   3. Reentrant multi-thread isolation (`zero-gc-bare-reentrant`): two threads
 *      with independent `zgc_bare_arena_t` instances have zero interference
 *      under `--mm pso`.
 *
 * Negative Mutants (all MUST fail under `--mm pso`, rc=10):
 *   - MUTANT_REAL_BARE_SHARED_ARENA_RACE
 *   - MUTANT_REAL_BARE_SKIP_WATERMARK_RESTORE
 *   - MUTANT_REAL_BARE_ASSUME_UNALIGNED_FITS
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>

#define ZGC_BARE_FREESTANDING 1
#define ZGC_BARE_NO_MATH_H 1

#ifdef ZGC_USE_INCLUDE_PATH
#include "_gambit/zero_gc_bare_arena.h.in"
#else
#include "../../../../../.data/worktrees/gambit-modern-design/include/_gambit/zero_gc_bare_arena.h.in"
#endif

extern size_t nondet_size_t(void);
extern void __CPROVER_fence(const char *kind, ...);

static uint8_t g_buf0[64];
static uint8_t g_buf1[64];
static zgc_bare_arena_t g_arena0;
static zgc_bare_arena_t g_arena1;
static volatile int g_t1_done = 0;

static void worker_thread(void) {
#ifdef MUTANT_REAL_BARE_SHARED_ARENA_RACE
  zgc_bare_arena_t *a = &g_arena0;
#else
  zgc_bare_arena_t *a = &g_arena1;
#endif
  uint8_t *p = zgc_bare_arena_alloc(a, 16u);
  assert(p != NULL);
  p[0] = 0x5Au;
  p[15] = 0xA5u;
  __CPROVER_fence("WWfence", "RWfence");
  g_t1_done = 1;
}

int main(void) {
  zgc_bare_arena_init(&g_arena0, g_buf0, sizeof(g_buf0));
  zgc_bare_arena_init(&g_arena1, g_buf1, sizeof(g_buf1));

  /* 1. Real production overflow traps (wraparound & alignment-padding overflow) */
  assert(zgc_bare_arena_alloc(&g_arena0, (size_t)-1) == NULL);
  assert(g_arena0.overflow_trapped == 1u);
  assert(g_arena0.hp == 0u);
  g_arena0.overflow_trapped = 0u;

  assert(zgc_bare_arena_alloc(&g_arena0, (size_t)-3) == NULL);
  assert(g_arena0.hp == 0u);
  g_arena0.overflow_trapped = 0u;

  /* 2. Symbolic size allocation & alignment-padding boundary safety */
  size_t req = nondet_size_t();
  __CPROVER_assume(req <= 80u);
  uint8_t *s0 = zgc_bare_arena_alloc(&g_arena0, req);
  if (req > 64u) {
    assert(s0 == NULL);
    assert(g_arena0.hp == 0u);
  } else {
    assert(s0 == &g_buf0[0]);
    assert((g_arena0.hp & 7u) == 0u);
    assert(g_arena0.hp >= req && g_arena0.hp <= 64u);
  }

  /* Reset and verify cap - 3 unaligned edge case on 60-byte cap */
  zgc_bare_arena_init(&g_arena0, g_buf0, 60u);
  uint8_t *edge = zgc_bare_arena_alloc(&g_arena0, 57u);
#ifdef MUTANT_REAL_BARE_ASSUME_UNALIGNED_FITS
  assert(edge != NULL);
#else
  /* 57 padded to 8-byte alignment is 64 > 60 -> MUST fail closed */
  assert(edge == NULL);
  assert(g_arena0.overflow_trapped == 1u);
  assert(g_arena0.hp == 0u);
#endif

  /* 3. Watermark save/restore across two ticks */
  zgc_bare_arena_init(&g_arena0, g_buf0, 64u);
  size_t wm = g_arena0.hp;
  uint8_t *t0 = zgc_bare_arena_alloc(&g_arena0, 48u);
  assert(t0 != NULL);
#ifndef MUTANT_REAL_BARE_SKIP_WATERMARK_RESTORE
  g_arena0.hp = wm;
#endif
  uint8_t *t1 = zgc_bare_arena_alloc(&g_arena0, 48u);
  assert(t1 != NULL);

  /* 4. Reentrant concurrent isolation under PSO */
  zgc_bare_arena_init(&g_arena0, g_buf0, 64u);
  zgc_bare_arena_init(&g_arena1, g_buf1, 64u);
__CPROVER_ASYNC_1:
  worker_thread();
  uint8_t *m0 = zgc_bare_arena_alloc(&g_arena0, 16u);
  assert(m0 != NULL);
  m0[0] = 0x11u;
  __CPROVER_assume(g_t1_done == 1);
  __CPROVER_fence("RRfence", "RWfence");
  assert(g_arena0.hp == 16u);
  assert(g_arena1.hp == 16u);
  assert(m0[0] == 0x11u);
  return 0;
}
