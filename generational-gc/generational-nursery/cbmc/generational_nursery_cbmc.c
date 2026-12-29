#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern unsigned int nondet_uint(void);
extern int nondet_int(void);

/* Bounded symbolic parameters matching lib/_mem/local-nursery.inc.c
 * power-of-2 open-addressing visited table (scaled down for fast SAT solving
 * while preserving exact wrap-around, collision probing, and load-factor abort). */
#define VISITED_CAP 8u
#define VISITED_MAX 6u

typedef struct {
  uintptr_t visited[VISITED_CAP];
  unsigned int vis_count;
  int aborted;
} local_tracer_t;

static int local_tracer_visit_body(local_tracer_t *tr, uintptr_t key) {
  unsigned int mask = VISITED_CAP - 1u;
  unsigned int slot = (unsigned int)(((key >> 4) ^ (key >> 11)) & mask);
  for (unsigned int probes = 0u; probes < VISITED_CAP; probes++) {
    uintptr_t cur = tr->visited[slot];
    if (cur == key)
      return 0;
    if (cur == 0u) {
#ifndef MUTANT_NO_VISITED_ABORT
      if (tr->vis_count >= VISITED_MAX) {
        tr->aborted = 1;
        return 0;
      }
#endif
      tr->visited[slot] = key;
      tr->vis_count++;
      return 1;
    }
    slot = (slot + 1u) & mask;
  }
  tr->aborted = 1;
  return 0;
}

static int compute_remset_next_cap(int cap) {
  if (cap == 0)
    return 64;
#ifdef MUTANT_REMSET_CAP_OVERFLOW
  return cap * 2;
#else
  if (cap > (INT32_MAX / 2))
    return 0; /* clean allocation failure instead of signed overflow UB */
  int ncap = cap * 2;
  if (ncap <= cap)
    return 0;
  return ncap;
#endif
}

int main(void) {
  /* 1. Local nursery open-addressing visited table: bounded probing, exact
   *    deduplication, and conservative abort before saturation. */
  local_tracer_t tr;
  memset(&tr, 0, sizeof(tr));

  for (unsigned int i = 0u; i < VISITED_MAX + 2u; i++) {
    uintptr_t key = (uintptr_t)((i + 1u) * 16u);
    int inserted = local_tracer_visit_body(&tr, key);
    if (i < VISITED_MAX) {
      assert(inserted == 1);
      assert(tr.aborted == 0);
      /* Re-visiting same key must deduplicate without inserting or aborting */
      assert(local_tracer_visit_body(&tr, key) == 0);
    } else {
      assert(inserted == 0);
      assert(tr.aborted == 1);
    }
  }
  assert(tr.vis_count <= VISITED_MAX);

  /* 2. Remembered-set geometric growth signed-overflow guard across arbitrary caps */
  int cap = nondet_int();
  __CPROVER_assume(cap >= 0);
  int ncap = compute_remset_next_cap(cap);
  if (cap <= (INT32_MAX / 2)) {
    assert(ncap > cap);
  } else {
    assert(ncap == 0);
  }

  /* 3. ___STILL_DIRTY flag bit disjointness under atomic fetch-or */
  unsigned int flag_young = 1u << 0;
  unsigned int flag_dirty = 1u << 1;
  unsigned int flag_all_cards = 1u << 2;
  unsigned int flag_card_map = 1u << 3;
  unsigned int flag_global = 1u << 4;
  unsigned int init_flags = nondet_uint() & 0x1Fu;
  unsigned int after_or = init_flags | flag_dirty;
  assert((after_or & flag_dirty) != 0u);
  assert((after_or & flag_young) == (init_flags & flag_young));
  assert((after_or & flag_card_map) == (init_flags & flag_card_map));
  assert((after_or & flag_global) == (init_flags & flag_global));
  unsigned int after_clear = after_or & ~(flag_dirty | flag_all_cards);
  assert((after_clear & (flag_dirty | flag_all_cards)) == 0u);
  assert((after_clear & flag_young) == (init_flags & flag_young));
  assert((after_clear & flag_global) == (init_flags & flag_global));

  return 0;
}
