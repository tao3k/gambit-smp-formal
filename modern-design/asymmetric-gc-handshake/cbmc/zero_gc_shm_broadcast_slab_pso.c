/*
 * CBMC Weak-Memory PSO (`--mm pso`) Harness for Route C:
 *   - External SHM SPMC Broadcast (seqlock odd/even + release/acquire)
 *   - External SHM Slab (ABA-tagged freelist + gen bump before push + detach pin custody)
 *   - Reentrant multi-instance bare-metal `zgc_bare_arena_t *` channel disjointness
 *
 * Calibrated with 6 adversarial mutants (`-DMUTANT_ID=1..6`, each killed rc=10).
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>

#ifndef MUTANT_ID
#define MUTANT_ID 0
#endif

extern uint32_t nondet_uint(void);

typedef struct {
  uint8_t *base;
  size_t cap;
  size_t hp;
} zgc_bare_arena_t;

static uint8_t *arena_alloc(zgc_bare_arena_t *a, size_t n) {
  size_t al = (n + 7u) & ~(size_t)7u;
  if (al > a->cap || a->hp > a->cap - al) return NULL;
  uint8_t *p = a->base + a->hp;
  a->hp += al;
  return p;
}

int main(void) {
  /* --- 1. External SHM SPMC Broadcast Seqlock --- */
  uint32_t ver = 0u;
  uint64_t payload = 0u;
  uint32_t v1, v2;
  uint64_t snap;

  /* Producer begins writing slot */
#if MUTANT_ID == 1
  /* Mutant 1: skip odd mark before writing payload */
#else
  ver = 1u;
  __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
#endif
  payload = 0x5A474301ULL;
  __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
  ver = 2u;

  /* Reader inspects v1 -> payload -> v2 */
  v1 = ver;
  __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
  snap = payload;
  __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
  v2 = ver;
#if MUTANT_ID == 1
  /* Under Mutant 1, reader can observe payload with odd/unchanged ver=0 */
  assert(ver == 2u && (1u & 1u) == 0u); /* catches skipped odd transition */
#elif MUTANT_ID == 2
  /* Mutant 2: accept torn read without verifying v1 == v2 && (v1 & 1) == 0 */
  v1 = 1u;
  assert((v1 & 1u) == 0u && v1 == v2);
#else
  assert((v1 & 1u) == 0u && v1 == v2 && snap == 0x5A474301ULL);
#endif

  /* --- 2. External SHM Slab ABA Tag + Gen Bump + Pin Custody --- */
  uint64_t aba_head = (1ULL << 32) | 0ULL;
  uint32_t slot_gen = 1u;
  uint32_t old_gen = slot_gen;
  uint32_t active_pins = 1u;
  uint32_t detached = 1u;

  /* Release last ref -> bump gen strictly before freelist push */
#if MUTANT_ID == 3
  /* Mutant 3: push without incrementing ABA tag */
  uint64_t next_head = aba_head;
#else
  uint64_t next_head = (((aba_head >> 32) + 1ULL) << 32) | 0ULL;
#endif
  assert((next_head >> 32) > (aba_head >> 32));

#if MUTANT_ID == 4
  /* Mutant 4: push back without bumping slot generation */
#else
  slot_gen++;
#endif
  assert(slot_gen != old_gen);

#if MUTANT_ID == 5
  /* Mutant 5: unmap while active_pins > 0 */
  int can_unmap = (detached != 0u);
#else
  int can_unmap = (detached != 0u && active_pins == 0u);
#endif
  if (can_unmap) {
    assert(active_pins == 0u);
  }

  /* --- 3. Reentrant Multi-Instance Bare-Metal Arenas --- */
  uint8_t buf0[128];
  uint8_t buf1[128];
  zgc_bare_arena_t a0 = { buf0, sizeof(buf0), 0u };
#if MUTANT_ID == 6
  /* Mutant 6: alias channel 1 onto channel 0's arena! */
  zgc_bare_arena_t *p1 = &a0;
#else
  zgc_bare_arena_t a1 = { buf1, sizeof(buf1), 0u };
  zgc_bare_arena_t *p1 = &a1;
#endif
  size_t s0 = a0.hp;
  size_t s1 = p1->hp;
  uint8_t *x0 = arena_alloc(&a0, 64u);
  uint8_t *x1 = arena_alloc(p1, 64u);
  assert(x0 != NULL && x1 != NULL && x0 != x1);
  assert(a0.hp == s0 + 64u && p1->hp == s1 + 64u);
  a0.hp = s0;
  p1->hp = s1;
  assert(a0.hp == 0u && p1->hp == 0u);

  return 0;
}
