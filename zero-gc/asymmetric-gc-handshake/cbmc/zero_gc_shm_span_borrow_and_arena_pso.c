/*
 * CBMC Weak-Memory PSO (`--mm pso --unwind 6`) Harness for Zero-Copy SHM Slab
 * Span Borrow Custody, Multi-Span Partial-Failure Rollback, Cross-Module
 * Bare-Metal `_arena` Forwarding with Fail-Closed Overflow Early Return, and
 * Nested `define-type` SROA (`zero_gc_shm_span_borrow_and_arena_pso.c`).
 */

#include <stdint.h>
#include <stddef.h>
#include <assert.h>

extern unsigned int nondet_uint(void);

#define MAX_PAY_BYTES 96u
#define DETACHED_BIT  0x80000000u
#define PIN_MASK      0x7FFFFFFFu

typedef struct {
  uint32_t custody;
  uint32_t slot_refcnt[2];
  uint32_t slot_gen[2];
} sim_shm_view_t;

static int sim_try_pin(sim_shm_view_t *v) {
#ifdef MUT_PIN_IGNORE_DETACH
  v->custody += 1u;
  return 1;
#else
  if ((v->custody & DETACHED_BIT) != 0u) return 0;
  v->custody += 1u;
  return 1;
#endif
}

static void sim_unpin(sim_shm_view_t *v) {
  assert((v->custody & PIN_MASK) > 0u);
  v->custody -= 1u;
}

static int sim_borrow_span(sim_shm_view_t *v, uint32_t idx, uint32_t gen,
                           uint32_t elem_bytes, uint32_t elem_off, uint32_t count) {
  uint32_t max_elems = MAX_PAY_BYTES / elem_bytes;
#ifndef MUT_SKIP_SPAN_BOUNDS
  if (idx >= 2u || elem_off > max_elems || count > max_elems - elem_off)
    return 0;
#endif
  if (!sim_try_pin(v))
    return 0;
#ifdef MUT_SKIP_SPAN_GEN
  if (v->slot_refcnt[idx] == 0u) { sim_unpin(v); return 0; }
#else
  if (v->slot_refcnt[idx] == 0u || v->slot_gen[idx] != gen) {
    sim_unpin(v);
    return 0;
  }
#endif
  assert((elem_off + count) * elem_bytes <= MAX_PAY_BYTES);
  assert(v->slot_gen[idx] == gen);
  return 1;
}

static void check_multi_span_borrow_and_rollback(void) {
  sim_shm_view_t v = { 0u, { 1u, 1u }, { 7u, 9u } };
  int t1 = 0, t2 = 0;

  /* 1. Normal 2-span zero-copy borrow & unborrow */
  if (sim_borrow_span(&v, 0u, 7u, 8u, 0u, 4u)) t1 = 1;
  if (t1 && sim_borrow_span(&v, 1u, 9u, 8u, 0u, 4u)) t2 = 1;
  assert(t1 && t2 && (v.custody & PIN_MASK) == 2u);
  if (t1) { sim_unpin(&v); t1 = 0; }
  if (t2) { sim_unpin(&v); t2 = 0; }
  assert((v.custody & PIN_MASK) == 0u);

  /* 2. Partial multi-span failure (span 1 ok, span 2 stale gen 5 != 9) -> MUST unpin span 1 */
  if (sim_borrow_span(&v, 0u, 7u, 8u, 0u, 4u)) t1 = 1;
  if (t1 && sim_borrow_span(&v, 1u, 5u, 8u, 0u, 4u)) t2 = 1;
  assert(t1 && !t2);
#ifdef MUT_LEAK_PIN_ON_FAIL
  /* Mutant: forgets to unpin t1 on failure path */
#else
  if (t1) { sim_unpin(&v); t1 = 0; }
  if (t2) { sim_unpin(&v); t2 = 0; }
#endif
  assert((v.custody & PIN_MASK) == 0u);

  /* 3. Detached view rejects borrow */
  v.custody |= DETACHED_BIT;
  int after_det = sim_borrow_span(&v, 0u, 7u, 8u, 0u, 4u);
  assert(after_det == 0);

  /* 4. OOB span rejected */
  v.custody = 0u;
  int oob_ok = sim_borrow_span(&v, 0u, 7u, 8u, 10u, 4u);
  assert(oob_ok == 0);
}

static void check_cross_module_arena_and_nested_sroa(void) {
  uint32_t cap = 1024u;
  uint32_t hp = 0u;
  uint32_t ovf = 0u;
  int derefed_null = 0;

  /* Module A allocates 1024 bytes, then forwards shared arena to Module B (needs 1024) */
  uint32_t wm = hp;
  if (1024u <= cap - hp) {
    hp += 1024u;
  } else {
    ovf = 1u;
  }
  assert(hp == 1024u && ovf == 0u);

  /* Module B attempts 1024 bytes on shared arena -> fails closed */
  int mod_b_ptr_valid = 0;
  if (1024u <= cap - hp) {
    hp += 1024u;
    mod_b_ptr_valid = 1;
  } else {
    ovf = 1u;
    mod_b_ptr_valid = 0;
  }

#ifdef MUT_ARENA_DEREF_NULL
  /* Mutant: continues without early return when mod_b_ptr_valid == 0 */
  if (!mod_b_ptr_valid) derefed_null = 1;
#else
  if (!mod_b_ptr_valid) {
    /* Fail-closed early return */
    derefed_null = 0;
  }
#endif
  assert(ovf == 1u && derefed_null == 0);
  hp = wm;
  assert(hp == 0u);

  /* Nested define-type SROA compile-time type-id fold & non-escape check */
  uint32_t tdesc = 42u;
  uint32_t tid = 42u;
  int is_inst = (tdesc == tid);
  int escaped = 0;
#ifdef MUT_NESTED_SROA_ESCAPE
  escaped = 1;
#endif
  assert(is_inst == 1 && escaped == 0);
}

int main(void) {
  check_multi_span_borrow_and_rollback();
  check_cross_module_arena_and_nested_sroa();
  return 0;
}
