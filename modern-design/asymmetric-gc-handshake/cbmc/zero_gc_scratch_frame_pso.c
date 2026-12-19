/*
 * CBMC Weak-Memory PSO (--mm pso) Harness for Lexical Watermark Scratch-Frame
 * Allocation & Escape Guard (`with-zero-gc-frame` inside Enclave).
 *
 * Models nested lexical scratch frames inside a zero-GC enclave hot core:
 *   - Frame enter saves watermark `wm = hp` and increments lexical depth.
 *   - Overflow-safe bump allocation checks `sz <= cap - hp` (no wraparound).
 *   - Upward store check rejects storing a frame-d pointer into outer depth < d.
 *   - Return-escape check rejects returning any pointer inside `[base + wm, base + hp)`.
 *   - Frame exit restores `hp = wm` in O(1), ensuring exact 0-byte leak across
 *     repeated control-loop iterations.
 *
 * 6 Negative Mutants (all MUST fail under `--mm pso`, rc=10):
 *   - MUTANT_SKIP_WATERMARK_RESET
 *   - MUTANT_ALLOW_RETURN_SCRATCH_PTR
 *   - MUTANT_SKIP_BOUNDS_CHECK
 *   - MUTANT_UPWARD_STORE_NO_TRAP
 *   - MUTANT_OVERFLOW_ADD_WRAP
 *   - MUTANT_RESTORE_WRONG_FRAME
 */

#include <assert.h>
#include <stdint.h>

extern uint32_t nondet_uint(void);

#define ARENA_WORDS 32u

typedef struct {
  uint32_t words[ARENA_WORDS];
  uint32_t hp;
  uint32_t cap;
  uint32_t depth;
  uint32_t wm_stack[4];
  uint32_t trapped;
} zgc_scratch_state_t;

typedef struct {
  uint32_t is_scratch;
  uint32_t offset;
  uint32_t region_depth;
} zgc_ptr_t;

static void scratch_init(zgc_scratch_state_t *st) {
  st->hp = 0u;
  st->cap = ARENA_WORDS;
  st->depth = 0u;
  st->trapped = 0u;
  for (uint32_t i = 0u; i < 4u; i++)
    st->wm_stack[i] = 0u;
}

static uint32_t scratch_enter(zgc_scratch_state_t *st) {
  assert(st->depth < 4u);
  uint32_t wm = st->hp;
  st->wm_stack[st->depth] = wm;
  st->depth++;
  return wm;
}

static int scratch_alloc(zgc_scratch_state_t *st, uint32_t nwords, zgc_ptr_t *out) {
  if (nwords == 0u)
    return 0;
#ifdef MUTANT_OVERFLOW_ADD_WRAP
  /* Bug: `hp + nwords <= cap` wraps around on large uint32_t nwords! */
  if (st->hp + nwords > st->cap) {
    st->trapped = 1u;
    return 0;
  }
#elif defined(MUTANT_SKIP_BOUNDS_CHECK)
  /* Bug: omits bounds check completely. */
#else
  /* Safe overflow-free check */
  if (nwords > st->cap - st->hp) {
    st->trapped = 1u;
    return 0;
  }
#endif
  uint32_t off = st->hp;
  st->hp = off + nwords;
  out->is_scratch = 1u;
  out->offset = off;
  out->region_depth = st->depth;
  return 1;
}

static int scratch_store_into(zgc_scratch_state_t *st, uint32_t dst_depth, zgc_ptr_t val) {
  if (val.is_scratch && val.region_depth > dst_depth) {
#ifdef MUTANT_UPWARD_STORE_NO_TRAP
    /* Bug: allows storing inner scratch pointer into outer container! */
    return 1;
#else
    st->trapped = 1u;
    return 0;
#endif
  }
  return 1;
}

static int scratch_exit_and_check_ret(zgc_scratch_state_t *st, zgc_ptr_t ret_val) {
  assert(st->depth > 0u);
  uint32_t cur_depth = st->depth;
#ifdef MUTANT_RESTORE_WRONG_FRAME
  uint32_t wm = st->wm_stack[0];
#else
  uint32_t wm = st->wm_stack[cur_depth - 1u];
#endif
  if (ret_val.is_scratch && ret_val.offset >= wm) {
#ifdef MUTANT_ALLOW_RETURN_SCRATCH_PTR
    /* Bug: returns scratch pointer out of lexical frame! */
#else
    st->trapped = 1u;
    st->depth = cur_depth - 1u;
    st->hp = wm;
    return 0;
#endif
  }
  st->depth = cur_depth - 1u;
#ifndef MUTANT_SKIP_WATERMARK_RESET
  st->hp = wm;
#endif
  return 1;
}

int main(void) {
  zgc_scratch_state_t st;
  scratch_init(&st);

  /* Scenario 1: Overflow-safe bounds check on adversarial huge allocation */
  {
    scratch_enter(&st);
    zgc_ptr_t base_p = {0u, 0u, 0u};
    assert(scratch_alloc(&st, 4u, &base_p) == 1);
    assert(st.hp == 4u);
    zgc_ptr_t huge = {0u, 0u, 0u};
    /* 4u + 0xFFFFFFFEu wraps uint32_t to 2u <= 32u if checked with `hp + nwords > cap`! */
    uint32_t ok = (uint32_t)scratch_alloc(&st, 0xFFFFFFFEu, &huge);
    assert(ok == 0u);
    assert(st.hp == 4u);
    assert(st.hp <= st.cap);
    zgc_ptr_t imm = {0u, 0u, 0u};
    scratch_exit_and_check_ret(&st, imm);
    assert(st.hp == 0u);
    st.trapped = 0u;
  }

  /* Scenario 2: Nested frames + loop-iteration watermark reset + escape rejection */
  for (uint32_t iter = 0u; iter < 3u; iter++) {
    scratch_enter(&st);
    zgc_ptr_t outer_vec = {0u, 0u, 0u};
    int ok1 = scratch_alloc(&st, 8u, &outer_vec);
    assert(ok1 == 1);
    assert(st.hp == 8u);

    /* Nested inner frame */
    scratch_enter(&st);
    zgc_ptr_t inner_vec = {0u, 0u, 0u};
    int ok2 = scratch_alloc(&st, 12u, &inner_vec);
    assert(ok2 == 1);
    assert(st.hp == 20u);
    assert(st.hp <= st.cap);

    /* Adversarial upward store from depth 2 -> depth 1 must fail closed */
    int stored = scratch_store_into(&st, 1u, inner_vec);
    assert(stored == 0);
    st.trapped = 0u;

    /* Adversarial return of inner_vec from depth 2 -> depth 1 must fail closed */
    int ret_ok = scratch_exit_and_check_ret(&st, inner_vec);
    assert(ret_ok == 0);
    assert(st.depth == 1u);
    /* Outer frame's 8 words MUST remain intact after inner frame pops! */
    assert(st.hp == 8u);
    st.trapped = 0u;

    /* Clean exit of outer frame returning immediate */
    zgc_ptr_t imm = {0u, 0u, 0u};
    int outer_ok = scratch_exit_and_check_ret(&st, imm);
    assert(outer_ok == 1);
    assert(st.depth == 0u);
    assert(st.hp == 0u);
  }

  /* Scenario 3: Excessive allocation exceeding remaining cap must be rejected */
  {
    scratch_enter(&st);
    zgc_ptr_t p1 = {0u, 0u, 0u};
    assert(scratch_alloc(&st, 24u, &p1) == 1);
    zgc_ptr_t p2 = {0u, 0u, 0u};
    int ok_over = scratch_alloc(&st, 16u, &p2);
    assert(ok_over == 0);
    assert(st.hp <= st.cap);
    zgc_ptr_t imm = {0u, 0u, 0u};
    scratch_exit_and_check_ret(&st, imm);
    assert(st.hp == 0u);
  }

  return 0;
}
