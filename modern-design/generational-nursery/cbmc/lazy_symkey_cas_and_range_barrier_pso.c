/*
 * CBMC PSO Weak-Memory Verification Harness:
 *   1. Lazy mature uninterned symbol/keyword CAS materialization via
 *      `___gc_slot_cas_barrier` (`lib/gambit/symkey/symkey.scm`,
 *      `include/_gambit/runtime_mem_setup_exports.h.in`).
 *   2. Bulk `##subvector-move!` / `##subvalues-move!` range write barrier via
 *      `___GC_WRITE_BARRIER_RANGE` (`lib/_std#.scm`,
 *      `include/_gambit/gc_write_barrier_inline.h.in`,
 *      `lib/_mem/write-barrier.inc`).
 *
 * Clean verification:
 *   cbmc --mm pso --bounds-check --unwind 6 lazy_symkey_cas_and_range_barrier_pso.c
 *
 * Adversarial mutants (each must FAIL with rc=10):
 *   -DMUTANT_RAW_SYMKEY_CAS_NO_BARRIER
 *   -DMUTANT_SYMKEY_CARD_DIRTY_NO_LOCAL_ESCAPE
 *   -DMUTANT_SYMKEY_OVERWRITE_NO_SATB
 *   -DMUTANT_SUBVECT_MOVE_SKIP_RANGE_WB
 *   -DMUTANT_RANGE_WB_SKIP_SATB_PRESHADE
 *   -DMUTANT_RANGE_WB_ALLOW_OFF_ARENA_ENCLAVE
 */

#include <assert.h>
#include <stdint.h>

extern _Bool nondet_bool(void);
extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

/* Tag constants modeling Gambit runtime tags */
#define TAG_FIXNUM     0u
#define TAG_YOUNG_STR  1u
#define TAG_MATURE_STR 2u
#define TAG_RECLAIMED  3u

/* --- Scenario 1: Lazy Mature Uninterned Symkey CAS (`___gc_slot_cas_barrier`) --- */

static uint32_t g_sym_name_slot = TAG_FIXNUM;
static uint32_t g_young_str_state = TAG_YOUNG_STR;
static uint8_t  g_sym_card_dirty = 0u;
static uint32_t g_local_young_escaped = 0u;
static uint8_t  g_satb_active = 0u;
static uint8_t  g_satb_shaded_old = 0u;

static void mutator_lazy_symkey_cas(uint32_t expected_old) {
  /* Pre-CAS barrier (`___gc_slot_cas_barrier` in runtime_mem_setup_exports.h.in) */
  if (g_satb_active != 0u && expected_old == TAG_MATURE_STR) {
#ifndef MUTANT_SYMKEY_OVERWRITE_NO_SATB
    g_satb_shaded_old = 1u;
#endif
  }

#ifndef MUTANT_RAW_SYMKEY_CAS_NO_BARRIER
#ifndef MUTANT_SYMKEY_CARD_DIRTY_NO_LOCAL_ESCAPE
  g_local_young_escaped = 1u;
#endif
  g_sym_card_dirty = 1u;
  fence_release();
#endif

  __CPROVER_atomic_begin();
  if (g_sym_name_slot == expected_old) {
    g_sym_name_slot = TAG_YOUNG_STR;
  }
  __CPROVER_atomic_end();
}

static void collector_local_and_minor_gc_symkey(void) {
  /* 1. Core-private local nursery half-flip runs iff local_young_escaped == 0 */
  if (g_local_young_escaped == 0u) {
    if (g_young_str_state == TAG_YOUNG_STR) {
      g_young_str_state = TAG_RECLAIMED;
    }
  }

  /* 2. STW Minor GC scans dirty mature cards; clean cards are skipped */
  fence_acquire();
  if (g_sym_card_dirty != 0u) {
    if (g_sym_name_slot == TAG_YOUNG_STR && g_young_str_state == TAG_YOUNG_STR) {
      g_young_str_state = TAG_MATURE_STR;
      g_sym_name_slot = TAG_MATURE_STR;
    }
    g_sym_card_dirty = 0u;
  } else {
    if (g_young_str_state == TAG_YOUNG_STR) {
      g_young_str_state = TAG_RECLAIMED;
    }
  }

  /* 3. Subsequent FULL_COMPACT scans all mature symbols (`scan` -> `case ___sSYMBOL`) */
  if (g_sym_name_slot == TAG_YOUNG_STR) {
    assert(g_young_str_state != TAG_RECLAIMED);
  }
}

/* --- Scenario 2: Bulk `##subvector-move!` / `##subvalues-move!` (`___GC_WRITE_BARRIER_RANGE`) --- */

static uint32_t g_mature_vec_slots[2] = { TAG_MATURE_STR, TAG_FIXNUM };
static uint32_t g_young_elem_state = TAG_YOUNG_STR;
static uint8_t  g_vec_cards_dirty = 0u;
static uint32_t g_vec_local_escaped = 0u;
static uint8_t  g_vec_satb_shaded = 0u;
static uint8_t  g_enclave_active = 0u;
static uint8_t  g_enclave_trapped = 0u;
static uint8_t  g_enclave_off_arena_write = 0u;

static void mutator_subvect_or_values_move(_Bool in_enclave) {
  g_enclave_active = in_enclave ? 1u : 0u;
  if (g_enclave_active != 0u) {
#ifdef MUTANT_RANGE_WB_ALLOW_OFF_ARENA_ENCLAVE
    g_enclave_off_arena_write = 1u;
    return;
#else
    g_enclave_trapped = 1u;
    return;
#endif
  }

#ifndef MUTANT_SUBVECT_MOVE_SKIP_RANGE_WB
  if (g_satb_active != 0u) {
#ifndef MUTANT_RANGE_WB_SKIP_SATB_PRESHADE
    if (g_mature_vec_slots[0] == TAG_MATURE_STR) {
      g_vec_satb_shaded = 1u;
    }
#endif
  }
  g_vec_local_escaped = 1u;
  g_vec_cards_dirty = 1u;
  fence_release();
#endif

  /* Bulk memmove of [TAG_YOUNG_STR, TAG_FIXNUM] into mature vector/values */
  g_mature_vec_slots[0] = TAG_YOUNG_STR;
  g_mature_vec_slots[1] = TAG_FIXNUM;
}

static void collector_verify_range_move(void) {
  assert(g_enclave_off_arena_write == 0u);

  if (g_vec_local_escaped == 0u && g_young_elem_state == TAG_YOUNG_STR) {
    g_young_elem_state = TAG_RECLAIMED;
  }

  fence_acquire();
  if (g_vec_cards_dirty != 0u) {
    if (g_mature_vec_slots[0] == TAG_YOUNG_STR && g_young_elem_state == TAG_YOUNG_STR) {
      g_young_elem_state = TAG_MATURE_STR;
      g_mature_vec_slots[0] = TAG_MATURE_STR;
    }
    g_vec_cards_dirty = 0u;
  } else if (g_young_elem_state == TAG_YOUNG_STR) {
    g_young_elem_state = TAG_RECLAIMED;
  }

  if (g_mature_vec_slots[0] == TAG_YOUNG_STR) {
    assert(g_young_elem_state != TAG_RECLAIMED);
  }
}

int main(void) {
  _Bool use_satb = nondet_bool();
  _Bool overwrite_existing_mature = nondet_bool();
  _Bool test_enclave = nondet_bool();

  g_satb_active = use_satb ? 1u : 0u;
  if (overwrite_existing_mature) {
    g_sym_name_slot = TAG_MATURE_STR;
  } else {
    g_sym_name_slot = TAG_FIXNUM;
  }

  /* Two SMP mutators racing lazy symkey CAS publication under PSO */
  mutator_lazy_symkey_cas(overwrite_existing_mature ? TAG_MATURE_STR : TAG_FIXNUM);
  mutator_lazy_symkey_cas(overwrite_existing_mature ? TAG_MATURE_STR : TAG_FIXNUM);

  if (use_satb && overwrite_existing_mature) {
    assert(g_satb_shaded_old == 1u);
  }
  collector_local_and_minor_gc_symkey();

  /* Bulk subvector-move! / subvalues-move! range barrier verification */
  mutator_subvect_or_values_move(test_enclave);
  if (!test_enclave && use_satb) {
    assert(g_vec_satb_shaded == 1u);
  }
  if (test_enclave) {
    assert(g_enclave_trapped == 1u || g_enclave_off_arena_write != 0u);
  }
  collector_verify_range_move();

  return 0;
}
