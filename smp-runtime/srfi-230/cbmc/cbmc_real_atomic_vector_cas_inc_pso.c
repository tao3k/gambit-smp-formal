/*
 * Direct CBMC PSO weak-memory verification of:
 *   1. Safe `vector-inc!` atomic CAS fixnum-tag validation (`lib/gambit/vector/vector.scm`)
 *      under concurrent SMP `vector-set!` pointer replacement (`gsc/_prims/expanders-chars-and-vectors.scm`).
 *   2. Unified `___gc_slot_cas_barrier` (`include/_gambit/runtime_mem_setup_exports.h.in`)
 *      enforcing Selective Immix Evacuation inbound recording (`evac_tracked_state_`),
 *      Yuasa SATB deletion shading, and Zero-GC Enclave isolation (`zero_gc_region_active_`).
 *   3. `___VECTORINC` / safe `vector-inc!` Zero-GC Enclave isolation trap.
 *
 * Adversarial Mutants (all 4 MUST be killed with rc=10 under `cbmc --mm pso`):
 *   -DMUTANT_SAFE_INC_TOCTOU       : models `modern-c` check-then-fetch-add TOCTOU race
 *   -DMUTANT_CAS_DROP_EVAC_TRACKED : models skipping `vt == ___MOVABLE1` in `___gc_slot_cas_barrier`
 *   -DMUTANT_CAS_BYPASS_ENCLAVE    : models `___gc_slot_cas_barrier` bypassing enclave trap
 *   -DMUTANT_INC_BYPASS_ENCLAVE    : models `vector-inc!` / `___VECTORINC` bypassing enclave trap
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>

extern int nondet_int(void);

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef ___WORD ___SCMOBJ;

enum {
  TAG_MASK         = 3,
  TAG_FIXNUM       = 0,
  TAG_SUBTYPED     = 1,
  FIXNUM_SHIFT     = 2,
  OBJ_TYPE_MOV0    = 0,
  OBJ_TYPE_MOV1    = 1,
  OBJ_TYPE_STILL   = 2,
  HEAP_PTR_SYM_ID  = 17,
  HEAP_PTR_EVAC_ID = 29,
  ENCLAVE_OBJ_ID   = 41,
  INITIAL_FIXNUM   = 10,
  DELTA_FIXNUM     = 1
};

#define MAKE_FIXNUM(n)     ((___SCMOBJ)(((intptr_t)(n)) << FIXNUM_SHIFT))
#define IS_FIXNUM(x)       ((((___UWORD)(x)) & TAG_MASK) == TAG_FIXNUM)
#define IS_MEM_ALLOC(x)    ((((___UWORD)(x)) & TAG_MASK) == TAG_SUBTYPED)
#define MAKE_PTR(id)       ((___SCMOBJ)((((intptr_t)(id)) << FIXNUM_SHIFT) | TAG_SUBTYPED))

static volatile ___WORD g_vec_slot;
static int g_slot_owner_type;
static int g_val_type_evac;
static int g_evac_tracked_state;
static int g_evac_inbound_recorded;
static int g_satb_active;
static int g_satb_shaded_old;
static int g_zero_gc_enclave_active;
static int g_enclave_trap_fired;

static ___WORD atomic_load_relaxed(volatile ___WORD *p) {
  ___WORD v;
  __CPROVER_atomic_begin();
  v = *p;
  __CPROVER_atomic_end();
  return v;
}

static void atomic_store_release(volatile ___WORD *p, ___WORD v) {
  __CPROVER_atomic_begin();
  *p = v;
  __CPROVER_atomic_end();
}

static ___WORD atomic_cas_word(volatile ___WORD *p, ___WORD expected, ___WORD desired) {
  ___WORD prev;
  __CPROVER_atomic_begin();
  prev = *p;
  if (prev == expected) {
    *p = desired;
  }
  __CPROVER_atomic_end();
  return prev;
}

static ___WORD atomic_fetch_add_word(volatile ___WORD *p, ___WORD delta) {
  ___WORD prev;
  __CPROVER_atomic_begin();
  prev = *p;
  *p = (___WORD)((___UWORD)prev + (___UWORD)delta);
  __CPROVER_atomic_end();
  return prev;
}

/*
 * Models `lib/gambit/vector/vector.scm` safe `vector-inc!` CAS loop
 * vs `MUTANT_SAFE_INC_TOCTOU` (check-then-fetch-add) and `MUTANT_INC_BYPASS_ENCLAVE`.
 */
static int safe_vector_inc_op(volatile ___WORD *slot_ptr, ___SCMOBJ delta, int in_enclave, int slot_external) {
#ifndef MUTANT_INC_BYPASS_ENCLAVE
  if (in_enclave && slot_external) {
    g_enclave_trap_fired = 1;
    return 0;
  }
#endif

#ifdef MUTANT_SAFE_INC_TOCTOU
  /* Reproduces modern-c cdd6d9e8: checks fixnum tag, then runs unconditional fetch-add. */
  ___WORD observed = atomic_load_relaxed(slot_ptr);
  if (!IS_FIXNUM(observed)) {
    return 0;
  }
  /* Preemption point before fetch-add allows concurrent pointer store -> tag corruption! */
  (void)atomic_fetch_add_word(slot_ptr, delta);
  return 1;
#else
  /* Hardened: atomic CAS loop re-validates fixnum tag at the exact RMW commit point. */
  ___WORD old = atomic_load_relaxed(slot_ptr);
  for (int attempt = 0; attempt < 2; attempt++) {
    if (!IS_FIXNUM(old)) {
      return 0;
    }
    ___WORD next = (___WORD)((___UWORD)old + (___UWORD)delta);
    ___WORD prev = atomic_cas_word(slot_ptr, old, next);
    if (prev == old) {
      return 1;
    }
    old = prev;
  }
  return 0;
#endif
}

/*
 * Models `___gc_slot_cas_barrier` (`include/_gambit/runtime_mem_setup_exports.h.in`).
 */
static ___SCMOBJ unified_slot_cas_barrier(
    volatile ___WORD *slot_ptr,
    ___SCMOBJ new_val,
    ___SCMOBJ old_val,
    int owner_type,
    int val_type,
    int in_enclave,
    int slot_external) {
#ifndef MUTANT_CAS_BYPASS_ENCLAVE
  if (in_enclave && slot_external) {
    g_enclave_trap_fired = 1;
    return old_val;
  }
#endif

  if (g_satb_active && IS_MEM_ALLOC(old_val)) {
    g_satb_shaded_old = 1;
  }

  if (IS_MEM_ALLOC(new_val)) {
    if (owner_type == OBJ_TYPE_MOV1 || owner_type == OBJ_TYPE_STILL) {
#ifdef MUTANT_CAS_DROP_EVAC_TRACKED
      /* Reproduces the real bug: ignores vt == OBJ_TYPE_MOV1 when evac_tracked is active. */
      if (val_type == OBJ_TYPE_MOV0) {
        g_evac_inbound_recorded = 1;
      }
#else
      if (val_type == OBJ_TYPE_MOV0 ||
          (val_type == OBJ_TYPE_MOV1 && g_evac_tracked_state != 0)) {
        g_evac_inbound_recorded = 1;
      }
#endif
    }
  }

  return atomic_cas_word(slot_ptr, old_val, new_val);
}

/* Scenario 1: Concurrent flipper storing heap pointer vs safe `vector-inc!`. */
static void thread_flipper(void) {
  atomic_store_release(&g_vec_slot, MAKE_PTR(HEAP_PTR_SYM_ID));
}

static void verify_safe_vector_inc_concurrent_flip(void) {
  g_vec_slot = MAKE_FIXNUM(INITIAL_FIXNUM);
  g_enclave_trap_fired = 0;

__CPROVER_ASYNC_1:
  thread_flipper();

  (void)safe_vector_inc_op(&g_vec_slot, MAKE_FIXNUM(DELTA_FIXNUM), 0, 0);

  /* Post-condition: slot must be either a valid fixnum or the exact uncorrupted pointer. */
  ___WORD final_val = atomic_load_relaxed(&g_vec_slot);
  assert(IS_FIXNUM(final_val) || final_val == MAKE_PTR(HEAP_PTR_SYM_ID));
}

/* Scenario 2: `___gc_slot_cas_barrier` under Selective Immix Evacuation (`evac_tracked_state_`). */
static void verify_cas_barrier_evac_tracked_inbound(void) {
  g_vec_slot = MAKE_FIXNUM(INITIAL_FIXNUM);
  g_slot_owner_type = OBJ_TYPE_MOV1;
  g_val_type_evac = OBJ_TYPE_MOV1;
  g_evac_tracked_state = 1;
  g_evac_inbound_recorded = 0;
  g_satb_active = 1;
  g_satb_shaded_old = 0;

  ___SCMOBJ evac_ptr = MAKE_PTR(HEAP_PTR_EVAC_ID);
  ___SCMOBJ prev = unified_slot_cas_barrier(
      &g_vec_slot, evac_ptr, MAKE_FIXNUM(INITIAL_FIXNUM),
      g_slot_owner_type, g_val_type_evac, 0, 0);

  if (prev == MAKE_FIXNUM(INITIAL_FIXNUM)) {
    /* If CAS published a mature pointer from an evacuated block, inbound MUST be recorded. */
    assert(g_evac_inbound_recorded == 1);
  }
}

/* Scenario 3: Zero-GC Enclave isolation on external heap `vector-cas!` & `vector-inc!`. */
static void verify_enclave_isolation_cas_and_inc(void) {
  /* 3a. External vector-cas! with enclave-allocated pointer must trap before mutating slot. */
  g_vec_slot = MAKE_FIXNUM(INITIAL_FIXNUM);
  g_zero_gc_enclave_active = 1;
  g_enclave_trap_fired = 0;

  (void)unified_slot_cas_barrier(
      &g_vec_slot, MAKE_PTR(ENCLAVE_OBJ_ID), MAKE_FIXNUM(INITIAL_FIXNUM),
      OBJ_TYPE_MOV1, OBJ_TYPE_MOV0, g_zero_gc_enclave_active, 1);

  assert(g_enclave_trap_fired == 1);
  assert(atomic_load_relaxed(&g_vec_slot) == MAKE_FIXNUM(INITIAL_FIXNUM));

  /* 3b. External vector-inc! inside enclave must trap before mutating external slot. */
  g_vec_slot = MAKE_FIXNUM(INITIAL_FIXNUM);
  g_enclave_trap_fired = 0;

  (void)safe_vector_inc_op(&g_vec_slot, MAKE_FIXNUM(DELTA_FIXNUM), g_zero_gc_enclave_active, 1);

  assert(g_enclave_trap_fired == 1);
  assert(atomic_load_relaxed(&g_vec_slot) == MAKE_FIXNUM(INITIAL_FIXNUM));
}

int main(void) {
  int choice = nondet_int();
  if (choice == 0) {
    verify_safe_vector_inc_concurrent_flip();
  } else if (choice == 1) {
    verify_cas_barrier_evac_tracked_inbound();
  } else {
    verify_enclave_isolation_cas_and_inc();
  }
  return 0;
}
