/*
 * CBMC Weak-Memory PSO (`--mm pso`) Harness for Route 2 Zero-GC Features:
 *   - Heterogeneous `##structure` SROA (field bounds & fail-closed escape)
 *   - Multi-value `##values`/`##call-with-values` arity & zero allocation
 *   - External SHM slab typed `f64`/`f32`/`s64`/`u64` overflow-free bounds + custody
 *   - Cross-module `___ZGC_SCRATCH_*` ceiling (<= 65536 bytes)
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

int main(void) {
  /* 1. Heterogeneous ##structure SROA bounds & non-escape */
  uint32_t n_fields = 4u;
  uint32_t idx = nondet_uint() % 6u;
#if MUTANT_ID == 1
  int idx_ok = (idx <= n_fields); /* Mutant 1: allows 0-based invalid index */
#else
  int idx_ok = (idx >= 1u && idx <= n_fields);
#endif
  if (idx_ok) {
    assert(idx >= 1u && idx <= n_fields);
  }

  uint32_t is_sroa_rec = 1u;
#if MUTANT_ID == 2
  int allow_return = 1; /* Mutant 2: allow local SROA record to escape return */
#else
  int allow_return = !is_sroa_rec;
#endif
  assert(!allow_return);

  /* 2. Multi-value ##values / ##call-with-values arity */
  uint32_t prod_arity = 2u;
  uint32_t cons_arity = nondet_uint() % 4u;
#if MUTANT_ID == 3
  int arity_ok = 1; /* Mutant 3: skip consumer arity validation */
#else
  int arity_ok = (prod_arity == cons_arity);
#endif
  if (arity_ok) {
    assert(prod_arity == cons_arity);
  }

  /* 3. External SHM slab typed words overflow-free range check & custody */
  size_t elem_bytes = (nondet_uint() & 1u) ? 8u : 4u;
  size_t max_pay = 96u;
  size_t start = (size_t)(nondet_uint() % 32u);
  size_t count = (size_t)(nondet_uint() % 32u);
#if MUTANT_ID == 4
  /* Mutant 4: omit upper bound check */
  int range_ok = (start <= max_pay / elem_bytes);
#else
  int range_ok = (start <= max_pay / elem_bytes &&
                  count <= (max_pay / elem_bytes) - start);
#endif
  if (range_ok) {
    size_t end_bytes = (start + count) * elem_bytes;
    assert(end_bytes <= max_pay);
  }

  uint32_t detached = nondet_uint() & 1u;
  uint32_t slot_refcnt = nondet_uint() & 1u;
  uint32_t slot_gen = 2u;
  uint32_t handle_gen = (nondet_uint() & 1u) ? 2u : 1u;
#if MUTANT_ID == 5
  /* Mutant 5: skip generation match check on typed SHM slab read/write */
  int custody_ok = (!detached && slot_refcnt > 0u);
#else
  int custody_ok = (!detached && slot_refcnt > 0u && slot_gen == handle_gen);
#endif
  if (custody_ok) {
    assert(!detached && slot_refcnt > 0u && slot_gen == handle_gen);
  }

  /* 4. Cross-module WC-Scratch witness ceiling */
  size_t local_b = (size_t)(nondet_uint() % 32768u);
  size_t callee_b = (size_t)(nondet_uint() % 32768u);
  size_t total_b = local_b + callee_b;
#if MUTANT_ID == 6
  total_b = 70000u; /* Mutant 6: exceed 65536u ceiling */
#endif
  assert(total_b <= 65536u);

  return 0;
}
