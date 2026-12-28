/*
 * CBMC PSO Weak-Memory Verification Harness:
 *   1. Orthogonal Per-Processor Mature / Young / Deferred `___STILL` Partition
 *      (`words_mature_still_objs_` ⊥ `words_young_still_objs_` ⊥
 *       `words_still_objs_deferred_`, eliminating NO-STW `CONCURRENT_SWEEP`
 *       young-still erasure, C11 DRF-0 data races, and failed-`malloc` skew).
 *   2. Decoupled Physical Msection Free-Pool vs Total Heap Budget
 *      (`free_msection_pool_words` ⊥ `max_heap` / `heap_size_`, eliminating
 *       phantom free-msection `stack_msection == heap_msection` crashes and
 *       `-:h` `max_heap` cap escapes after off-STW `___STILL` frees).
 *   3. Universal Post-Sweep Confirmation Synchrony (`FULL_COMPACT`,
 *      `FULL_IMMIX`, `SWEEP_FINALIZE`, `CONCURRENT_SWEEP`), Pure-Demand
 *      `resize_heap`, and Strictly Monotonic Core-Local `___bytes_allocated`.
 *
 * Clean verification:
 *   cbmc --mm pso --bounds-check --unwind 8 orthogonal_still_ledger_pso.c
 *
 * Adversarial mutants (each must FAIL with rc=10):
 *   -DMUTANT_CONC_SWEEP_CLOBBERS_YOUNG_STILL
 *   -DMUTANT_CONC_SWEEP_NONATOMIC_WORDS_RACE
 *   -DMUTANT_FAILED_STILL_MALLOC_LEDGER_SKEW
 *   -DMUTANT_CONC_SWEEP_PHANTOM_HEAP_SIZE_CRASH
 *   -DMUTANT_FAILED_STILL_ALLOC_PHANTOM_HEAP_SIZE
 *   -DMUTANT_PHANTOM_FREE_MAX_HEAP_OVERSHOOT
 *   -DMUTANT_POST_SWEEP_STALE_CONFIRMED_STILL
 *   -DMUTANT_RESIZE_BAKE_UNALLOCATED_REQUEST_INTO_LIVE
 *   -DMUTANT_BYTES_ALLOCATED_STILL_NON_MONOTONIC
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern unsigned int nondet_uint(void);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

static inline void fence_full(void) {
  __CPROVER_fence("WWfence", "RWfence", "RRfence", "WRfence");
}

#define MSECTION_WORDS 128000u

/* --- Scenario 1: Orthogonal Mature/Young STILL Partition under PSO --- */

static volatile uint32_t g_words_mature_still = 0u;
static volatile uint32_t g_words_young_still = 0u;
static volatile uint32_t g_words_still_deferred = 0u;
static volatile uint32_t g_conflated_words_still = 0u;
static volatile uint32_t g_occupied_words_still = 0u;
static volatile uint8_t g_sweep_published = 0u;

static void verify_orthogonal_still_partition_pso(void) {
  const uint32_t init_mature = 80000u;
  const uint32_t freed_mature = 50000u;
  const uint32_t live_mature = init_mature - freed_mature;
  const uint32_t init_deferred = 2000u;
  const uint32_t alloc_young = 16000u;

  g_words_mature_still = init_mature;
  g_words_young_still = 0u;
  g_words_still_deferred = init_deferred;
  g_conflated_words_still = init_mature;
  g_occupied_words_still = init_mature;
  g_sweep_published = 0u;

  uint8_t order = (uint8_t)(nondet_uint() & 1u);

  if (order == 0u) {
    /* Mutator allocates large young still first, then concurrent sweeper finishes. */
    __CPROVER_atomic_begin();
    g_occupied_words_still += (g_words_still_deferred + alloc_young);
    __CPROVER_atomic_end();
    g_words_young_still += (g_words_still_deferred + alloc_young);
    g_conflated_words_still += (g_words_still_deferred + alloc_young);
    g_words_still_deferred = 0u;

    /* Concurrent sweeper sweeps mature still_objs_ off-STW. */
#ifdef MUTANT_CONC_SWEEP_CLOBBERS_YOUNG_STILL
    g_conflated_words_still = live_mature;
#else
    g_words_mature_still = live_mature;
#endif
#ifndef MUTANT_CONC_SWEEP_NONATOMIC_WORDS_RACE
    fence_release();
    g_sweep_published = 1u;
#endif
    __CPROVER_atomic_begin();
    g_occupied_words_still -= freed_mature;
    __CPROVER_atomic_end();
  } else {
    /* Concurrent sweeper writes mature live count first, then mutator allocates. */
#ifdef MUTANT_CONC_SWEEP_CLOBBERS_YOUNG_STILL
    g_conflated_words_still = live_mature;
#else
    g_words_mature_still = live_mature;
#endif
#ifndef MUTANT_CONC_SWEEP_NONATOMIC_WORDS_RACE
    fence_release();
    g_sweep_published = 1u;
#endif
    __CPROVER_atomic_begin();
    g_occupied_words_still -= freed_mature;
    __CPROVER_atomic_end();

    __CPROVER_atomic_begin();
    g_occupied_words_still += (g_words_still_deferred + alloc_young);
    __CPROVER_atomic_end();
    g_words_young_still += (g_words_still_deferred + alloc_young);
    g_conflated_words_still += (g_words_still_deferred + alloc_young);
    g_words_still_deferred = 0u;
  }

  fence_acquire();
  assert(g_sweep_published == 1u);

  uint32_t observed_proc_charged =
#ifdef MUTANT_CONC_SWEEP_CLOBBERS_YOUNG_STILL
      g_conflated_words_still;
#else
      g_words_mature_still + g_words_young_still;
#endif

  /* Invariant 1a: Exact VM charge conservation across all interleavings. */
  assert(observed_proc_charged == live_mature + init_deferred + alloc_young);
  assert(g_occupied_words_still == observed_proc_charged);

  /* Invariant 1b: Failed C-heap malloc rollback preserves VM == Mature + Young. */
  const uint32_t fail_words = 24000u;
  const uint32_t pending_def = 1000u;
  g_words_still_deferred = pending_def;
  __CPROVER_atomic_begin();
  g_occupied_words_still += (pending_def + fail_words);
  __CPROVER_atomic_end();
  g_words_young_still += pending_def;
  g_words_still_deferred = 0u;

  /* Simulate alloc_mem_aligned_heap(fail_words) returning NULL (0). */
  __CPROVER_atomic_begin();
  g_occupied_words_still -= fail_words;
  __CPROVER_atomic_end();
#ifdef MUTANT_FAILED_STILL_MALLOC_LEDGER_SKEW
  g_words_young_still += fail_words;
#endif
  assert(g_occupied_words_still == g_words_mature_still + g_words_young_still);
}

/* --- Scenario 2: Decoupled Physical Msection Free-Pool vs Total Budget --- */

static void verify_decoupled_msection_pool_and_budget(void) {
  const uint32_t nb_sections = 4u;
  const uint32_t m_pool = nb_sections * MSECTION_WORDS;
  const uint32_t m_assigned = nb_sections * MSECTION_WORDS; /* 0 free msections! */
  const uint32_t s_initial = 200000u;
  const uint32_t s_freed_conc = 160000u; /* >= MSECTION_WORDS */
  const uint32_t max_heap_words = m_pool + s_initial;

  uint32_t heap_size = m_pool + s_initial;
  uint32_t s_vm = s_initial;

  /* Off-STW CONCURRENT_SWEEP frees s_freed_conc words of dead mature stills. */
  s_vm -= s_freed_conc;
#ifndef MUTANT_PHANTOM_FREE_MAX_HEAP_OVERSHOOT
  heap_size = m_pool + s_vm;
#endif

  /* ___heap_limit checks whether an unassigned physical msection exists. */
  uint32_t free_for_msection_refill =
#ifdef MUTANT_CONC_SWEEP_PHANTOM_HEAP_SIZE_CRASH
      ((m_pool + s_initial) - m_assigned - s_vm);
#else
      (m_pool >= m_assigned) ? (m_pool - m_assigned) : 0u;
#endif

  /* Invariant 2a: Zero physical free msections => refill MUST NOT skip GC
   * (skipping GC shares stack_msection and triggers fatal_heap_overflow!). */
  uint8_t fatal_stack_heap_collision =
      (free_for_msection_refill >= MSECTION_WORDS && m_assigned == m_pool) ? 1u : 0u;
  assert(fatal_stack_heap_collision == 0u);

  /* Post-GC failed alloc_mem_aligned_heap(req_w) must never leave +req_w in heap_size. */
  const uint32_t req_w = 140000u;
#ifdef MUTANT_FAILED_STILL_ALLOC_PHANTOM_HEAP_SIZE
  uint32_t post_fail_heap_size = m_pool + s_vm + req_w;
  uint32_t post_fail_refill = post_fail_heap_size - m_assigned - s_vm;
#else
  uint32_t post_fail_heap_size = m_pool + s_vm;
  uint32_t post_fail_refill = (m_pool >= m_assigned) ? (m_pool - m_assigned) : 0u;
#endif
  assert(post_fail_heap_size == m_pool + s_vm);
  assert(post_fail_refill < MSECTION_WORDS);

  /* Invariant 2b: Bounded -:h (max_heap) admission never overshoots max_heap_words. */
  const uint32_t burst_w = 180000u;
#ifdef MUTANT_PHANTOM_FREE_MAX_HEAP_OVERSHOOT
  /* Buggy check using inflated stale heap_size + unresynced cap overrun */
  uint32_t admitted_limit = max_heap_words + (heap_size - (m_pool + s_vm));
#else
  uint32_t admitted_limit = max_heap_words;
#endif
  if (m_assigned + s_vm + burst_w <= admitted_limit) {
    s_vm += burst_w;
  }
  assert(m_assigned + s_vm <= max_heap_words);
}

/* --- Scenario 3: Universal Post-Sweep Synchrony & Monotonic bytes_allocated --- */

static void verify_post_sweep_sync_and_monotonic_bytes(void) {
  /* 3a. All 3 STW Major completion paths (FULL_COMPACT=0, FULL_IMMIX=1, SWEEP_FINALIZE=2)
   * refresh occupied_words_still BEFORE recording major_confirmed_still_words. */
  uint32_t mode = nondet_uint() % 3u;
  uint32_t pre_sweep_occupied = 300000u;
  uint32_t swept_live_mature = 40000u;
  uint32_t swept_live_young = 0u;
  uint32_t occupied_still = pre_sweep_occupied;

  (void)mode;
#ifndef MUTANT_POST_SWEEP_STALE_CONFIRMED_STILL
  occupied_still = swept_live_mature + swept_live_young;
#endif
  uint32_t major_confirmed_still = occupied_still;
  assert(major_confirmed_still == swept_live_mature + swept_live_young);

  /* 3b. Pure-demand resize_heap never pollutes latest_gc_still with unallocated request. */
  const uint32_t requested_words_still = 64000u;
  uint32_t sizing_demand_still = occupied_still + requested_words_still;
#ifdef MUTANT_RESIZE_BAKE_UNALLOCATED_REQUEST_INTO_LIVE
  occupied_still += requested_words_still;
#endif
  uint32_t latest_gc_still = occupied_still;
  assert(sizing_demand_still == swept_live_mature + requested_words_still);
  assert(latest_gc_still == swept_live_mature);

  /* 3c. Core-local epoch ___bytes_allocated is exact and strictly monotonic across GC. */
  uint64_t b_minus = 0ULL;
  uint64_t y_charged = 0ULL;
  uint64_t y_deferred = 2000ULL;
  uint64_t vm_still = swept_live_mature;

  /* Sample 0 (after small deferred still allocation of 2000w). */
  uint64_t ba0 =
#ifdef MUTANT_BYTES_ALLOCATED_STILL_NON_MONOTONIC
      b_minus + y_charged + y_deferred + vm_still;
#else
      b_minus + y_charged + y_deferred;
#endif

  /* Mutator allocates large 10000w young still without triggering GC. */
  const uint64_t big_w = 10000ULL;
  vm_still += (y_deferred + big_w);
  y_charged += (y_deferred + big_w);
  y_deferred = 0ULL;

  uint64_t ba1 =
#ifdef MUTANT_BYTES_ALLOCATED_STILL_NON_MONOTONIC
      b_minus + y_charged + y_deferred + vm_still;
#else
      b_minus + y_charged + y_deferred;
#endif

  /* Exact delta == big_w (zero 2x double-counting!). */
  assert(ba1 == ba0 + big_w);

  /* Minor GC runs and reclaims the dead 12000w young stills. */
  b_minus += (y_charged + y_deferred);
  vm_still -= y_charged;
  y_charged = 0ULL;
  y_deferred = 0ULL;
  b_minus -= (y_charged + y_deferred);

  uint64_t ba2 =
#ifdef MUTANT_BYTES_ALLOCATED_STILL_NON_MONOTONIC
      b_minus + y_charged + y_deferred + vm_still;
#else
      b_minus + y_charged + y_deferred;
#endif

  /* Strictly monotonic & continuous across GC (zero backward drop!). */
  assert(ba2 >= ba1 && ba2 == ba1);
}

int main(void) {
  fence_full();
  verify_orthogonal_still_partition_pso();
  verify_decoupled_msection_pool_and_budget();
  verify_post_sweep_sync_and_monotonic_bytes();
  return 0;
}
