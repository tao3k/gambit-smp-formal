/*
 * CBMC PSO Weak-Memory Verification Harness:
 *   Mature-RHS Write-Barrier Short-Circuiting, Un-Escaped Private Nursery
 *   Relaxed Stores, Work-Proportional `IDLE_PARKED` STW Enlistment, Decoupled
 *   Nursery Floor (`-:nSIZE` / `-:mSIZE`), and Single-Waiter Local L1 Handoff
 *   (`include/_gambit/memory_state.h.in`,
 *    `include/_gambit/gc_write_barrier_inline.h.in`,
 *    `lib/_mem/hint-tables.inc.c`,
 *    `lib/_mem/gc-bounded-budget.inc.c`,
 *    `lib/_mem/gc-policy-controller.inc.c`,
 *    `lib/_setup/interrupts-and-sync.inc`,
 *    `lib/_thread/smp-time-and-queues.scm`).
 *
 * Clean verification:
 *   cbmc --mm pso --bounds-check --unwind 6 mature_rhs_enlist_handoff_pso.c
 *
 * Adversarial mutants (each must FAIL with rc=10):
 *   -DMUTANT_ELIDE_MATURE_RHS_WHEN_SATB
 *   -DMUTANT_ELIDE_MATURE_RHS_WHEN_EVAC_TRACKED
 *   -DMUTANT_ZERO_ALLOC_BASE_NO_TOP_SENTINEL
 *   -DMUTANT_RELAXED_STORE_AFTER_NURSERY_ESCAPE
 *   -DMUTANT_ENLIST_ON_TOTAL_DORMANT_HEAP
 *   -DMUTANT_ENLIST_FFI_OR_ZEROGC_CORE
 *   -DMUTANT_MIN_HEAP_EXPLICIT_ZEROES_NURSERY
 *   -DMUTANT_EAGER_WAKE_ZERO_TO_ONE_HANDOFF
 *   -DMUTANT_DROP_SAFEPOINT_UNNOTIFIED_FLUSH
 *   -DMUTANT_DOUBLE_WAKE_FUTEX_AND_PIPE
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

#define ALIGN_MASK 0xFFFFFULL
#define TOP_MASK   (~ALIGN_MASK)
#define TYP_MOVABLE0 0u
#define TYP_MOVABLE1 1u
#define TYP_STILL    5u
#define TYP_PERM     6u

/* --- Scenario 1: Unified wb_fast_base_ Bijection & Mature-RHS Elision --- */

static uint64_t compute_wb_fast_base(uint8_t satb_active,
                                     uint8_t evac_tracked,
                                     uint8_t tier_silent,
                                     uint64_t alloc_base,
                                     uint8_t smp_active) {
  uint64_t smp = smp_active ? 1ULL : 0ULL;
#ifdef MUTANT_ELIDE_MATURE_RHS_WHEN_EVAC_TRACKED
  if (satb_active != 0u)
    return smp;
#else
  if (satb_active != 0u || evac_tracked != 0u)
    return smp;
#endif
  if (tier_silent != 0u)
    return (~1ULL) | smp;
  {
#ifdef MUTANT_ZERO_ALLOC_BASE_NO_TOP_SENTINEL
    uint64_t eff_base = alloc_base;
#else
    uint64_t eff_base = (alloc_base != 0ULL) ? alloc_base : TOP_MASK;
#endif
    return eff_base | smp;
  }
}

static void verify_wb_fast_base_and_mature_rhs_elision(void) {
  uint8_t smp = (nondet_uint() & 1u);
  uint8_t satb = (nondet_uint() & 1u);
  uint8_t evac = (nondet_uint() & 1u);
  uint8_t silent = (satb || evac) ? 0u : (nondet_uint() & 1u);
  uint64_t alloc_base = (nondet_uint() & 1u) ? 0x1000000ULL : 0ULL;

  uint64_t fb = compute_wb_fast_base(satb, evac, silent, alloc_base, smp);

  /* Exact bijection: fb <= 1u iff (satb || evac), even when alloc_base == 0 */
  if (satb || evac)
    assert(fb <= 1ULL);
  else
    assert(fb > 1ULL);

  /* Mature-to-Mature store (`vtyp == TYP_MOVABLE1`) into clean mature card */
  {
    uint32_t vtyp = TYP_MOVABLE1;
    uint8_t satb_logged = 0u;
    uint8_t evac_inbound_logged = 0u;
    uint8_t false_dirty_card = 0u;
    uint8_t took_cold_trap = 0u;

#ifdef MUTANT_ELIDE_MATURE_RHS_WHEN_SATB
    uint8_t can_elide = (vtyp == TYP_MOVABLE1 || vtyp == TYP_PERM);
#else
    uint8_t can_elide = (fb > 1ULL) && (vtyp == TYP_MOVABLE1 || vtyp == TYP_PERM);
#endif

    if (!can_elide) {
      took_cold_trap = 1u;
      if (satb)
        satb_logged = 1u;
      if (evac)
        evac_inbound_logged = 1u;
    }

    if (satb)
      assert(satb_logged == 1u);
    if (evac)
      assert(evac_inbound_logged == 1u);
    if (!satb && !evac) {
      assert(took_cold_trap == 0u);
      assert(false_dirty_card == 0u);
    }
  }
}

/* --- Scenario 2: PSO Concurrent Private-Nursery Relaxed vs Post-Escape Release Store --- */

static uint32_t g_young_hdr;
static uint32_t g_young_car;
static uint32_t g_young_cdr;
static uint32_t g_shared_mature_slot;
static uint8_t g_local_young_escaped;

static void pso_mutator_writer(void) {
  /* Allocate and mutate in un-escaped private nursery (relaxed stores safe!) */
  g_young_hdr = 0xABCD0001u;
  g_young_car = 42u;
  g_young_cdr = 7u;

  /* Escape publication to off-nursery mature slot: sets escaped=1 + RELEASE store */
  g_local_young_escaped = 1u;
  fence_release();
  g_shared_mature_slot = 1u;

  /* Post-escape mutation inside active nursery: MUST use RELEASE store because
   * g_local_young_escaped == 1 allows peer threads to reach this young object! */
  g_young_hdr = 0xABCD0002u;
#ifndef MUTANT_RELAXED_STORE_AFTER_NURSERY_ESCAPE
  fence_release();
#endif
  g_young_cdr = 99u;
}

static void pso_sibling_reader(void) {
  uint32_t pub = g_shared_mature_slot;
  if (pub == 1u) {
    fence_acquire();
    assert(g_young_car == 42u);
    uint32_t cdr = g_young_cdr;
    fence_acquire();
    if (cdr == 99u)
      assert(g_young_hdr == 0xABCD0002u);
    else
      assert(g_young_hdr == 0xABCD0001u || g_young_hdr == 0xABCD0002u);
  }
}

static void verify_pso_private_nursery_publication(void) {
  g_young_hdr = 0u;
  g_young_car = 0u;
  g_young_cdr = 0u;
  g_shared_mature_slot = 0u;
  g_local_young_escaped = 0u;

__CPROVER_ASYNC_1:
  pso_mutator_writer();

  pso_sibling_reader();
}

/* --- Scenario 3: Work-Proportional IDLE_PARKED Enlistment & Decoupled Nursery Floor --- */

static void verify_enlistment_and_nursery_floor(void) {
  uint32_t l2_secs = 4u;
  uint32_t dormant_clean_mature_secs = 120u;
  uint32_t young_secs = 1u;
  uint32_t dirty_secs = 1u;
  uint32_t active_mutators = 1u;
  uint32_t idle_parked = 2u;
  uint32_t ffi_or_zerogc_parked = 1u;

#ifdef MUTANT_ENLIST_ON_TOTAL_DORMANT_HEAP
  uint32_t work_secs = dormant_clean_mature_secs + young_secs;
#else
  uint32_t work_secs = young_secs + dirty_secs;
#endif

  uint32_t desired = work_secs / (2u * l2_secs);
  uint32_t enlist = (desired > active_mutators) ? (desired - active_mutators) : 0u;
#ifdef MUTANT_ENLIST_FFI_OR_ZEROGC_CORE
  uint32_t avail = idle_parked + ffi_or_zerogc_parked;
#else
  uint32_t avail = idle_parked;
  (void)ffi_or_zerogc_parked;
#endif
  if (enlist > avail)
    enlist = avail;

  /* 1 young + 1 dirty section on a 120-section clean Mature heap MUST NOT wake idle cores */
  assert(enlist == 0u);
  assert(enlist <= idle_parked);

  /* Large 32-section Full Immix work MUST enlist both available IDLE_PARKED cores (never FFI/ZeroGC) */
  {
    uint32_t full_work = 32u;
    uint32_t full_desired = full_work / (2u * l2_secs); /* 4 */
    uint32_t full_enlist = (full_desired > active_mutators) ? (full_desired - active_mutators) : 0u;
    if (full_enlist > avail)
      full_enlist = avail;
    assert(full_enlist == idle_parked);
  }

  /* Decoupled nursery floor under explicit `-:m128M` (`min_heap_explicit == 1`) */
  {
    uint8_t min_heap_explicit = 1u;
    uint32_t retained_secs = 126u;
    uint32_t explicit_nursery_secs = 8u;
#ifdef MUTANT_MIN_HEAP_EXPLICIT_ZEROES_NURSERY
    uint32_t runway = min_heap_explicit ? 0u : l2_secs;
#else
    uint32_t auto_runway = (retained_secs >= l2_secs) ? l2_secs : 0u;
    uint32_t runway = (explicit_nursery_secs > auto_runway) ? explicit_nursery_secs : auto_runway;
    (void)min_heap_explicit;
#endif
    assert(runway >= 8u);
  }
}

/* --- Scenario 4: Single-Waiter Local L1 Handoff & Safepoint Anti-Starvation --- */

static void verify_single_waiter_local_handoff(void) {
  uint32_t runq_depth = 0u;
  uint8_t unnotified = 0u;
  uint32_t futex_waiters = 2u;
  uint32_t deq_idle = 1u;
  uint32_t kernel_wakes = 0u;

  /* Step A: 0 -> 1 single-waiter signal followed by immediate local consume (ping-pong) */
  if (runq_depth == 0u) {
    runq_depth = 1u;
#ifdef MUTANT_EAGER_WAKE_ZERO_TO_ONE_HANDOFF
    kernel_wakes += 1u;
#else
    unnotified = 1u;
#endif
  }
  /* Sender blocks immediately in thread-receive and consumes local waiter in L1 */
  runq_depth = 0u;
  unnotified = 0u;
  assert(kernel_wakes == 0u);

  /* Step B: 0 -> 1 single-waiter signal followed by sender continuing CPU work -> safepoint flush */
  runq_depth = 1u;
  unnotified = 1u;
#ifndef MUTANT_DROP_SAFEPOINT_UNNOTIFIED_FLUSH
  if (unnotified && runq_depth > 0u) {
    unnotified = 0u;
#ifdef MUTANT_DOUBLE_WAKE_FUTEX_AND_PIPE
    if (futex_waiters > 0u) kernel_wakes += 1u;
    if (deq_idle > 0u) kernel_wakes += 1u;
#else
    if (futex_waiters > 0u)
      kernel_wakes += 1u;
    else if (deq_idle > 0u)
      kernel_wakes += 1u;
#endif
  }
#endif
  /* Exactly ONE idle worker notified (no starvation AND no double futex+pipe wake) */
  assert(kernel_wakes == 1u);
}

int main(void) {
  verify_wb_fast_base_and_mature_rhs_elision();
  verify_pso_private_nursery_publication();
  verify_enlistment_and_nursery_floor();
  verify_single_waiter_local_handoff();
  return 0;
}
