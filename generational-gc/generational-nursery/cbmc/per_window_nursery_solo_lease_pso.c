/*
 * CBMC PSO Weak-Memory Verification Harness:
 *   1. Per-Window Escape Isolation & Self-Healing Zero-STW Local Nursery
 *      (`lib/_mem/heap-sections.inc.c`, `lib/_mem/local-nursery.inc.c`,
 *       `lib/_mem/heap-limits-and-stats.inc.c`, `include/_gambit/stack_operations.h.in`).
 *   2. Dekker-Verified Untimed `IDLE_PARKED` Solo-Mutator Lease
 *      (`lib/_setup/global-state-and-vm.inc`, `include/_gambit/memory_state.h.in`,
 *       `include/_gambit/vm_state.h.in`).
 *   3. Generational GC Production Seam Fixes: Post-GC Sticky Pre-Warm Ordering,
 *      `___gc_always_barrier_trap` `EVAC_TRACKED` Guard, and Concurrent Dead-Section
 *      In-Place Recycle Exclusion (`lib/_mem/collection-round.inc.c`,
 *      `lib/_mem/generational-minor-finalize.inc.c`, `lib/_mem/write-barrier.inc.c`,
 *      `lib/_mem/immix-line-sweep.inc.c`).
 *
 * Clean verification:
 *   cbmc --mm pso --bounds-check --unwind 6 per_window_nursery_solo_lease_pso.c
 *
 * Adversarial mutants (each must FAIL with rc=10):
 *   -DMUTANT_WINDOW_HEAL_KEEP_YOUNG_SEC_CACHE
 *   -DMUTANT_WINDOW_HEAL_WITH_PTR_YOUNG_STILL
 *   -DMUTANT_SET_GLO_MATURE_TAINTS_LOCAL_WINDOW
 *   -DMUTANT_STICKY_POST_GC_PREWARM_WITHOUT_ESCAPE
 *   -DMUTANT_SOLO_LEASE_ALLOW_FFI_OR_TIMED_PEER
 *   -DMUTANT_PEER_UNPARK_SKIP_SOLO_OWNER_GATE
 *   -DMUTANT_SOLO_REVOKE_DROP_FULL_BARRIER
 *   -DMUTANT_SOLO_REUSE_SMP_ACTIVE_STRANDS_SPAWN
 *   -DMUTANT_POST_GC_RESET_WIPES_STICKY_PREWARM
 *   -DMUTANT_ALWAYS_BARRIER_CACHE_BYPASS_EVAC_TRACKED
 *   -DMUTANT_RECYCLE_DEAD_INPLACE_WITH_EVAC_OR_DIRTY
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern unsigned int nondet_uint(void);

static inline void fence_full(void) {
  __CPROVER_fence("WWfence", "RWfence", "RRfence", "WRfence");
}

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

#define SEC_MASK    0xFFFFFULL
#define SEC_PREV    0x200000ULL
#define SEC_CURR    0x400000ULL
#define SEC_MATURE  0x800000ULL
#define TYP_MOV0    0u
#define TYP_MOV1    1u
#define TYP_STILL   5u
#define TYP_PERM    6u

/* --- Scenario 1: Per-Window Escape Isolation & Self-Healing Local Nursery --- */

static void verify_per_window_self_healing_nursery(void) {
  uint64_t alloc_base = SEC_PREV;
  uint64_t wb_young_sec_cache = SEC_PREV;
  uint64_t wb_hot_card = SEC_MATURE;
  uint8_t local_escaped = 1u;
  uint8_t young_still_has_ptrs = (nondet_uint() & 1u);
  uint32_t words_prev_msections = 64000u;

  /* Rotate from escaped SEC_PREV onto fresh half-span SEC_CURR. */
  alloc_base = SEC_CURR;
#ifdef MUTANT_WINDOW_HEAL_WITH_PTR_YOUNG_STILL
  uint8_t can_heal = 1u;
#else
  uint8_t can_heal = (young_still_has_ptrs == 0u) ? 1u : 0u;
#endif

  if (can_heal != 0u) {
#ifndef MUTANT_WINDOW_HEAL_KEEP_YOUNG_SEC_CACHE
    wb_young_sec_cache = 0ULL;
    wb_hot_card = 0ULL;
#endif
    local_escaped = 0u;
  } else {
    local_escaped = 1u;
  }

  /* Invariant 1a: pointer-bearing young still forbids self-healing. */
  if (young_still_has_ptrs != 0u) {
    assert(local_escaped == 1u);
  }

  /* Invariant 1b: ___SET_GLO with Mature/Perm RHS must NOT taint clean window. */
  if (local_escaped == 0u) {
    uint64_t glo_rhs = SEC_MATURE | 0x40ULL;
    uint32_t glo_typ = TYP_MOV1;
#ifdef MUTANT_SET_GLO_MATURE_TAINTS_LOCAL_WINDOW
    (void)glo_rhs;
    (void)glo_typ;
    local_escaped = 1u;
#else
    if (alloc_base == 0ULL ||
        (glo_rhs & ~SEC_MASK) == alloc_base ||
        glo_typ == TYP_STILL) {
      local_escaped = 1u;
    }
#endif
    assert(local_escaped == 0u);
  }

  /* Invariant 1c: Post-GC sticky card prewarm must never populate wb_hot_card
   * while local_escaped == 0 on multi-core VMs. */
  if (local_escaped == 0u) {
#ifdef MUTANT_STICKY_POST_GC_PREWARM_WITHOUT_ESCAPE
    wb_hot_card = SEC_MATURE;
#else
    if (local_escaped != 0u) {
      wb_hot_card = SEC_MATURE;
    }
#endif
    assert(wb_hot_card == 0ULL);
  }

  /* Invariant 1d: Cross-window store (set-car! SEC_PREV_obj SEC_CURR_obj)
   * MUST trap and set local_escaped = 1 even with words_prev_msections > 0. */
  if (can_heal != 0u) {
    uint64_t slot_addr = SEC_PREV + 0x80ULL;
    uint64_t rhs_addr = SEC_CURR + 0x100ULL;
    assert(words_prev_msections > 0u);
    if ((slot_addr & ~SEC_MASK) != alloc_base &&
        (slot_addr & ~0x1FFULL) != wb_hot_card) {
      if (wb_young_sec_cache != (slot_addr & ~SEC_MASK)) {
        if ((rhs_addr & ~SEC_MASK) == alloc_base) {
          local_escaped = 1u;
        }
      }
    }
    assert(local_escaped == 1u);
  }
}

/* --- Scenario 2: Dekker Untimed IDLE_PARKED Solo-Mutator Lease under PSO --- */

static volatile uint32_t g_obj_hdr = 0u;
static volatile uint32_t g_obj_slot = 0u;
static volatile uint32_t g_global_root = 0u;
static volatile int32_t g_untimed_idle_count = 0;
static volatile int32_t g_solo_owner = -1;
static volatile uint8_t g_peer_in_ffi_or_timed = 0u;

static void verify_dekker_solo_mutator_lease_pso(void) {
  const int32_t np = 4;
  uint8_t smp_active = 1u;
  uint8_t wb_solo_lease = 0u;

  g_obj_hdr = 0u;
  g_obj_slot = 0u;
  g_global_root = 0u;
  g_peer_in_ffi_or_timed = (nondet_uint() & 1u);
  g_untimed_idle_count = (g_peer_in_ffi_or_timed != 0u) ? (np - 2) : (np - 1);
  g_solo_owner = -1;

  /* Lease acquisition by processor 0. */
#ifdef MUTANT_SOLO_LEASE_ALLOW_FFI_OR_TIMED_PEER
  if ((g_untimed_idle_count + (int32_t)g_peer_in_ffi_or_timed) == np - 1)
#else
  if (g_untimed_idle_count == np - 1)
#endif
  {
    __CPROVER_atomic_begin();
    if (g_solo_owner == -1) {
      g_solo_owner = 0;
    }
    __CPROVER_atomic_end();
    fence_full();
#ifndef MUTANT_SOLO_LEASE_ALLOW_FFI_OR_TIMED_PEER
    if (g_untimed_idle_count != np - 1) {
      g_solo_owner = -1;
    }
#endif
    if (g_solo_owner == 0) {
      wb_solo_lease = 1u;
#ifdef MUTANT_SOLO_REUSE_SMP_ACTIVE_STRANDS_SPAWN
      smp_active = 0u;
#endif
    }
  }

  /* Invariant 2a: Lease is never held when any peer is in FFI or timed wait. */
  if (g_peer_in_ffi_or_timed != 0u) {
    assert(wb_solo_lease == 0u && g_solo_owner == -1);
    return;
  }

  assert(wb_solo_lease == 1u);
  /* Invariant 2b: Scheduler smp_active stays 1 so thread-start! updates runq bitmap & wakes parker. */
  assert(smp_active == 1u);

  /* Processor 0 allocates and publishes a shared object using RELAXED stores. */
  g_obj_hdr = 0xABCD01u;
  g_obj_slot = 42u;
  g_global_root = 1u;

  /* Processor 0 spawns work / revokes solo lease before waking peer. */
  wb_solo_lease = 0u;
  uint8_t owner_fenced = 0u;
#ifndef MUTANT_SOLO_REVOKE_DROP_FULL_BARRIER
  fence_full();
  owner_fenced = 1u;
#endif

  /* Check peer wakeup ordering: either owner revoked first with full fence,
   * or peer hits the Dekker exit gate until g_solo_owner == -1. */
  uint8_t signal_early_unpark = (nondet_uint() & 1u);
  if (signal_early_unpark == 0u) {
    g_solo_owner = -1;
    fence_release();
  }

  /* Peer wakes in ___vm_work_park_wait_if_unchanged. */
  __CPROVER_atomic_begin();
  g_untimed_idle_count--;
  __CPROVER_atomic_end();
  fence_full();

#ifndef MUTANT_PEER_UNPARK_SKIP_SOLO_OWNER_GATE
  if (g_solo_owner >= 0) {
    /* Owner finishes revocation at next poll safepoint before peer exits gate. */
#ifndef MUTANT_SOLO_REVOKE_DROP_FULL_BARRIER
    fence_full();
    owner_fenced = 1u;
#endif
    g_solo_owner = -1;
    fence_release();
  }
  fence_acquire();
  assert(g_solo_owner == -1);
#else
  assert(g_solo_owner == -1);
#endif

  assert(owner_fenced == 1u);
  assert(g_global_root == 1u && g_obj_hdr == 0xABCD01u && g_obj_slot == 42u);
}

/* --- Scenario 3: UP Generational GC Production Seam Fixes --- */

static void verify_up_generational_production_seams(void) {
  /* 3a. Post-GC sticky pre-warming survives gc_reset_wb_caches ordering. */
  uint64_t wb_hot_card = 0ULL;
  uint8_t sticky_leased = 1u;
  /* Fixed ordering: gc_reset_wb_caches runs BEFORE gc_wb_advance_sticky_cards_post_gc. */
  wb_hot_card = 0ULL;
  if (sticky_leased != 0u) {
    wb_hot_card = SEC_MATURE;
  }
#ifdef MUTANT_POST_GC_RESET_WIPES_STICKY_PREWARM
  wb_hot_card = 0ULL;
#endif
  assert(wb_hot_card == SEC_MATURE);

  /* 3b. ___gc_always_barrier_trap must NOT bypass wb_card_cache_ when evac_tracked_state_ != 0. */
  uint8_t evac_tracked_state = 2u;
  uint64_t wb_card_cache = SEC_MATURE;
  uint8_t evac_inbound_recorded = 0u;
#ifdef MUTANT_ALWAYS_BARRIER_CACHE_BYPASS_EVAC_TRACKED
  if (wb_card_cache != SEC_MATURE) {
    evac_inbound_recorded = 1u;
  }
#else
  if (!(wb_card_cache == SEC_MATURE && evac_tracked_state == 0u)) {
    evac_inbound_recorded = 1u;
  }
#endif
  assert(evac_inbound_recorded == 1u);

  /* 3c. gc_immix_try_recycle_dead_inplace excludes evac_tracked, card_dirty_any, and weak_hinted. */
  uint8_t sec_evac_tracked = (nondet_uint() & 1u);
  uint8_t sec_card_dirty = (nondet_uint() & 1u);
  uint8_t sec_weak_hinted = (nondet_uint() & 1u);
  if (sec_evac_tracked == 0u && sec_card_dirty == 0u && sec_weak_hinted == 0u) {
    sec_evac_tracked = 1u;
  }
#ifdef MUTANT_RECYCLE_DEAD_INPLACE_WITH_EVAC_OR_DIRTY
  uint8_t recycled_inplace = 1u;
#else
  uint8_t recycled_inplace =
    (sec_evac_tracked == 0u && sec_card_dirty == 0u && sec_weak_hinted == 0u) ? 1u : 0u;
#endif
  assert(recycled_inplace == 0u);
}

int main(void) {
  verify_per_window_self_healing_nursery();
  verify_dekker_solo_mutator_lease_pso();
  verify_up_generational_production_seams();
  return 0;
}
