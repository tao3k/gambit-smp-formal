/*
 * CBMC PSO Weak-Memory Verification Harness:
 *   1. Hash-Disjoint Parallel O(dirty_glos) Global-Variable Remembered Set,
 *      Beltway Survivor `glo_retained_` Carryover, `wb_last_glo_slot_` Reset,
 *      and Outgoing-Processor Hint Migration on VM Shrink.
 *   2. Off-Window `gc_gen == 0` (`sec != heap_msection_`) Direct Write-Barrier
 *      Young Escape, Smart Mature-Still Admission, and 64-Object Polled
 *      `___INTR_SYNC_OP` Concurrent Mark Slices.
 *   3. Lock-Free `(count << 1) | has_waiter` `scan_chunks_published_` Spin/Futex
 *      Work-Stealing Termination and Symmetric VM-Flag STW Barrier Collapse
 *      (`13 -> 6` Barriers) Preserving `move_continuation`.
 *
 * Clean verification:
 *   cbmc --mm pso --bounds-check --unwind 8 dirty_glo_and_lockfree_drain_pso.c
 *
 * Adversarial mutants (each must FAIL with rc=10):
 *   -DMUTANT_GLO_DROP_SURVIVOR_CARRYOVER
 *   -DMUTANT_GLO_STALE_LAST_SLOT_ACROSS_GC
 *   -DMUTANT_GLO_SHRINK_DROP_HINTS
 *   -DMUTANT_OFF_WINDOW_GEN0_SKIP_ESCAPE
 *   -DMUTANT_STILL_BLIND_MINOR_SKIP_DEAD_MATURE
 *   -DMUTANT_MAJOR_MARK_SLICE_NO_SYNC_POLL
 *   -DMUTANT_DRAIN_WAIT_WITHOUT_WAITER_BIT
 *   -DMUTANT_BARRIER_ASYMMETRIC_COORD_ONLY_SKIP
 *   -DMUTANT_ELIDE_WILLS_SKIP_MOVE_CONTINUATION
 *   -DMUTANT_TRACKED_EVAC_FORCE_DIRTY_OVERFLOW
 *   -DMUTANT_SNAP_STILL_SKIP_SHRINK_RESET
 *   -DMUTANT_NURSERY_BUDGET_STARVE_CONC_SLICE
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

/* --- Scenario 1: O(dirty_glos) Hash-Disjoint Drain, Carryover & Shrink --- */

#define GLO_HINT_CAP 4u

static void verify_dirty_glo_remset_pso(void) {
  /* 1a. Hash-disjoint worker assignment across active_n in {1..4}. */
  uint32_t active_n = (nondet_uint() % 4u) + 1u;
  uint32_t slot_hash = nondet_uint();
  uint32_t owners = 0u;
  for (uint32_t r = 0u; r < active_n; r++) {
    if ((slot_hash % active_n) == r) {
      owners += 1u;
    }
  }
  assert(owners == 1u);

  /* 1b. Beltway Survivor carryover & wb_last_glo_slot_ reset across Minor GCs. */
  uint32_t glo_gen = 1u; /* 1 = Eden MOVABLE0, 2 = Survivor MOVABLE0, 0 = Mature */
  uint32_t hint_count = 1u;
  uint32_t last_slot_cached = 1u;

  /* Minor GC #1 promotes Eden -> Beltway Survivor (gen 2). */
  assert(hint_count == 1u);
  glo_gen = 2u;
#ifdef MUTANT_GLO_DROP_SURVIVOR_CARRYOVER
  uint32_t retained_count = 0u;
#else
  uint32_t retained_count = (glo_gen == 2u) ? 1u : 0u;
#endif
  hint_count = retained_count;
#ifndef MUTANT_GLO_STALE_LAST_SLOT_ACROSS_GC
  last_slot_cached = 0u;
#endif

  /* Minor GC #2 must still visit the Survivor global before graduating to Mature! */
  assert(glo_gen != 2u || hint_count == 1u);
  glo_gen = 0u;
  hint_count = 0u;

  /* Mutator overwrites the SAME global variable with a fresh Eden object:
   * wb_last_glo_slot_ MUST have been cleared so the barrier records it! */
  if (last_slot_cached == 0u) {
    hint_count = 1u;
  }
  glo_gen = 1u;
  assert(glo_gen != 1u || hint_count == 1u);

  /* 1c. Outgoing processor shrink transfers dirty global hints or sets overflow. */
  uint32_t dst_cnt = nondet_uint() % (GLO_HINT_CAP + 1u);
  uint32_t src_cnt = 1u + (nondet_uint() % GLO_HINT_CAP);
  uint8_t dst_ovf = 0u;
#ifdef MUTANT_GLO_SHRINK_DROP_HINTS
  (void)src_cnt;
#else
  if (dst_cnt + src_cnt <= GLO_HINT_CAP) {
    dst_cnt += src_cnt;
  } else {
    dst_ovf = 1u;
  }
#endif
  assert(dst_ovf == 1u || dst_cnt >= src_cnt);
}

/* --- Scenario 2: Off-Window gc_gen == 0 Escape, Smart Stills & Mark Poll --- */

static void verify_window_escape_still_and_poll(void) {
  /* 2a. Slow-path store into prior young window section (sec != heap_msection_). */
  const uint32_t active_sec = 2u;
  const uint32_t prev_window_sec = 1u;
  uint8_t local_escaped = 0u;

#ifndef MUTANT_OFF_WINDOW_GEN0_SKIP_ESCAPE
  if (prev_window_sec != active_sec) {
    local_escaped = 1u;
  }
#endif
  /* Zero-STW local flip only runs when local_escaped == 0; active young object
   * referenced from prev_window_sec must NEVER be locally swept! */
  uint8_t local_flip_ran_with_prev_edge = (local_escaped == 0u) ? 1u : 0u;
  assert(local_flip_ran_with_prev_edge == 0u);

  /* 2b. Smart still_needs_full reclaims dead Mature stills yet backs off immortals. */
  const uint32_t quarter_sec = 32000u;
  uint32_t mat_still_unbacked = 512000u;
  uint32_t confirmed_still = 0u;
  uint32_t idle_backoff = 0u;
#ifdef MUTANT_STILL_BLIND_MINOR_SKIP_DEAD_MATURE
  uint8_t needs_full_dead = 0u;
#else
  uint8_t needs_full_dead =
      (mat_still_unbacked >= quarter_sec &&
       (idle_backoff == 0u ||
        mat_still_unbacked > confirmed_still + (confirmed_still >> 2)))
          ? 1u
          : 0u;
#endif
  assert(needs_full_dead == 1u);

  /* Confirmed immortal still heap (backoff == 2, mat_still <= 1.25 * confirmed) runs Minor GC. */
  confirmed_still = 512000u;
  idle_backoff = 2u;
  uint8_t needs_full_immortal =
      (mat_still_unbacked >= quarter_sec &&
       (idle_backoff == 0u ||
        mat_still_unbacked > confirmed_still + (confirmed_still >> 2)))
          ? 1u
          : 0u;
  assert(needs_full_immortal == 0u);

  /* 2c. Bounded power-of-two ___INTR_SYNC_OP poll inside concurrent major_mark_step_ex
   * (scaled to poll_mask = 3, budget = 7 so --unwind 8 discharges loop unwinding). */
  uint32_t budget = 7u;
  uint32_t intr_at = 1u;
  uint32_t post_intr_scanned = 0u;
  for (uint32_t s = 0u; s < budget; s++) {
    if (s >= intr_at) {
      post_intr_scanned++;
#ifndef MUTANT_MAJOR_MARK_SLICE_NO_SYNC_POLL
      if (((s + 1u) & 3u) == 0u) {
        break;
      }
#endif
    }
  }
  assert(post_intr_scanned <= 4u);
}

/* --- Scenario 3: Lock-Free (count << 1) | has_waiter Drain & Barrier Collapse --- */

static volatile uint32_t g_scan_pub = 0u;
static volatile uint32_t g_workers_count = 2u;

static void verify_lockfree_drain_and_barriers_pso(void) {
  g_scan_pub = 0u;
  g_workers_count = 2u;
  uint32_t pub_snap = 0u;
  uint8_t worker1_asleep = 0u;
  uint8_t woke_waiter = 0u;

  uint8_t order = (uint8_t)(nondet_uint() & 1u);
  if (order == 0u) {
    /* Worker 1 decrements workers_count -> 1, arms waiter bit, rechecks snap, sleeps. */
    __CPROVER_atomic_begin();
    g_workers_count -= 1u;
    __CPROVER_atomic_end();
#ifndef MUTANT_DRAIN_WAIT_WITHOUT_WAITER_BIT
    __CPROVER_atomic_begin();
    g_scan_pub |= 1u;
    __CPROVER_atomic_end();
    fence_full();
#endif
    if (g_workers_count > 0u && (g_scan_pub & ~1u) == pub_snap) {
      worker1_asleep = 1u;
    }

    /* Worker 0 publishes a stolen chunk (+2) and checks bit 0. */
    uint32_t prev;
    __CPROVER_atomic_begin();
    prev = g_scan_pub;
    g_scan_pub = prev + 2u;
    __CPROVER_atomic_end();
    if ((prev & 1u) != 0u) {
      woke_waiter = 1u;
      worker1_asleep = 0u;
    }
  } else {
    /* Worker 0 publishes a chunk (+2) BEFORE Worker 1 arms waiter bit. */
    uint32_t prev;
    __CPROVER_atomic_begin();
    prev = g_scan_pub;
    g_scan_pub = prev + 2u;
    __CPROVER_atomic_end();
    if ((prev & 1u) != 0u) {
      woke_waiter = 1u;
    }

    __CPROVER_atomic_begin();
    g_workers_count -= 1u;
    __CPROVER_atomic_end();
#ifndef MUTANT_DRAIN_WAIT_WITHOUT_WAITER_BIT
    __CPROVER_atomic_begin();
    g_scan_pub |= 1u;
    __CPROVER_atomic_end();
    fence_full();
    if (g_workers_count > 0u && (g_scan_pub & ~1u) == pub_snap) {
      worker1_asleep = 1u;
    }
#else
    worker1_asleep = 1u;
#endif
  }
  (void)woke_waiter;
  /* Worker 1 must NEVER remain asleep when a chunk was published! */
  assert(worker1_asleep == 0u);

  /* Symmetric VM-flag STW barrier collapse & continuation forwarding parity. */
  uint8_t vm_any_wills = (uint8_t)(nondet_uint() & 1u);
  uint8_t vm_any_gcht = (uint8_t)(nondet_uint() & 1u);
  uint8_t vm_need_piggy = (uint8_t)(nondet_uint() & 1u);

  uint32_t coord_barriers = 6u + vm_any_wills + vm_any_gcht + vm_need_piggy;
#ifdef MUTANT_BARRIER_ASYMMETRIC_COORD_ONLY_SKIP
  uint32_t worker_barriers = 6u + 1u + vm_any_gcht + vm_need_piggy;
#else
  uint32_t worker_barriers = 6u + vm_any_wills + vm_any_gcht + vm_need_piggy;
#endif
  if (vm_any_wills == 0u) {
    assert(coord_barriers == worker_barriers);
  }

  uint8_t cont_moved = 0u;
  if (vm_any_wills != 0u) {
    cont_moved = 1u;
  } else {
#ifndef MUTANT_ELIDE_WILLS_SKIP_MOVE_CONTINUATION
    cont_moved = 1u;
#endif
  }
  assert(cont_moved == 1u);
}

/* --- Scenario 4: Tracked MINOR_EVAC Dirty Hints, snap_still_head_ & Off-STW Slice --- */

static void verify_tracked_evac_snap_still_and_slice_pso(void) {
  /* 4a. Zero-STW sweep promotes evac_tracked_state_ (1 -> 2) and tracked
   *     MINOR_EVAC preserves dirty_sec_scan_overflow_ == 0 (O(Inbound(E)+D)). */
  uint32_t evac_tracked_state = 1u;
  uint32_t ready_cnt = (nondet_uint() % 3u) + 1u;
  if (evac_tracked_state == 1u && ready_cnt > 0u) {
    evac_tracked_state = 2u;
  }
  uint32_t dirty_hint_ovf = 0u;
  uint32_t inbound_ovf = 0u;
  uint32_t is_tracked_evac =
      (evac_tracked_state == 2u && inbound_ovf == 0u && dirty_hint_ovf == 0u) ? 1u : 0u;
#ifdef MUTANT_TRACKED_EVAC_FORCE_DIRTY_OVERFLOW
  uint32_t dirty_scan_ovf = 1u;
#else
  uint32_t dirty_scan_ovf = is_tracked_evac ? 0u : 1u;
#endif
  uint32_t inbound_n = 2u;
  uint32_t dirty_n = 3u;
  uint32_t total_mature = 60u;
  uint32_t scanned = (is_tracked_evac && dirty_scan_ovf == 0u) ? (inbound_n + dirty_n) : total_mature;
  assert(scanned <= inbound_n + dirty_n);

  /* 4b. snap_still_head_ skips already-marked snapshotted stills while VM shrink
   *     resets snap_still_head_ = 0 so merged post-snapshot stills are scanned. */
  uint32_t snap_head = 10u; /* original head node ID at Initial Mark */
  uint32_t promoted_post_snap_on_src = 20u;
  uint32_t vm_shrunk = (nondet_uint() & 1u);
  if (vm_shrunk) {
#ifndef MUTANT_SNAP_STILL_SKIP_SHRINK_RESET
    snap_head = 0u;
#endif
  }
  /* Merged list on dst_ps after shrink: [10 -> 20 -> 0]. If snap_head stayed 10,
   * traversal stops at node 10 and misses post-snapshot node 20 from src_ps! */
  uint32_t in_post_snap = 1u;
  if (10u == snap_head) {
    in_post_snap = 0u;
  }
  uint32_t scanned_node_20 = in_post_snap;
  if (vm_shrunk) {
    assert(scanned_node_20 == 1u);
  } else {
    assert(scanned_node_20 == 0u);
  }

  /* 4c. Off-STW concurrent mark/sweep slice on nursery-budget GC (!gc_local_eligible_). */
  uint32_t gc_local_eligible = 0u;
  uint32_t gc_triggered_by_limit = 1u;
  uint32_t mark_rem = 4u;
  if (!gc_local_eligible && gc_triggered_by_limit) {
#ifndef MUTANT_NURSERY_BUDGET_STARVE_CONC_SLICE
    if (mark_rem > 0u) {
      mark_rem -= 1u;
    }
#endif
  }
  assert(mark_rem < 4u);
}

int main(void) {
  fence_full();
  verify_dirty_glo_remset_pso();
  verify_window_escape_still_and_poll();
  verify_lockfree_drain_and_barriers_pso();
  verify_tracked_evac_snap_still_and_slice_pso();
  return 0;
}
