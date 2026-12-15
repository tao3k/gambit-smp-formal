// -*- mode: quint -*-
// Program P84 / Stage M132 / Phase C185:
// Intrusive Zero-Cons Timer-Node Lifecycle, Per-Carrier Nursery Sleep-Node
// & FK Pre-Refill Pool Fence, Zero-Cons Drain Hysteresis, Tail-Call Untimed
// Edge-Park / Sleep Return Domain, & Inlined Pure-ASCII Line-Slice Soundness.
//
// Models 1-to-1:
//   1. 6-slot intrusive timer node `#(dl-us kind state payload tw next)` across
//      intrusive inbox (in-lock), min-heap (heap-lock), private intrusive
//      to-fire list, atomic CAS(0->1) single-fire/cancel mutual exclusion, and
//      per-carrier nursery sleep-node pool (FIBER_FK_PTR_IN_NURSERY fence
//      flushing mature pools across GC epochs).
//   2. Slot-5 intrusive link (`next`) disjointness: never linked inside the
//      heap or free pool; cleared during ingest and before fire/recycle.
//   3. Zero-cons `%tw-drain-locked!` recording `tw.had-work?` under heap-lock
//      iff either `batch != #f` or `to-fire != #f`.
//   4. Per-carrier `fk-pool` pre-refill before `fiber-sleep!` capture and
//      tail-call continuation return domains (`#t | #f` for untimed edge I/O
//      park; `#!void` for `fiber-sleep!`).

module fiber_p84_intrusive_timer_tail_park_smp {
  // Lifecycle phases of a 6-slot timer node:
  //   0 = FREE (in carrier nursery sleep-pool or unallocated)
  //   1 = IN_INBOX (linked via slot 5 on tw.inbox under in-lock)
  //   2 = IN_HEAP  (stored in tw.heap under heap-lock; slot 5 == #f)
  //   3 = TO_FIRE  (popped from heap, linked via slot 5 on drainer's private list)
  var gc_epoch: int
  var node_phase: int -> int        // 0..3
  var node_is_sleep: int -> bool    // sleep nodes are never externally cancelled
  var node_state: int -> int        // embedded atomic slot 2: 0=ACTIVE, 1=CLAIMED
  var node_next_linked: int -> bool // whether slot 5 holds an active intrusive link
  var node_gen: int -> int          // GC epoch when node was allocated
  var node_owner_w: int -> int      // carrier that allocated the node (0..1)
  var node_pool_w: int -> int       // -1 if not pooled, else worker wid holding it in sleep-pool
  var node_fired_cnt: int -> int    // fire count in current allocation generation

  // Zero-cons drain hysteresis state (tw.had-work? recorded under heap-lock)
  var tw_had_work: bool
  var last_drain_had_input: bool

  // Per-worker fk-pool nursery residency count (0..64) & epoch
  var fk_pool_len: int -> int
  var fk_pool_gen: int -> int

  // Tail-call continuation return domain audit:
  //   0 = idle, 1 = parked_io_untimed, 2 = parked_sleep
  var fiber_park_mode: int
  // Last return tag: 0 = none, 1 = bool_true, 2 = bool_false, 3 = void
  var fiber_last_ret: int

  action init = all {
    gc_epoch' = 0,
    node_phase' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    node_is_sleep' = Map(0 -> true, 1 -> true, 2 -> false),
    node_state' = Map(0 -> 1, 1 -> 1, 2 -> 1),
    node_next_linked' = Map(0 -> false, 1 -> false, 2 -> false),
    node_gen' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    node_owner_w' = Map(0 -> 0, 1 -> 1, 2 -> 0),
    node_pool_w' = Map(0 -> -1, 1 -> -1, 2 -> -1),
    node_fired_cnt' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    tw_had_work' = false,
    last_drain_had_input' = false,
    fk_pool_len' = Map(0 -> 0, 1 -> 0),
    fk_pool_gen' = Map(0 -> 0, 1 -> 0),
    fiber_park_mode' = 0,
    fiber_last_ret' = 0,
  }

  // Allocate or recycle a sleep node on worker `w` (with fk-pool pre-refill if empty).
  action alloc_and_enqueue_sleep(nid: int, w: int): bool = all {
    node_phase.get(nid) == 0,
    node_is_sleep.get(nid) == true,
    val from_pool = (node_pool_w.get(nid) == w and node_gen.get(nid) == gc_epoch and node_owner_w.get(nid) == w)
    val need_fk_refill = (fk_pool_len.get(w) == 0 or fk_pool_gen.get(w) != gc_epoch)
    all {
      node_phase' = node_phase.set(nid, 1),
      node_state' = node_state.set(nid, 0),
      node_next_linked' = node_next_linked.set(nid, true),
      node_gen' = if (from_pool) node_gen else node_gen.set(nid, gc_epoch),
      node_owner_w' = if (from_pool) node_owner_w else node_owner_w.set(nid, w),
      node_pool_w' = node_pool_w.set(nid, -1),
      node_fired_cnt' = node_fired_cnt.set(nid, 0),
      fk_pool_len' = if (need_fk_refill) fk_pool_len.set(w, 1) else fk_pool_len,
      fk_pool_gen' = if (need_fk_refill) fk_pool_gen.set(w, gc_epoch) else fk_pool_gen,
      gc_epoch' = gc_epoch,
      node_is_sleep' = node_is_sleep,
      tw_had_work' = tw_had_work,
      last_drain_had_input' = last_drain_had_input,
      fiber_park_mode' = fiber_park_mode,
      fiber_last_ret' = fiber_last_ret,
    }
  }

  // Allocate and enqueue a cancellable non-sleep timeout node.
  action alloc_and_enqueue_timeout(nid: int, w: int): bool = all {
    node_phase.get(nid) == 0,
    node_is_sleep.get(nid) == false,
    node_pool_w.get(nid) == -1,
    node_phase' = node_phase.set(nid, 1),
    node_state' = node_state.set(nid, 0),
    node_next_linked' = node_next_linked.set(nid, true),
    node_gen' = node_gen.set(nid, gc_epoch),
    node_owner_w' = node_owner_w.set(nid, w),
    node_pool_w' = node_pool_w,
    node_fired_cnt' = node_fired_cnt.set(nid, 0),
    gc_epoch' = gc_epoch,
    node_is_sleep' = node_is_sleep,
    tw_had_work' = tw_had_work,
    last_drain_had_input' = last_drain_had_input,
    fk_pool_len' = fk_pool_len,
    fk_pool_gen' = fk_pool_gen,
    fiber_park_mode' = fiber_park_mode,
    fiber_last_ret' = fiber_last_ret,
  }

  // Ingest node from tw.inbox into tw.heap under heap-lock: clears slot 5 (`next`),
  // and records tw.had-work? = true for non-empty batch drain.
  action ingest_inbox_to_heap(nid: int): bool = all {
    node_phase.get(nid) == 1,
    if (node_state.get(nid) == 0) all {
      node_phase' = node_phase.set(nid, 2),
      node_next_linked' = node_next_linked.set(nid, false),
    } else all {
      node_phase' = node_phase.set(nid, 0),
      node_next_linked' = node_next_linked.set(nid, false),
    },
    tw_had_work' = true,
    last_drain_had_input' = true,
    gc_epoch' = gc_epoch,
    node_is_sleep' = node_is_sleep,
    node_state' = node_state,
    node_gen' = node_gen,
    node_owner_w' = node_owner_w,
    node_pool_w' = node_pool_w,
    node_fired_cnt' = node_fired_cnt,
    fk_pool_len' = fk_pool_len,
    fk_pool_gen' = fk_pool_gen,
    fiber_park_mode' = fiber_park_mode,
    fiber_last_ret' = fiber_last_ret,
  }

  // Pop expired node from heap into private intrusive to-fire list (slot 5 reused).
  action pop_heap_to_fire(nid: int): bool = all {
    node_phase.get(nid) == 2,
    node_next_linked.get(nid) == false,
    if (node_state.get(nid) == 0) all {
      node_phase' = node_phase.set(nid, 3),
      node_next_linked' = node_next_linked.set(nid, true),
      tw_had_work' = true,
      last_drain_had_input' = true,
    } else all {
      node_phase' = node_phase.set(nid, 0),
      node_next_linked' = node_next_linked.set(nid, false),
      tw_had_work' = false,
      last_drain_had_input' = false,
    },
    gc_epoch' = gc_epoch,
    node_is_sleep' = node_is_sleep,
    node_state' = node_state,
    node_gen' = node_gen,
    node_owner_w' = node_owner_w,
    node_pool_w' = node_pool_w,
    node_fired_cnt' = node_fired_cnt,
    fk_pool_len' = fk_pool_len,
    fk_pool_gen' = fk_pool_gen,
    fiber_park_mode' = fiber_park_mode,
    fiber_last_ret' = fiber_last_ret,
  }

  // External cancel on non-sleep timeout node via atomic CAS(0 -> 1).
  action cancel_timeout_node(nid: int): bool = all {
    node_is_sleep.get(nid) == false,
    node_phase.get(nid) == 1 or node_phase.get(nid) == 2 or node_phase.get(nid) == 3,
    node_state.get(nid) == 0,
    node_state' = node_state.set(nid, 1),
    gc_epoch' = gc_epoch,
    node_phase' = node_phase,
    node_is_sleep' = node_is_sleep,
    node_next_linked' = node_next_linked,
    node_gen' = node_gen,
    node_owner_w' = node_owner_w,
    node_pool_w' = node_pool_w,
    node_fired_cnt' = node_fired_cnt,
    tw_had_work' = tw_had_work,
    last_drain_had_input' = last_drain_had_input,
    fk_pool_len' = fk_pool_len,
    fk_pool_gen' = fk_pool_gen,
    fiber_park_mode' = fiber_park_mode,
    fiber_last_ret' = fiber_last_ret,
  }

  // Unlink from private to-fire list (clearing slot 5 first), attempt CAS(0 -> 1),
  // wake payload once, and recycle sleep node ONLY if nursery-resident on firing carrier `w`.
  action fire_and_maybe_recycle(nid: int, w: int): bool = all {
    node_phase.get(nid) == 3,
    val won = (node_state.get(nid) == 0)
    val can_recycle = (won and node_is_sleep.get(nid) and node_gen.get(nid) == gc_epoch and node_owner_w.get(nid) == w)
    all {
      node_phase' = node_phase.set(nid, 0),
      node_state' = if (won) node_state.set(nid, 1) else node_state,
      node_next_linked' = node_next_linked.set(nid, false),
      node_fired_cnt' = if (won) node_fired_cnt.set(nid, node_fired_cnt.get(nid) + 1) else node_fired_cnt,
      node_pool_w' = if (can_recycle) node_pool_w.set(nid, w) else node_pool_w.set(nid, -1),
      gc_epoch' = gc_epoch,
      node_is_sleep' = node_is_sleep,
      node_gen' = node_gen,
      node_owner_w' = node_owner_w,
      tw_had_work' = tw_had_work,
      last_drain_had_input' = last_drain_had_input,
      fk_pool_len' = fk_pool_len,
      fk_pool_gen' = fk_pool_gen,
      fiber_park_mode' = fiber_park_mode,
      fiber_last_ret' = fiber_last_ret,
    }
  }

  // GC epoch advance: promotes all existing objects out of every carrier's nursery.
  action gc_advance: bool = all {
    gc_epoch < 3,
    gc_epoch' = gc_epoch + 1,
    node_pool_w' = Map(0 -> -1, 1 -> -1, 2 -> -1),
    fk_pool_len' = Map(0 -> 0, 1 -> 0),
    fk_pool_gen' = fk_pool_gen,
    node_phase' = node_phase,
    node_is_sleep' = node_is_sleep,
    node_state' = node_state,
    node_next_linked' = node_next_linked,
    node_gen' = node_gen,
    node_owner_w' = node_owner_w,
    node_fired_cnt' = node_fired_cnt,
    tw_had_work' = tw_had_work,
    last_drain_had_input' = last_drain_had_input,
    fiber_park_mode' = fiber_park_mode,
    fiber_last_ret' = fiber_last_ret,
  }

  // Tail-call untimed edge-park & sleep continuation return domain transitions.
  action park_io_untimed: bool = all {
    fiber_park_mode == 0,
    fiber_park_mode' = 1,
    fiber_last_ret' = fiber_last_ret,
    gc_epoch' = gc_epoch, node_phase' = node_phase, node_is_sleep' = node_is_sleep,
    node_state' = node_state, node_next_linked' = node_next_linked, node_gen' = node_gen,
    node_owner_w' = node_owner_w, node_pool_w' = node_pool_w, node_fired_cnt' = node_fired_cnt,
    tw_had_work' = tw_had_work, last_drain_had_input' = last_drain_had_input,
    fk_pool_len' = fk_pool_len, fk_pool_gen' = fk_pool_gen,
  }

  action wake_io_untimed(ready: bool): bool = all {
    fiber_park_mode == 1,
    fiber_park_mode' = 0,
    fiber_last_ret' = if (ready) 1 else 2,
    gc_epoch' = gc_epoch, node_phase' = node_phase, node_is_sleep' = node_is_sleep,
    node_state' = node_state, node_next_linked' = node_next_linked, node_gen' = node_gen,
    node_owner_w' = node_owner_w, node_pool_w' = node_pool_w, node_fired_cnt' = node_fired_cnt,
    tw_had_work' = tw_had_work, last_drain_had_input' = last_drain_had_input,
    fk_pool_len' = fk_pool_len, fk_pool_gen' = fk_pool_gen,
  }

  action park_sleep: bool = all {
    fiber_park_mode == 0,
    fiber_park_mode' = 2,
    fiber_last_ret' = fiber_last_ret,
    gc_epoch' = gc_epoch, node_phase' = node_phase, node_is_sleep' = node_is_sleep,
    node_state' = node_state, node_next_linked' = node_next_linked, node_gen' = node_gen,
    node_owner_w' = node_owner_w, node_pool_w' = node_pool_w, node_fired_cnt' = node_fired_cnt,
    tw_had_work' = tw_had_work, last_drain_had_input' = last_drain_had_input,
    fk_pool_len' = fk_pool_len, fk_pool_gen' = fk_pool_gen,
  }

  action wake_sleep: bool = all {
    fiber_park_mode == 2,
    fiber_park_mode' = 0,
    fiber_last_ret' = 3,
    gc_epoch' = gc_epoch, node_phase' = node_phase, node_is_sleep' = node_is_sleep,
    node_state' = node_state, node_next_linked' = node_next_linked, node_gen' = node_gen,
    node_owner_w' = node_owner_w, node_pool_w' = node_pool_w, node_fired_cnt' = node_fired_cnt,
    tw_had_work' = tw_had_work, last_drain_had_input' = last_drain_had_input,
    fk_pool_len' = fk_pool_len, fk_pool_gen' = fk_pool_gen,
  }

  action step = any {
    nondet nid = Set(0, 1, 2).oneOf()
    nondet w = Set(0, 1).oneOf()
    any {
      alloc_and_enqueue_sleep(nid, w),
      alloc_and_enqueue_timeout(nid, w),
      ingest_inbox_to_heap(nid),
      pop_heap_to_fire(nid),
      cancel_timeout_node(nid),
      fire_and_maybe_recycle(nid, w),
    },
    gc_advance,
    park_io_untimed,
    wake_io_untimed(true),
    wake_io_untimed(false),
    park_sleep,
    wake_sleep,
  }

  // I1: Slot 5 (`next`) is NEVER linked while a node sits in the min-heap or free pool.
  val inv_slot5_disjoint = Set(0, 1, 2).forall(nid =>
    (node_phase.get(nid) == 0 or node_phase.get(nid) == 2) implies not(node_next_linked.get(nid))
  )

  // I2: Sleep nodes are never pooled unless nursery-resident in the current GC epoch
  //     and owned by the pooling carrier (zero mature->young GC retention).
  val inv_nursery_pool_fence = Set(0, 1, 2).forall(nid =>
    (node_pool_w.get(nid) != -1) implies (
      node_is_sleep.get(nid) and
      node_phase.get(nid) == 0 and
      node_gen.get(nid) == gc_epoch and
      node_owner_w.get(nid) == node_pool_w.get(nid)
    )
  )

  // I3: Non-sleep cancellable timeout nodes NEVER enter the sleep-node reuse pool.
  val inv_no_timeout_recycle = Set(0, 1, 2).forall(nid =>
    not(node_is_sleep.get(nid)) implies node_pool_w.get(nid) == -1
  )

  // I4: Single-fire mutual exclusion: every allocation generation fires at most once.
  val inv_single_fire = Set(0, 1, 2).forall(nid =>
    node_fired_cnt.get(nid) <= 1
  )

  // I5: Zero-cons drain hysteresis exactness & fk-pool nursery residency fence.
  val inv_drain_and_fk_fence = and {
    tw_had_work == last_drain_had_input,
    Set(0, 1).forall(w => (fk_pool_len.get(w) > 0) implies (fk_pool_gen.get(w) == gc_epoch)),
  }

  // I6: Tail-call return domain: return tags remain strictly in {0,1,2,3}.
  val inv_tail_return_domain = (fiber_last_ret >= 0 and fiber_last_ret <= 3)

  val inv_all = and {
    inv_slot5_disjoint,
    inv_nursery_pool_fence,
    inv_no_timeout_recycle,
    inv_single_fire,
    inv_drain_and_fk_fence,
    inv_tail_return_domain,
  }
}
