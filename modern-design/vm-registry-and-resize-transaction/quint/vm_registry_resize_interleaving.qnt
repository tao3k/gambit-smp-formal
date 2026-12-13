// Finite-state interleaving model for VM Registry & Resize Transaction:
// models capacity-floor reservation, processor initialization/creation, partial-failure
// rollback with thread join quiescence, and safe capacity refund.
//
// Red-team mutant toggles:
//   val require_capacity_floor_for_grow = true
//   val require_all_created_to_publish = true
//   val require_joined_quiescence_for_refund = true

module vm_registry_resize_interleaving {
  val require_capacity_floor_for_grow = true
  val require_all_created_to_publish = true
  val require_joined_quiescence_for_refund = true

  val CAPACITY = 6
  // phase: "idle" | "reserved" | "creating" | "published" | "rolling_back" | "refunded"
  var phase: str
  var assigned: int
  var pending_new: int
  var created_new: int
  var joined_new: int
  var published_count: int

  action init = all {
    phase' = "idle",
    assigned' = 2,      // processor 0 holds 2 msections
    pending_new' = 0,
    created_new' = 0,
    joined_new' = 0,
    published_count' = 1,
  }

  // Reserve capacity for growing by 2 new processors (needs 4 more msections)
  action reserve_grow = all {
    phase == "idle",
    if (require_capacity_floor_for_grow) (assigned + 4 <= CAPACITY) else true,
    phase' = "reserved",
    pending_new' = 2,
    assigned' = assigned,
    created_new' = created_new,
    joined_new' = joined_new,
    published_count' = published_count,
  }

  // Also allow an oversized grow request (3 new procs = 6 more msections > CAPACITY)
  // which only fires when require_capacity_floor_for_grow is mutated to false!
  action reserve_oversized_grow = all {
    phase == "idle",
    not(require_capacity_floor_for_grow),
    phase' = "reserved",
    pending_new' = 3,
    assigned' = assigned,
    created_new' = created_new,
    joined_new' = joined_new,
    published_count' = published_count,
  }

  // Initialize & spawn one new processor
  action create_one_worker = all {
    (phase == "reserved" or phase == "creating"),
    created_new < pending_new,
    phase' = "creating",
    assigned' = assigned + 2,
    created_new' = created_new + 1,
    pending_new' = pending_new,
    joined_new' = joined_new,
    published_count' = published_count,
  }

  // Publish new processor count
  action publish_resize = all {
    phase == "creating",
    if (require_all_created_to_publish) (created_new == pending_new) else (created_new > 0),
    phase' = "published",
    published_count' = 1 + pending_new,
    assigned' = assigned,
    pending_new' = pending_new,
    created_new' = created_new,
    joined_new' = joined_new,
  }

  // Creation fails mid-way -> enter rollback
  action creation_failed_rollback = all {
    phase == "creating",
    created_new < pending_new,
    phase' = "rolling_back",
    assigned' = assigned,
    pending_new' = pending_new,
    created_new' = created_new,
    joined_new' = joined_new,
    published_count' = published_count,
  }

  // Join already-created worker before refunding its msections
  action join_rolled_back_worker = all {
    phase == "rolling_back",
    joined_new < created_new,
    joined_new' = joined_new + 1,
    phase' = phase,
    assigned' = assigned,
    pending_new' = pending_new,
    created_new' = created_new,
    published_count' = published_count,
  }

  // Refund msections after all created workers have joined
  action refund_capacity = all {
    phase == "rolling_back",
    if (require_joined_quiescence_for_refund) (joined_new == created_new) else true,
    phase' = "refunded",
    assigned' = 2,
    pending_new' = 0,
    created_new' = created_new,
    joined_new' = joined_new,
    published_count' = published_count,
  }

  action stutter = all {
    (phase == "published" or phase == "refunded"),
    phase' = phase,
    assigned' = assigned,
    pending_new' = pending_new,
    created_new' = created_new,
    joined_new' = joined_new,
    published_count' = published_count,
  }

  action step = any {
    reserve_grow,
    reserve_oversized_grow,
    create_one_worker,
    publish_resize,
    creation_failed_rollback,
    join_rolled_back_worker,
    refund_capacity,
    stutter,
  }

  // Capacity never overflows
  val inv_capacity_floor_respected = assigned <= CAPACITY

  // Published count never exposes uncreated processors
  val inv_publish_requires_all_created =
    (phase == "published") implies (created_new == pending_new and published_count == 1 + created_new)

  // Refunding capacity requires full join quiescence (no UAF on still-running worker)
  val inv_refund_requires_quiescence =
    (phase == "refunded") implies (joined_new == created_new)

  val inv_all = all {
    inv_capacity_floor_respected,
    inv_publish_requires_all_created,
    inv_refund_requires_quiescence,
  }
}
