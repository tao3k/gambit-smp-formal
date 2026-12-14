// Quint Multi-Actor Interleaving Model:
// Scheme-Function Admission Lifecycle & Section Leases Custody.

module sfun_admission_leases_interleaving {
  import architecture_traits.* from "../../../common/quint/architecture_traits"
  val require_marker_released_before_deliver = true
  val require_marker_released_before_close_guard = true
  val require_zero_leases_and_closed_before_retire = true

  var active_leases: int     // 0..2
  var guard_reserved: bool
  var handoff_acked: bool
  var marker_held: bool
  var body_done: bool
  var delivered: bool
  var guard_closed: bool
  var section_retired: bool

  action init = all {
    active_leases' = 0,
    guard_reserved' = false,
    handoff_acked' = false,
    marker_held' = false,
    body_done' = false,
    delivered' = false,
    guard_closed' = false,
    section_retired' = false,
  }

  action acquire_lease = all {
    not(section_retired), active_leases < 2,
    active_leases' = active_leases + 1,
    guard_reserved' = guard_reserved, handoff_acked' = handoff_acked,
    marker_held' = marker_held, body_done' = body_done, delivered' = delivered,
    guard_closed' = guard_closed, section_retired' = section_retired,
  }

  action release_lease = all {
    active_leases > 0,
    active_leases' = active_leases - 1,
    guard_reserved' = guard_reserved, handoff_acked' = handoff_acked,
    marker_held' = marker_held, body_done' = body_done, delivered' = delivered,
    guard_closed' = guard_closed, section_retired' = section_retired,
  }

  action reserve_and_ack = all {
    not(section_retired), not(guard_closed), not(handoff_acked),
    guard_reserved' = true,
    handoff_acked' = true,
    active_leases' = active_leases, marker_held' = marker_held, body_done' = body_done,
    delivered' = delivered, guard_closed' = guard_closed, section_retired' = section_retired,
  }

  action alloc_marker_and_run_body = all {
    handoff_acked, not(guard_closed), not(marker_held), not(delivered),
    marker_held' = true,
    body_done' = true,
    active_leases' = active_leases, guard_reserved' = guard_reserved,
    handoff_acked' = handoff_acked, delivered' = delivered,
    guard_closed' = guard_closed, section_retired' = section_retired,
  }

  action release_marker = all {
    marker_held,
    marker_held' = false,
    active_leases' = active_leases, guard_reserved' = guard_reserved,
    handoff_acked' = handoff_acked, body_done' = body_done, delivered' = delivered,
    guard_closed' = guard_closed, section_retired' = section_retired,
  }

  action deliver_result = all {
    body_done, not(delivered),
    if (require_marker_released_before_deliver) not(marker_held) else true,
    delivered' = true,
    active_leases' = active_leases, guard_reserved' = guard_reserved,
    handoff_acked' = handoff_acked, marker_held' = marker_held, body_done' = body_done,
    guard_closed' = guard_closed, section_retired' = section_retired,
  }

  action close_guard = all {
    not(guard_closed),
    if (require_marker_released_before_close_guard) not(marker_held) else true,
    guard_closed' = true,
    active_leases' = active_leases, guard_reserved' = guard_reserved,
    handoff_acked' = handoff_acked, marker_held' = marker_held, body_done' = body_done,
    delivered' = delivered, section_retired' = section_retired,
  }

  action retire_section = all {
    not(section_retired),
    if (require_zero_leases_and_closed_before_retire) (active_leases == 0 and guard_closed) else true,
    section_retired' = true,
    active_leases' = active_leases, guard_reserved' = guard_reserved,
    handoff_acked' = handoff_acked, marker_held' = marker_held, body_done' = body_done,
    delivered' = delivered, guard_closed' = guard_closed,
  }

  action stutter = all {
    active_leases' = active_leases, guard_reserved' = guard_reserved,
    handoff_acked' = handoff_acked, marker_held' = marker_held, body_done' = body_done,
    delivered' = delivered, guard_closed' = guard_closed, section_retired' = section_retired,
  }

  action step = any {
    acquire_lease, release_lease, reserve_and_ack, alloc_marker_and_run_body,
    release_marker, deliver_result, close_guard, retire_section, stutter,
  }

  val inv_delivered_clean = delivered implies (body_done and not(marker_held))
  val inv_guard_closed_clean = guard_closed implies not(marker_held)
  val inv_section_retired_clean =
    refcount_reclamation_inv(
      not(guard_closed),
      active_leases,
      section_retired,
      if (section_retired) 1 else 0,
      false
    )
  val inv_all = inv_delivered_clean and inv_guard_closed_clean and inv_section_retired_clean
}
