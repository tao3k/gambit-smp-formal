// Multi-actor interleaving specification for Dispatch Joint & Access Custody
// (scope entry, writer leases, root freeze, unknown custody, and single release).

module dispatch_joint_custody_interleaving {
  val require_writer_drain_for_freeze = true
  val require_zero_scopes_for_free = true
  val require_single_release = true

  var live_scopes: int
  var writer_leases: int
  var frozen: bool
  var storage_live: bool
  var released_count: int

  var freeze_violation: bool
  var uaf_storage: bool
  var double_release: bool

  action init = all {
    live_scopes' = 1,
    writer_leases' = 0,
    frozen' = false,
    storage_live' = true,
    released_count' = 0,
    freeze_violation' = false,
    uaf_storage' = false,
    double_release' = false,
  }

  action enter_scope = all {
    storage_live,
    live_scopes < 3,
    live_scopes' = live_scopes + 1,
    writer_leases' = writer_leases,
    frozen' = frozen,
    storage_live' = storage_live,
    released_count' = released_count,
    freeze_violation' = freeze_violation,
    uaf_storage' = uaf_storage,
    double_release' = double_release,
  }

  action leave_scope = all {
    live_scopes > 0,
    writer_leases == 0,
    live_scopes' = live_scopes - 1,
    writer_leases' = writer_leases,
    frozen' = frozen,
    storage_live' = storage_live,
    released_count' = released_count,
    freeze_violation' = freeze_violation,
    uaf_storage' = uaf_storage,
    double_release' = double_release,
  }

  action acquire_writer_lease = all {
    live_scopes > 0,
    not(frozen),
    writer_leases < 2,
    writer_leases' = writer_leases + 1,
    live_scopes' = live_scopes,
    frozen' = frozen,
    storage_live' = storage_live,
    released_count' = released_count,
    freeze_violation' = freeze_violation,
    uaf_storage' = uaf_storage,
    double_release' = double_release,
  }

  action release_writer_lease = all {
    writer_leases > 0,
    writer_leases' = writer_leases - 1,
    live_scopes' = live_scopes,
    frozen' = frozen,
    storage_live' = storage_live,
    released_count' = released_count,
    freeze_violation' = freeze_violation,
    uaf_storage' = uaf_storage,
    double_release' = double_release,
  }

  action gc_freeze_roots = all {
    not(frozen),
    if (require_writer_drain_for_freeze) (writer_leases == 0) else true,
    freeze_violation' = (freeze_violation or (writer_leases > 0)),
    frozen' = true,
    live_scopes' = live_scopes,
    writer_leases' = writer_leases,
    storage_live' = storage_live,
    released_count' = released_count,
    uaf_storage' = uaf_storage,
    double_release' = double_release,
  }

  action gc_unfreeze_roots = all {
    frozen,
    frozen' = false,
    live_scopes' = live_scopes,
    writer_leases' = writer_leases,
    storage_live' = storage_live,
    released_count' = released_count,
    freeze_violation' = freeze_violation,
    uaf_storage' = uaf_storage,
    double_release' = double_release,
  }

  action reclaim_storage = all {
    if (require_zero_scopes_for_free) (live_scopes == 0 and writer_leases == 0) else true,
    if (require_single_release) (released_count == 0) else (released_count < 2),
    uaf_storage' = (uaf_storage or (live_scopes > 0) or (writer_leases > 0)),
    double_release' = (double_release or (released_count >= 1)),
    storage_live' = false,
    released_count' = released_count + 1,
    live_scopes' = live_scopes,
    writer_leases' = writer_leases,
    frozen' = frozen,
    freeze_violation' = freeze_violation,
  }

  action step = any {
    enter_scope,
    leave_scope,
    acquire_writer_lease,
    release_writer_lease,
    gc_freeze_roots,
    gc_unfreeze_roots,
    reclaim_storage,
  }

  val inv_all =
    not(freeze_violation) and
    not(uaf_storage) and
    not(double_release) and
    (released_count <= 1) and
    (frozen implies (writer_leases == 0))
}
