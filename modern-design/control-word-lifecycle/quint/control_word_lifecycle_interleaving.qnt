// Multi-actor interleaving specification for Control-Word Lifecycle
// (reservation, CAS publication, worker activation, drain, and reclamation).

module control_word_lifecycle_interleaving {
  val require_matching_cas = true
  val require_commit_before_activate = true
  val require_drain_before_reclaim = true

  var epoch: int
  var committed: bool
  var active_workers: int
  var reclaimed: bool
  var stale_commit_won: bool
  var activated_before_commit: bool
  var reclaimed_while_active: bool

  var w1_snap_epoch: int
  var w1_pc: str
  var w2_pc: str

  action init = all {
    epoch' = 0,
    committed' = false,
    active_workers' = 0,
    reclaimed' = false,
    stale_commit_won' = false,
    activated_before_commit' = false,
    reclaimed_while_active' = false,
    w1_snap_epoch' = 0,
    w1_pc' = "idle",
    w2_pc' = "idle",
  }

  action w1_snapshot = all {
    w1_pc == "idle",
    w1_snap_epoch' = epoch,
    w1_pc' = "snapped",
    epoch' = epoch,
    committed' = committed,
    active_workers' = active_workers,
    reclaimed' = reclaimed,
    stale_commit_won' = stale_commit_won,
    activated_before_commit' = activated_before_commit,
    reclaimed_while_active' = reclaimed_while_active,
    w2_pc' = w2_pc,
  }

  action bump_epoch_concurrently = all {
    epoch < 2,
    not(committed),
    epoch' = epoch + 1,
    committed' = committed,
    active_workers' = active_workers,
    reclaimed' = reclaimed,
    stale_commit_won' = stale_commit_won,
    activated_before_commit' = activated_before_commit,
    reclaimed_while_active' = reclaimed_while_active,
    w1_snap_epoch' = w1_snap_epoch,
    w1_pc' = w1_pc,
    w2_pc' = w2_pc,
  }

  action w1_cas_commit = all {
    w1_pc == "snapped",
    not(reclaimed),
    if (require_matching_cas) (w1_snap_epoch == epoch) else true,
    stale_commit_won' = (stale_commit_won or (w1_snap_epoch != epoch)),
    epoch' = epoch + 1,
    committed' = true,
    w1_pc' = "done",
    active_workers' = active_workers,
    reclaimed' = reclaimed,
    activated_before_commit' = activated_before_commit,
    reclaimed_while_active' = reclaimed_while_active,
    w1_snap_epoch' = w1_snap_epoch,
    w2_pc' = w2_pc,
  }

  action w2_activate = all {
    w2_pc == "idle",
    not(reclaimed),
    if (require_commit_before_activate) committed else true,
    activated_before_commit' = (activated_before_commit or not(committed)),
    active_workers' = active_workers + 1,
    w2_pc' = "active",
    epoch' = epoch,
    committed' = committed,
    reclaimed' = reclaimed,
    stale_commit_won' = stale_commit_won,
    reclaimed_while_active' = reclaimed_while_active,
    w1_snap_epoch' = w1_snap_epoch,
    w1_pc' = w1_pc,
  }

  action w2_deactivate = all {
    w2_pc == "active",
    active_workers > 0,
    active_workers' = active_workers - 1,
    w2_pc' = "done",
    epoch' = epoch,
    committed' = committed,
    reclaimed' = reclaimed,
    stale_commit_won' = stale_commit_won,
    activated_before_commit' = activated_before_commit,
    reclaimed_while_active' = reclaimed_while_active,
    w1_snap_epoch' = w1_snap_epoch,
    w1_pc' = w1_pc,
  }

  action collector_reclaim = all {
    committed,
    not(reclaimed),
    if (require_drain_before_reclaim) (active_workers == 0) else true,
    reclaimed_while_active' = (reclaimed_while_active or (active_workers > 0)),
    reclaimed' = true,
    epoch' = epoch,
    committed' = committed,
    active_workers' = active_workers,
    stale_commit_won' = stale_commit_won,
    activated_before_commit' = activated_before_commit,
    w1_snap_epoch' = w1_snap_epoch,
    w1_pc' = w1_pc,
    w2_pc' = w2_pc,
  }

  action stutter = all {
    epoch' = epoch,
    committed' = committed,
    active_workers' = active_workers,
    reclaimed' = reclaimed,
    stale_commit_won' = stale_commit_won,
    activated_before_commit' = activated_before_commit,
    reclaimed_while_active' = reclaimed_while_active,
    w1_snap_epoch' = w1_snap_epoch,
    w1_pc' = w1_pc,
    w2_pc' = w2_pc,
  }

  action step = any {
    w1_snapshot,
    bump_epoch_concurrently,
    w1_cas_commit,
    w2_activate,
    w2_deactivate,
    collector_reclaim,
    stutter,
  }

  val inv_all =
    not(stale_commit_won) and
    not(activated_before_commit) and
    not(reclaimed_while_active) and
    (reclaimed implies (active_workers == 0))
}
