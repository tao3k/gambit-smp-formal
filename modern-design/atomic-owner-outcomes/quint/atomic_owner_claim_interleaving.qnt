// -*- mode: Bluespec; -*-
// Multi-actor concurrent interleaving model for atomic owner activation,
// weak/strong CAS worker claim racing, and monotonic observation floors.
// Unbounded CAS normalization & floor laws live in `AtomicOwnerOutcomeLaws.lean`.

module atomic_owner_claim_interleaving {
  import architecture_traits.* from "../../../common/quint/architecture_traits"
  val preserve_parent_on_weak_fail = true
  val atomic_worker_claim = true
  val enforce_observation_floor = true

  // 0 = idle, 1 = activated by parent, 2 = claimed by worker, 3 = completed
  var activation_word: int
  // Parent custody flag (must stay true until a worker ACTUALLY claims!)
  var parent_holds_custody: bool
  // Which worker won: 0 = none, 1 = w1, 2 = w2
  var claim_winner: int
  var active_claimants: int

  // Monotonic epoch & observation floor
  var current_epoch: int
  var observer_floor: int
  var w1_commit_epoch: int
  var w2_commit_epoch: int

  // Fault latches
  var orphaned_parent_custody: bool
  var dual_claim_violation: bool
  var stale_commit_accepted: bool

  action init = all {
    activation_word' = 0,
    parent_holds_custody' = true,
    claim_winner' = 0,
    active_claimants' = 0,
    current_epoch' = 1,
    observer_floor' = 1,
    w1_commit_epoch' = 0,
    w2_commit_epoch' = 0,
    orphaned_parent_custody' = false,
    dual_claim_violation' = false,
    stale_commit_accepted' = false,
  }

  action parent_activate = all {
    activation_word == 0,
    current_epoch < 3,
    activation_word' = 1,
    parent_holds_custody' = true,
    current_epoch' = current_epoch + 1,
    observer_floor' = current_epoch + 1,
    claim_winner' = 0,
    active_claimants' = 0,
    w1_commit_epoch' = w1_commit_epoch,
    w2_commit_epoch' = w2_commit_epoch,
    orphaned_parent_custody' = orphaned_parent_custody,
    dual_claim_violation' = dual_claim_violation,
    stale_commit_accepted' = stale_commit_accepted,
  }

  // Spurious weak-CAS failure: must NEVER release parent custody!
  action worker_weak_cas_spurious_fail = all {
    activation_word == 1,
    parent_holds_custody' = if (preserve_parent_on_weak_fail) parent_holds_custody else false,
    orphaned_parent_custody' =
      (orphaned_parent_custody or (not(preserve_parent_on_weak_fail) and claim_winner == 0)),
    activation_word' = activation_word,
    claim_winner' = claim_winner,
    active_claimants' = active_claimants,
    current_epoch' = current_epoch,
    observer_floor' = observer_floor,
    w1_commit_epoch' = w1_commit_epoch,
    w2_commit_epoch' = w2_commit_epoch,
    dual_claim_violation' = dual_claim_violation,
    stale_commit_accepted' = stale_commit_accepted,
  }

  // Worker 1 attempts CAS claim
  action w1_claim = all {
    if (atomic_worker_claim) activation_word == 1 else (activation_word == 1 or activation_word == 2),
    claim_winner != 1,
    activation_word' = 2,
    parent_holds_custody' = false,
    claim_winner' = 1,
    active_claimants' = active_claimants + 1,
    w1_commit_epoch' = current_epoch,
    dual_claim_violation' = (dual_claim_violation or (active_claimants > 0)),
    current_epoch' = current_epoch,
    observer_floor' = observer_floor,
    w2_commit_epoch' = w2_commit_epoch,
    orphaned_parent_custody' = orphaned_parent_custody,
    stale_commit_accepted' = stale_commit_accepted,
  }

  // Worker 2 attempts CAS claim
  action w2_claim = all {
    if (atomic_worker_claim) activation_word == 1 else (activation_word == 1 or activation_word == 2),
    claim_winner != 2,
    activation_word' = 2,
    parent_holds_custody' = false,
    claim_winner' = 2,
    active_claimants' = active_claimants + 1,
    w2_commit_epoch' = current_epoch,
    dual_claim_violation' = (dual_claim_violation or (active_claimants > 0)),
    current_epoch' = current_epoch,
    observer_floor' = observer_floor,
    w1_commit_epoch' = w1_commit_epoch,
    orphaned_parent_custody' = orphaned_parent_custody,
    stale_commit_accepted' = stale_commit_accepted,
  }

  // Winner commits result and resets slot to idle
  action winner_complete = all {
    activation_word == 2,
    active_claimants > 0,
    activation_word' = 0,
    active_claimants' = 0,
    claim_winner' = 0,
    parent_holds_custody' = true,
    current_epoch' = current_epoch,
    observer_floor' = observer_floor,
    w1_commit_epoch' = w1_commit_epoch,
    w2_commit_epoch' = w2_commit_epoch,
    orphaned_parent_custody' = orphaned_parent_custody,
    dual_claim_violation' = dual_claim_violation,
    stale_commit_accepted' = stale_commit_accepted,
  }

  // Stale worker attempts commit with an epoch strictly below observer_floor
  action stale_worker_commit_attempt = all {
    observer_floor > 1,
    val stale_epoch = observer_floor - 1
    val accepted = if (enforce_observation_floor) (stale_epoch >= observer_floor) else true
    all {
      stale_commit_accepted' = (stale_commit_accepted or accepted),
      activation_word' = activation_word,
      parent_holds_custody' = parent_holds_custody,
      claim_winner' = claim_winner,
      active_claimants' = active_claimants,
      current_epoch' = current_epoch,
      observer_floor' = observer_floor,
      w1_commit_epoch' = w1_commit_epoch,
      w2_commit_epoch' = w2_commit_epoch,
      orphaned_parent_custody' = orphaned_parent_custody,
      dual_claim_violation' = dual_claim_violation,
    }
  }

  action step = any {
    parent_activate,
    worker_weak_cas_spurious_fail,
    w1_claim,
    w2_claim,
    winner_complete,
    stale_worker_commit_attempt,
  }

  val inv_custody = not(orphaned_parent_custody) and (activation_word != 1 or parent_holds_custody)
  val inv_single_claim = not(dual_claim_violation) and (active_claimants <= 1)
  val inv_floor = not(stale_commit_accepted)
  val inv_ownership_trait =
    (activation_word != 0) implies ownership_transfer_inv(
      activation_word == 1,
      parent_holds_custody,
      active_claimants,
      dual_claim_violation or orphaned_parent_custody
    )
  val inv_all = inv_custody and inv_single_claim and inv_floor and inv_ownership_trait
}
