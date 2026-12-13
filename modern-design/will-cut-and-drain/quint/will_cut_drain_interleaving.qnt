// Finite-state interleaving model for Managed Will-Cut Consensus & Cleanup-Ingress Drain:
// models two concurrent GC workers A and B racing with strong/weak marking across a
// managed will-cut classification epoch and subsequent will-drain execution.
//
// Red-team mutant toggles:
//   val require_cut_before_worker_decision = true
//   val prevent_weak_mark_after_cut = true
//   val require_cut_closed_before_drain = true

module will_cut_drain_interleaving {
  val require_cut_before_worker_decision = true
  val prevent_weak_mark_after_cut = true
  val require_cut_closed_before_drain = true

  var strong_marked: bool
  var weak_marked: bool
  var cut_classified: bool
  var cut_alive: bool
  var worker_a_decided: bool
  var worker_a_alive: bool
  var worker_b_decided: bool
  var worker_b_alive: bool
  var drained: bool

  action init = all {
    strong_marked' = false,
    weak_marked' = false,
    cut_classified' = false,
    cut_alive' = false,
    worker_a_decided' = false,
    worker_a_alive' = false,
    worker_b_decided' = false,
    worker_b_alive' = false,
    drained' = false,
  }

  action mark_strong = all {
    not(cut_classified),
    not(strong_marked),
    strong_marked' = true,
    weak_marked' = weak_marked,
    cut_classified' = cut_classified,
    cut_alive' = cut_alive,
    worker_a_decided' = worker_a_decided, worker_a_alive' = worker_a_alive,
    worker_b_decided' = worker_b_decided, worker_b_alive' = worker_b_alive,
    drained' = drained,
  }

  action classify_cut = all {
    not(cut_classified),
    cut_classified' = true,
    cut_alive' = strong_marked,
    strong_marked' = strong_marked,
    weak_marked' = weak_marked,
    worker_a_decided' = worker_a_decided, worker_a_alive' = worker_a_alive,
    worker_b_decided' = worker_b_decided, worker_b_alive' = worker_b_alive,
    drained' = drained,
  }

  // Weak-mark phase (e.g. reviving testator for finalizer): must NOT corrupt cut_alive
  action weak_mark_for_will = all {
    not(weak_marked),
    if (prevent_weak_mark_after_cut) cut_classified else true,
    weak_marked' = true,
    // Under mutant prevent_weak_mark_after_cut=false, weak mark mutates strong_marked before/during cut!
    strong_marked' = if (prevent_weak_mark_after_cut) strong_marked else true,
    cut_classified' = cut_classified,
    cut_alive' = cut_alive,
    worker_a_decided' = worker_a_decided, worker_a_alive' = worker_a_alive,
    worker_b_decided' = worker_b_decided, worker_b_alive' = worker_b_alive,
    drained' = drained,
  }

  action worker_a_decide = all {
    not(worker_a_decided),
    if (require_cut_before_worker_decision) cut_classified else true,
    worker_a_decided' = true,
    worker_a_alive' = if (require_cut_before_worker_decision) cut_alive else strong_marked,
    strong_marked' = strong_marked,
    weak_marked' = weak_marked,
    cut_classified' = cut_classified,
    cut_alive' = cut_alive,
    worker_b_decided' = worker_b_decided, worker_b_alive' = worker_b_alive,
    drained' = drained,
  }

  action worker_b_decide = all {
    not(worker_b_decided),
    if (require_cut_before_worker_decision) cut_classified else true,
    worker_b_decided' = true,
    worker_b_alive' = if (require_cut_before_worker_decision) cut_alive else strong_marked,
    strong_marked' = strong_marked,
    weak_marked' = weak_marked,
    cut_classified' = cut_classified,
    cut_alive' = cut_alive,
    worker_a_decided' = worker_a_decided, worker_a_alive' = worker_a_alive,
    drained' = drained,
  }

  action drain_wills = all {
    not(drained),
    if (require_cut_closed_before_drain) (cut_classified and worker_a_decided and worker_b_decided)
    else true,
    drained' = true,
    strong_marked' = strong_marked,
    weak_marked' = weak_marked,
    cut_classified' = cut_classified,
    cut_alive' = cut_alive,
    worker_a_decided' = worker_a_decided, worker_a_alive' = worker_a_alive,
    worker_b_decided' = worker_b_decided, worker_b_alive' = worker_b_alive,
  }

  action stutter = all {
    drained,
    strong_marked' = strong_marked,
    weak_marked' = weak_marked,
    cut_classified' = cut_classified,
    cut_alive' = cut_alive,
    worker_a_decided' = worker_a_decided, worker_a_alive' = worker_a_alive,
    worker_b_decided' = worker_b_decided, worker_b_alive' = worker_b_alive,
    drained' = drained,
  }

  action step = any {
    mark_strong,
    classify_cut,
    weak_mark_for_will,
    worker_a_decide,
    worker_b_decide,
    drain_wills,
    stutter,
  }

  // Workers A and B MUST agree on liveness classification
  val inv_worker_unanimity =
    (worker_a_decided and worker_b_decided) implies (worker_a_alive == worker_b_alive)

  // Weak-marking after cut must NEVER corrupt strong_marked or happen before cut
  val inv_weak_mark_isolated_from_cut =
    weak_marked implies (cut_classified and (strong_marked == cut_alive))

  // Draining requires completed cut classification & worker consensus
  val inv_drain_after_cut_consensus =
    drained implies (cut_classified and worker_a_decided and worker_b_decided)

  val inv_all = all {
    inv_worker_unanimity,
    inv_weak_mark_isolated_from_cut,
    inv_drain_after_cut_consensus,
  }
}
