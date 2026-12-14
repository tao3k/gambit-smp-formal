// Finite-state interleaving model for Callback Producer & Carry-Result settlement:
// models root closure, concurrent child landing & cleanup receipts, producer sealing,
// result publication, carry release settlement, and domain retirement.
//
// Red-team mutant toggles:
//   val require_children_landed_to_seal = true
//   val require_sealed_to_publish = true
//   val require_release_settled_to_retire = true

module callback_producer_carry_interleaving {
  import architecture_traits.* from "../../../common/quint/architecture_traits"
  val require_children_landed_to_seal = true
  val require_sealed_to_publish = true
  val require_release_settled_to_retire = true

  var roots_open: bool
  var pending_children: int
  var sealed: bool
  var result_published: bool
  var release_settled: bool
  var domain_retired: bool

  action init = all {
    roots_open' = true,
    pending_children' = 0,
    sealed' = false,
    result_published' = false,
    release_settled' = false,
    domain_retired' = false,
  }

  action dispatch_child = all {
    roots_open,
    pending_children < 2,
    pending_children' = pending_children + 1,
    roots_open' = roots_open,
    sealed' = sealed,
    result_published' = result_published,
    release_settled' = release_settled,
    domain_retired' = domain_retired,
  }

  action child_landed = all {
    pending_children > 0,
    pending_children' = pending_children - 1,
    roots_open' = roots_open,
    sealed' = sealed,
    result_published' = result_published,
    release_settled' = release_settled,
    domain_retired' = domain_retired,
  }

  action close_roots = all {
    roots_open,
    roots_open' = false,
    pending_children' = pending_children,
    sealed' = sealed,
    result_published' = result_published,
    release_settled' = release_settled,
    domain_retired' = domain_retired,
  }

  action seal_producer = all {
    not(roots_open),
    not(sealed),
    if (require_children_landed_to_seal) (pending_children == 0) else true,
    sealed' = true,
    roots_open' = roots_open,
    pending_children' = pending_children,
    result_published' = result_published,
    release_settled' = release_settled,
    domain_retired' = domain_retired,
  }

  action publish_result = all {
    not(result_published),
    if (require_sealed_to_publish) sealed else not(roots_open),
    result_published' = true,
    roots_open' = roots_open,
    pending_children' = pending_children,
    sealed' = sealed,
    release_settled' = release_settled,
    domain_retired' = domain_retired,
  }

  action settle_result_release = all {
    result_published,
    not(release_settled),
    release_settled' = true,
    roots_open' = roots_open,
    pending_children' = pending_children,
    sealed' = sealed,
    result_published' = result_published,
    domain_retired' = domain_retired,
  }

  action retire_domain = all {
    not(domain_retired),
    if (require_release_settled_to_retire) release_settled else result_published,
    domain_retired' = true,
    roots_open' = roots_open,
    pending_children' = pending_children,
    sealed' = sealed,
    result_published' = result_published,
    release_settled' = release_settled,
  }

  action stutter = all {
    domain_retired,
    roots_open' = roots_open,
    pending_children' = pending_children,
    sealed' = sealed,
    result_published' = result_published,
    release_settled' = release_settled,
    domain_retired' = domain_retired,
  }

  action step = any {
    dispatch_child,
    child_landed,
    close_roots,
    seal_producer,
    publish_result,
    settle_result_release,
    retire_domain,
    stutter,
  }

  val inv_seal_requires_quiescent_children =
    safepoint_lock_inv(
      pending_children + (if (roots_open) 1 else 0),
      sealed,
      false
    )

  val inv_publish_requires_seal =
    result_published implies sealed

  val inv_retire_requires_release_settlement =
    domain_retired implies (release_settled and result_published and sealed)

  val inv_all = all {
    inv_seal_requires_quiescent_children,
    inv_publish_requires_seal,
    inv_retire_requires_release_settlement,
  }
}
