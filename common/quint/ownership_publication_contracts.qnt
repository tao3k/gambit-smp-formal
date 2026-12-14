// Multi-actor interleaving contract for the Lifecycle Architecture Traits:
//   1. Exclusive ownership transfer
//   2. Monotonic 3-state publication with rollback
//   3. Reference-counted reclamation
// Imports shared architectural invariants from `./architecture_traits`.
module ownership_publication_contracts {
  import architecture_traits.* from "./architecture_traits"

  // Mutant switches (all true in positive specification)
  val enforce_atomic_claim = true
  val enforce_once_init_cas = true
  val enforce_refcount_drain = true

  // Exclusive ownership transfer state
  var claimable: bool
  var payload_live: bool
  var claim_count: int
  var null_call: bool

  // Monotonic 3-state publication state
  var pub_phase: int
  var active_init: int
  var ever_published: bool

  // Reference-counted reclamation state
  var base_alive: bool
  var borrows: int
  var reclaimed: bool
  var reclaim_count: int
  var uaf: bool

  action init = all {
    claimable' = true,
    payload_live' = true,
    claim_count' = 0,
    null_call' = false,
    pub_phase' = 0,
    active_init' = 0,
    ever_published' = false,
    base_alive' = true,
    borrows' = 0,
    reclaimed' = false,
    reclaim_count' = 0,
    uaf' = false,
  }

  action ownership_claim_step = all {
    claimable or not(enforce_atomic_claim),
    claimable' = false,
    payload_live' = false,
    claim_count' = claim_count + 1,
    null_call' = (null_call or not(payload_live)),
    pub_phase' = pub_phase, active_init' = active_init, ever_published' = ever_published,
    base_alive' = base_alive, borrows' = borrows, reclaimed' = reclaimed,
    reclaim_count' = reclaim_count, uaf' = uaf,
  }

  action publication_begin_step = all {
    (pub_phase == 0) or (not(enforce_once_init_cas) and pub_phase == 1),
    pub_phase' = 1,
    active_init' = active_init + 1,
    ever_published' = ever_published,
    claimable' = claimable, payload_live' = payload_live,
    claim_count' = claim_count, null_call' = null_call,
    base_alive' = base_alive, borrows' = borrows, reclaimed' = reclaimed,
    reclaim_count' = reclaim_count, uaf' = uaf,
  }

  action publication_finish_step = {
    nondet succeeded = Set(true, false).oneOf()
    all {
      pub_phase == 1,
      pub_phase' = if (succeeded) 2 else 0,
      active_init' = if (active_init > 0) active_init - 1 else 0,
      ever_published' = (ever_published or succeeded),
      claimable' = claimable, payload_live' = payload_live,
      claim_count' = claim_count, null_call' = null_call,
      base_alive' = base_alive, borrows' = borrows, reclaimed' = reclaimed,
      reclaim_count' = reclaim_count, uaf' = uaf,
    }
  }

  action refcount_retain_step = all {
    not(reclaimed),
    borrows < 2,
    borrows' = borrows + 1,
    base_alive' = base_alive, reclaimed' = reclaimed,
    reclaim_count' = reclaim_count, uaf' = uaf,
    claimable' = claimable, payload_live' = payload_live,
    claim_count' = claim_count, null_call' = null_call,
    pub_phase' = pub_phase, active_init' = active_init, ever_published' = ever_published,
  }

  action refcount_drop_base_step = all {
    base_alive,
    base_alive' = false,
    borrows' = borrows,
    reclaimed' = if (borrows == 0 or not(enforce_refcount_drain)) true else reclaimed,
    reclaim_count' = if (borrows == 0 or not(enforce_refcount_drain)) reclaim_count + 1 else reclaim_count,
    uaf' = (uaf or (not(enforce_refcount_drain) and borrows > 0)),
    claimable' = claimable, payload_live' = payload_live,
    claim_count' = claim_count, null_call' = null_call,
    pub_phase' = pub_phase, active_init' = active_init, ever_published' = ever_published,
  }

  action refcount_drop_borrow_step = all {
    borrows > 0,
    val last = (not(base_alive) and borrows == 1)
    all {
      borrows' = borrows - 1,
      base_alive' = base_alive,
      reclaimed' = if (last) true else reclaimed,
      reclaim_count' = if (last) reclaim_count + 1 else reclaim_count,
      uaf' = (uaf or reclaimed),
      claimable' = claimable, payload_live' = payload_live,
      claim_count' = claim_count, null_call' = null_call,
      pub_phase' = pub_phase, active_init' = active_init, ever_published' = ever_published,
    }
  }

  action step = any {
    ownership_claim_step,
    publication_begin_step,
    publication_finish_step,
    refcount_retain_step,
    refcount_drop_base_step,
    refcount_drop_borrow_step,
  }

  val inv_all = all {
    ownership_transfer_inv(claimable, payload_live, claim_count, null_call),
    monotonic_publication_inv(pub_phase, active_init, ever_published),
    refcount_reclamation_inv(base_alive, borrows, reclaimed, reclaim_count, uaf),
  }
}
