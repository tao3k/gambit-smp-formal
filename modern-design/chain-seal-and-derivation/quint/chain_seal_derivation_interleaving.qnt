// Zero-Mirror Quint interleaving spec for chain sealing & derivation receipts.
// Complements unbounded Lean 4 proofs in ChainSealDerivationLaws.lean.
//
// Red-team mutants verified to fail (`[NEG-CAUGHT]`):
//   1. `require_prefix_and_defer_before_suffix = false` -> suffix certified before prefix/deferred drain
//   2. `forbid_seal_after_capacity_fail = false` -> terminal seal accepted despite capacity failure
//   3. `require_terminal_before_retag = false` -> root retagged before terminal seal completes

module chain_seal_derivation_interleaving {
  val require_prefix_and_defer_before_suffix = true
  val forbid_seal_after_capacity_fail = true
  val require_terminal_before_retag = true

  val CHAIN_LEN = 2
  val MAX_DEFER = 2

  var reserved: bool
  var copy_init: bool
  var deferred: int
  var pub_deferred: int
  var pub_prefix: int
  var suffix_cert: bool
  var terminal_sealed: bool
  var cap_failed: bool
  var root_retagged: bool

  action init = all {
    reserved' = false,
    copy_init' = false,
    deferred' = 0,
    pub_deferred' = 0,
    pub_prefix' = 0,
    suffix_cert' = false,
    terminal_sealed' = false,
    cap_failed' = false,
    root_retagged' = false,
  }

  action do_reserve = all {
    not(reserved),
    reserved' = true,
    copy_init' = copy_init,
    deferred' = deferred,
    pub_deferred' = pub_deferred,
    pub_prefix' = pub_prefix,
    suffix_cert' = suffix_cert,
    terminal_sealed' = terminal_sealed,
    cap_failed' = cap_failed,
    root_retagged' = root_retagged,
  }

  action do_init_copy = all {
    reserved,
    not(copy_init),
    copy_init' = true,
    reserved' = reserved,
    deferred' = deferred,
    pub_deferred' = pub_deferred,
    pub_prefix' = pub_prefix,
    suffix_cert' = suffix_cert,
    terminal_sealed' = terminal_sealed,
    cap_failed' = cap_failed,
    root_retagged' = root_retagged,
  }

  action do_defer_chunk = all {
    copy_init,
    not(suffix_cert),
    not(cap_failed),
    deferred < MAX_DEFER,
    deferred' = deferred + 1,
    reserved' = reserved,
    copy_init' = copy_init,
    pub_deferred' = pub_deferred,
    pub_prefix' = pub_prefix,
    suffix_cert' = suffix_cert,
    terminal_sealed' = terminal_sealed,
    cap_failed' = cap_failed,
    root_retagged' = root_retagged,
  }

  action do_publish_deferred = all {
    pub_deferred < deferred,
    not(cap_failed),
    pub_deferred' = pub_deferred + 1,
    reserved' = reserved,
    copy_init' = copy_init,
    deferred' = deferred,
    pub_prefix' = pub_prefix,
    suffix_cert' = suffix_cert,
    terminal_sealed' = terminal_sealed,
    cap_failed' = cap_failed,
    root_retagged' = root_retagged,
  }

  action do_publish_prefix = all {
    copy_init,
    pub_prefix < CHAIN_LEN,
    not(cap_failed),
    pub_prefix' = pub_prefix + 1,
    reserved' = reserved,
    copy_init' = copy_init,
    deferred' = deferred,
    pub_deferred' = pub_deferred,
    suffix_cert' = suffix_cert,
    terminal_sealed' = terminal_sealed,
    cap_failed' = cap_failed,
    root_retagged' = root_retagged,
  }

  action do_certify_suffix = all {
    copy_init,
    not(suffix_cert),
    if (forbid_seal_after_capacity_fail) not(cap_failed) else true,
    if (require_prefix_and_defer_before_suffix)
      (pub_prefix == CHAIN_LEN and pub_deferred == deferred)
    else true,
    suffix_cert' = true,
    reserved' = reserved,
    copy_init' = copy_init,
    deferred' = deferred,
    pub_deferred' = pub_deferred,
    pub_prefix' = pub_prefix,
    terminal_sealed' = terminal_sealed,
    cap_failed' = cap_failed,
    root_retagged' = root_retagged,
  }

  action do_seal_terminal = all {
    suffix_cert,
    not(terminal_sealed),
    if (forbid_seal_after_capacity_fail) not(cap_failed) else true,
    terminal_sealed' = true,
    reserved' = reserved,
    copy_init' = copy_init,
    deferred' = deferred,
    pub_deferred' = pub_deferred,
    pub_prefix' = pub_prefix,
    suffix_cert' = suffix_cert,
    cap_failed' = cap_failed,
    root_retagged' = root_retagged,
  }

  action do_fail_capacity = all {
    not(suffix_cert),
    not(terminal_sealed),
    not(cap_failed),
    cap_failed' = true,
    reserved' = reserved,
    copy_init' = copy_init,
    deferred' = deferred,
    pub_deferred' = pub_deferred,
    pub_prefix' = pub_prefix,
    suffix_cert' = suffix_cert,
    terminal_sealed' = terminal_sealed,
    root_retagged' = root_retagged,
  }

  action do_retag_root = all {
    if (require_terminal_before_retag) terminal_sealed else copy_init,
    not(root_retagged),
    root_retagged' = true,
    reserved' = reserved,
    copy_init' = copy_init,
    deferred' = deferred,
    pub_deferred' = pub_deferred,
    pub_prefix' = pub_prefix,
    suffix_cert' = suffix_cert,
    terminal_sealed' = terminal_sealed,
    cap_failed' = cap_failed,
  }

  action stutter = all {
    reserved' = reserved,
    copy_init' = copy_init,
    deferred' = deferred,
    pub_deferred' = pub_deferred,
    pub_prefix' = pub_prefix,
    suffix_cert' = suffix_cert,
    terminal_sealed' = terminal_sealed,
    cap_failed' = cap_failed,
    root_retagged' = root_retagged,
  }

  action step = any {
    do_reserve,
    do_init_copy,
    do_defer_chunk,
    do_publish_deferred,
    do_publish_prefix,
    do_certify_suffix,
    do_seal_terminal,
    do_fail_capacity,
    do_retag_root,
    stutter,
  }

  val inv_suffix_drained = suffix_cert implies (
    copy_init and pub_prefix == CHAIN_LEN and pub_deferred == deferred and not(cap_failed)
  )
  val inv_terminal_consistent = terminal_sealed implies (suffix_cert and not(cap_failed))
  val inv_retag_requires_terminal = root_retagged implies terminal_sealed
  val inv_bounds = pub_deferred <= deferred and pub_prefix <= CHAIN_LEN

  val inv_all = and {
    inv_suffix_drained,
    inv_terminal_consistent,
    inv_retag_requires_terminal,
    inv_bounds,
  }
}
