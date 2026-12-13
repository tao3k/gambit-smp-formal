// Quint Multi-Actor Interleaving Model:
// Non-Retiring Inflight Token Handoff & Anchor Retirement.

module nr_inflight_anchor_interleaving {
  val require_sealed_and_drained_before_retire = true
  val require_confirmed_before_release = true
  val forbid_pop_after_seal_or_retire = true

  var escrow_prepared: bool
  var escrow_sealed: bool
  var popped_nodes: int       // 0..2
  var inflight_tokens: int    // 0..2
  var confirmed_tokens: int   // 0..2
  var released_nodes: int     // 0..2
  var anchor_retired: bool

  action init = all {
    escrow_prepared' = false,
    escrow_sealed' = false,
    popped_nodes' = 0,
    inflight_tokens' = 0,
    confirmed_tokens' = 0,
    released_nodes' = 0,
    anchor_retired' = false,
  }

  action prepare_escrow = all {
    not(escrow_prepared),
    escrow_prepared' = true,
    escrow_sealed' = escrow_sealed, popped_nodes' = popped_nodes,
    inflight_tokens' = inflight_tokens, confirmed_tokens' = confirmed_tokens,
    released_nodes' = released_nodes, anchor_retired' = anchor_retired,
  }

  action pop_node = all {
    escrow_prepared, popped_nodes < 2,
    if (forbid_pop_after_seal_or_retire) (not(escrow_sealed) and not(anchor_retired)) else true,
    popped_nodes' = popped_nodes + 1,
    escrow_prepared' = escrow_prepared, escrow_sealed' = escrow_sealed,
    inflight_tokens' = inflight_tokens, confirmed_tokens' = confirmed_tokens,
    released_nodes' = released_nodes, anchor_retired' = anchor_retired,
  }

  action begin_token = all {
    not(anchor_retired), inflight_tokens < popped_nodes,
    inflight_tokens' = inflight_tokens + 1,
    escrow_prepared' = escrow_prepared, escrow_sealed' = escrow_sealed,
    popped_nodes' = popped_nodes, confirmed_tokens' = confirmed_tokens,
    released_nodes' = released_nodes, anchor_retired' = anchor_retired,
  }

  action confirm_token = all {
    confirmed_tokens < inflight_tokens,
    confirmed_tokens' = confirmed_tokens + 1,
    escrow_prepared' = escrow_prepared, escrow_sealed' = escrow_sealed,
    popped_nodes' = popped_nodes, inflight_tokens' = inflight_tokens,
    released_nodes' = released_nodes, anchor_retired' = anchor_retired,
  }

  action release_node = all {
    released_nodes < popped_nodes,
    if (require_confirmed_before_release) (released_nodes < confirmed_tokens) else true,
    released_nodes' = released_nodes + 1,
    escrow_prepared' = escrow_prepared, escrow_sealed' = escrow_sealed,
    popped_nodes' = popped_nodes, inflight_tokens' = inflight_tokens,
    confirmed_tokens' = confirmed_tokens, anchor_retired' = anchor_retired,
  }

  action seal_escrow = all {
    escrow_prepared, not(escrow_sealed),
    escrow_sealed' = true,
    escrow_prepared' = escrow_prepared, popped_nodes' = popped_nodes,
    inflight_tokens' = inflight_tokens, confirmed_tokens' = confirmed_tokens,
    released_nodes' = released_nodes, anchor_retired' = anchor_retired,
  }

  action retire_anchor = all {
    not(anchor_retired),
    if (require_sealed_and_drained_before_retire) (
      escrow_sealed and confirmed_tokens == inflight_tokens and released_nodes == popped_nodes
    ) else true,
    anchor_retired' = true,
    escrow_prepared' = escrow_prepared, escrow_sealed' = escrow_sealed,
    popped_nodes' = popped_nodes, inflight_tokens' = inflight_tokens,
    confirmed_tokens' = confirmed_tokens, released_nodes' = released_nodes,
  }

  action stutter = all {
    escrow_prepared' = escrow_prepared, escrow_sealed' = escrow_sealed,
    popped_nodes' = popped_nodes, inflight_tokens' = inflight_tokens,
    confirmed_tokens' = confirmed_tokens, released_nodes' = released_nodes,
    anchor_retired' = anchor_retired,
  }

  action step = any {
    prepare_escrow, pop_node, begin_token, confirm_token,
    release_node, seal_escrow, retire_anchor, stutter,
  }

  val inv_order = released_nodes <= confirmed_tokens and confirmed_tokens <= inflight_tokens and inflight_tokens <= popped_nodes
  val inv_retire_clean = anchor_retired implies (escrow_sealed and confirmed_tokens == inflight_tokens and released_nodes == popped_nodes)
  val inv_all = inv_order and inv_retire_clean
}
