// Escrow Critical-Tail & Copy Custody Interleaving (Zero-Mirror Quint)
//
// Models concurrent slot claims, unpublished releases, known/unknown registration,
// reconciliation, escrow pops, escape tokens, and copy custody reclaim with 3 mutants.

module escrow_critical_tail_interleaving {
  val forbid_release_published = true
  val require_reconcile_before_pop = true
  val require_zero_tokens_before_reclaim = true

  val CAP = 3

  var free_slots: int
  var unpub_slots: int
  var reg_slots: int
  var unknown_pending: int
  var escape_tokens: int
  var copy_reclaimed: bool
  var released_published: bool
  var popped_unreconciled: bool
  var reclaimed_with_escape: bool

  action init = all {
    free_slots' = CAP,
    unpub_slots' = 0,
    reg_slots' = 0,
    unknown_pending' = 0,
    escape_tokens' = 0,
    copy_reclaimed' = false,
    released_published' = false,
    popped_unreconciled' = false,
    reclaimed_with_escape' = false,
  }

  action claim_slot = all {
    free_slots > 0,
    not(copy_reclaimed),
    free_slots' = free_slots - 1,
    unpub_slots' = unpub_slots + 1,
    reg_slots' = reg_slots,
    unknown_pending' = unknown_pending,
    escape_tokens' = escape_tokens,
    copy_reclaimed' = copy_reclaimed,
    released_published' = released_published,
    popped_unreconciled' = popped_unreconciled,
    reclaimed_with_escape' = reclaimed_with_escape,
  }

  action release_unpublished = all {
    if (forbid_release_published) (unpub_slots > 0) else (unpub_slots > 0 or reg_slots > 0),
    unpub_slots' = if (unpub_slots > 0) unpub_slots - 1 else unpub_slots,
    reg_slots' = if (unpub_slots > 0) reg_slots else reg_slots - 1,
    free_slots' = free_slots + 1,
    released_published' = (released_published or (unpub_slots == 0)),
    unknown_pending' = unknown_pending,
    escape_tokens' = escape_tokens,
    copy_reclaimed' = copy_reclaimed,
    popped_unreconciled' = popped_unreconciled,
    reclaimed_with_escape' = reclaimed_with_escape,
  }

  action register_unknown = all {
    unpub_slots > 0,
    not(copy_reclaimed),
    unpub_slots' = unpub_slots - 1,
    reg_slots' = reg_slots + 1,
    unknown_pending' = unknown_pending + 1,
    free_slots' = free_slots,
    escape_tokens' = escape_tokens,
    copy_reclaimed' = copy_reclaimed,
    released_published' = released_published,
    popped_unreconciled' = popped_unreconciled,
    reclaimed_with_escape' = reclaimed_with_escape,
  }

  action reconcile_unknown = all {
    unknown_pending > 0,
    unknown_pending' = unknown_pending - 1,
    free_slots' = free_slots,
    unpub_slots' = unpub_slots,
    reg_slots' = reg_slots,
    escape_tokens' = escape_tokens,
    copy_reclaimed' = copy_reclaimed,
    released_published' = released_published,
    popped_unreconciled' = popped_unreconciled,
    reclaimed_with_escape' = reclaimed_with_escape,
  }

  action pop_known_escrow = all {
    reg_slots > 0,
    if (require_reconcile_before_pop) (unknown_pending == 0) else true,
    reg_slots' = reg_slots - 1,
    free_slots' = free_slots + 1,
    popped_unreconciled' = (popped_unreconciled or (unknown_pending > 0)),
    unpub_slots' = unpub_slots,
    unknown_pending' = unknown_pending,
    escape_tokens' = escape_tokens,
    copy_reclaimed' = copy_reclaimed,
    released_published' = released_published,
    reclaimed_with_escape' = reclaimed_with_escape,
  }

  action mint_escape_token = all {
    not(copy_reclaimed),
    escape_tokens < 2,
    escape_tokens' = escape_tokens + 1,
    free_slots' = free_slots,
    unpub_slots' = unpub_slots,
    reg_slots' = reg_slots,
    unknown_pending' = unknown_pending,
    copy_reclaimed' = copy_reclaimed,
    released_published' = released_published,
    popped_unreconciled' = popped_unreconciled,
    reclaimed_with_escape' = reclaimed_with_escape,
  }

  action settle_escape_token = all {
    escape_tokens > 0,
    escape_tokens' = escape_tokens - 1,
    free_slots' = free_slots,
    unpub_slots' = unpub_slots,
    reg_slots' = reg_slots,
    unknown_pending' = unknown_pending,
    copy_reclaimed' = copy_reclaimed,
    released_published' = released_published,
    popped_unreconciled' = popped_unreconciled,
    reclaimed_with_escape' = reclaimed_with_escape,
  }

  action reclaim_copy = all {
    not(copy_reclaimed),
    reg_slots == 0,
    if (require_zero_tokens_before_reclaim) (escape_tokens == 0) else true,
    copy_reclaimed' = true,
    reclaimed_with_escape' = (reclaimed_with_escape or (escape_tokens > 0)),
    free_slots' = free_slots,
    unpub_slots' = unpub_slots,
    reg_slots' = reg_slots,
    unknown_pending' = unknown_pending,
    escape_tokens' = escape_tokens,
    released_published' = released_published,
    popped_unreconciled' = popped_unreconciled,
  }

  action stutter = all {
    free_slots' = free_slots,
    unpub_slots' = unpub_slots,
    reg_slots' = reg_slots,
    unknown_pending' = unknown_pending,
    escape_tokens' = escape_tokens,
    copy_reclaimed' = copy_reclaimed,
    released_published' = released_published,
    popped_unreconciled' = popped_unreconciled,
    reclaimed_with_escape' = reclaimed_with_escape,
  }

  action step = any {
    claim_slot,
    release_unpublished,
    register_unknown,
    reconcile_unknown,
    pop_known_escrow,
    mint_escape_token,
    settle_escape_token,
    reclaim_copy,
    stutter,
  }

  val inv_all = and {
    not(released_published),
    not(popped_unreconciled),
    not(reclaimed_with_escape),
    free_slots + unpub_slots + reg_slots == CAP,
    unknown_pending <= reg_slots,
  }
}
