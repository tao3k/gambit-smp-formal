// Multi-actor interleaving specification for Catcher Settlement, Escrow & GC Grace
// (inner/outer release ordering, root admission closure, grace ack, descriptor retire).

module catcher_settlement_escrow_interleaving {
  val require_grace_before_descriptor_retire = true
  val require_inner_done_before_outer_commit = true
  val require_admission_closed_before_retire_roots = true

  var inner_refs: int
  var outer_refs: int
  var admission_open: bool
  var roots_retired: bool
  var grace_acked: bool
  var descriptor_live: bool

  var premature_descriptor_retire: bool
  var outer_before_inner: bool
  var roots_retired_while_open: bool

  action init = all {
    inner_refs' = 1,
    outer_refs' = 1,
    admission_open' = true,
    roots_retired' = false,
    grace_acked' = false,
    descriptor_live' = true,
    premature_descriptor_retire' = false,
    outer_before_inner' = false,
    roots_retired_while_open' = false,
  }

  action commit_inner_release = all {
    inner_refs > 0,
    inner_refs' = inner_refs - 1,
    outer_refs' = outer_refs,
    admission_open' = admission_open,
    roots_retired' = roots_retired,
    grace_acked' = grace_acked,
    descriptor_live' = descriptor_live,
    premature_descriptor_retire' = premature_descriptor_retire,
    outer_before_inner' = outer_before_inner,
    roots_retired_while_open' = roots_retired_while_open,
  }

  action commit_outer_release = all {
    outer_refs > 0,
    if (require_inner_done_before_outer_commit) (inner_refs == 0) else true,
    outer_before_inner' = (outer_before_inner or (inner_refs > 0)),
    outer_refs' = outer_refs - 1,
    inner_refs' = inner_refs,
    admission_open' = admission_open,
    roots_retired' = roots_retired,
    grace_acked' = grace_acked,
    descriptor_live' = descriptor_live,
    premature_descriptor_retire' = premature_descriptor_retire,
    roots_retired_while_open' = roots_retired_while_open,
  }

  action close_root_admission = all {
    admission_open,
    admission_open' = false,
    inner_refs' = inner_refs,
    outer_refs' = outer_refs,
    roots_retired' = roots_retired,
    grace_acked' = grace_acked,
    descriptor_live' = descriptor_live,
    premature_descriptor_retire' = premature_descriptor_retire,
    outer_before_inner' = outer_before_inner,
    roots_retired_while_open' = roots_retired_while_open,
  }

  action retire_roots = all {
    not(roots_retired),
    if (require_admission_closed_before_retire_roots) not(admission_open) else true,
    roots_retired_while_open' = (roots_retired_while_open or admission_open),
    roots_retired' = true,
    inner_refs' = inner_refs,
    outer_refs' = outer_refs,
    admission_open' = admission_open,
    grace_acked' = grace_acked,
    descriptor_live' = descriptor_live,
    premature_descriptor_retire' = premature_descriptor_retire,
    outer_before_inner' = outer_before_inner,
  }

  action ack_descriptor_grace = all {
    roots_retired,
    not(grace_acked),
    grace_acked' = true,
    inner_refs' = inner_refs,
    outer_refs' = outer_refs,
    admission_open' = admission_open,
    roots_retired' = roots_retired,
    descriptor_live' = descriptor_live,
    premature_descriptor_retire' = premature_descriptor_retire,
    outer_before_inner' = outer_before_inner,
    roots_retired_while_open' = roots_retired_while_open,
  }

  action retire_descriptor = all {
    descriptor_live,
    if (require_grace_before_descriptor_retire) (grace_acked and inner_refs == 0 and outer_refs == 0) else true,
    premature_descriptor_retire' = (premature_descriptor_retire or not(grace_acked) or (inner_refs > 0) or (outer_refs > 0)),
    descriptor_live' = false,
    inner_refs' = inner_refs,
    outer_refs' = outer_refs,
    admission_open' = admission_open,
    roots_retired' = roots_retired,
    grace_acked' = grace_acked,
    outer_before_inner' = outer_before_inner,
    roots_retired_while_open' = roots_retired_while_open,
  }

  action stutter = all {
    inner_refs' = inner_refs,
    outer_refs' = outer_refs,
    admission_open' = admission_open,
    roots_retired' = roots_retired,
    grace_acked' = grace_acked,
    descriptor_live' = descriptor_live,
    premature_descriptor_retire' = premature_descriptor_retire,
    outer_before_inner' = outer_before_inner,
    roots_retired_while_open' = roots_retired_while_open,
  }

  action step = any {
    commit_inner_release,
    commit_outer_release,
    close_root_admission,
    retire_roots,
    ack_descriptor_grace,
    retire_descriptor,
    stutter,
  }

  val inv_all =
    not(premature_descriptor_retire) and
    not(outer_before_inner) and
    not(roots_retired_while_open) and
    (not(descriptor_live) implies (grace_acked and inner_refs == 0 and outer_refs == 0))
}
