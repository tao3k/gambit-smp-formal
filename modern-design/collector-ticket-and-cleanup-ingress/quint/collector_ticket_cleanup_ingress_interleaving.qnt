// Multi-actor interleaving model for collector FIFO ticket claim,
// cleanup-ingress retirement gating, and detachment certificate validation.

module collector_ticket_cleanup_ingress_interleaving {
  val retire_requires_zero_debt = true
  val free_requires_valid_cert = true
  val serve_checks_head_bound = true

  var serving: int
  var ticket_head: int
  var outer: int
  var child: int
  var result_debt: int
  var retired: bool
  var layout: int
  var cert_layout: int
  var active: int
  var freed: bool

  action init: bool = all {
    serving' = 0,
    ticket_head' = 0,
    outer' = 1,
    child' = 1,
    result_debt' = 1,
    retired' = false,
    layout' = 1,
    cert_layout' = 0,
    active' = 1,
    freed' = false,
  }

  action claim_ticket: bool = all {
    ticket_head < 2,
    ticket_head' = ticket_head + 1,
    serving' = serving, outer' = outer, child' = child, result_debt' = result_debt,
    retired' = retired, layout' = layout, cert_layout' = cert_layout, active' = active, freed' = freed,
  }

  action serve_ticket: bool = all {
    if (serve_checks_head_bound) { serving < ticket_head } else { serving < 2 },
    serving' = serving + 1,
    ticket_head' = ticket_head, outer' = outer, child' = child, result_debt' = result_debt,
    retired' = retired, layout' = layout, cert_layout' = cert_layout, active' = active, freed' = freed,
  }

  action settle_child: bool = all {
    child > 0,
    child' = 0,
    serving' = serving, ticket_head' = ticket_head, outer' = outer, result_debt' = result_debt,
    retired' = retired, layout' = layout, cert_layout' = cert_layout, active' = active, freed' = freed,
  }

  action settle_outer: bool = all {
    outer > 0,
    child == 0,
    outer' = 0,
    serving' = serving, ticket_head' = ticket_head, child' = child, result_debt' = result_debt,
    retired' = retired, layout' = layout, cert_layout' = cert_layout, active' = active, freed' = freed,
  }

  action pay_debt: bool = all {
    result_debt > 0,
    result_debt' = 0,
    serving' = serving, ticket_head' = ticket_head, outer' = outer, child' = child,
    retired' = retired, layout' = layout, cert_layout' = cert_layout, active' = active, freed' = freed,
  }

  action retire_ingress: bool = all {
    not(retired),
    outer == 0,
    child == 0,
    if (retire_requires_zero_debt) { result_debt == 0 } else { true },
    retired' = true,
    serving' = serving, ticket_head' = ticket_head, outer' = outer, child' = child, result_debt' = result_debt,
    layout' = layout, cert_layout' = cert_layout, active' = active, freed' = freed,
  }

  action drain_active: bool = all {
    active > 0,
    active' = 0,
    serving' = serving, ticket_head' = ticket_head, outer' = outer, child' = child, result_debt' = result_debt,
    retired' = retired, layout' = layout, cert_layout' = cert_layout, freed' = freed,
  }

  action issue_cert: bool = all {
    active == 0,
    cert_layout != layout,
    cert_layout' = layout,
    serving' = serving, ticket_head' = ticket_head, outer' = outer, child' = child, result_debt' = result_debt,
    retired' = retired, layout' = layout, active' = active, freed' = freed,
  }

  action free_detached: bool = all {
    not(freed),
    if (free_requires_valid_cert) {
      cert_layout == layout and active == 0
    } else {
      true
    },
    freed' = true,
    serving' = serving, ticket_head' = ticket_head, outer' = outer, child' = child, result_debt' = result_debt,
    retired' = retired, layout' = layout, cert_layout' = cert_layout, active' = active,
  }

  action step: bool = any {
    claim_ticket,
    serve_ticket,
    settle_child,
    settle_outer,
    pay_debt,
    retire_ingress,
    drain_active,
    issue_cert,
    free_detached,
  }

  val inv_all: bool = and {
    serving <= ticket_head,
    (child > 0) implies (outer > 0),
    retired implies (outer == 0 and child == 0 and result_debt == 0),
    freed implies (cert_layout == layout and active == 0),
  }
}
