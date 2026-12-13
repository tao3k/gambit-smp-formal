// Delayed-Ledger Weak-Phase Accounting & Settlement Interleaving (Zero-Mirror Quint)
//
// Models concurrent weak-phase delayed ledger acceptance, sealing, receipt
// publication, parent/child settlement, and root closure with 3 red-team mutants.

module delayed_ledger_interleaving {
  val require_weak_open_for_accept = true
  val require_seal_before_observe = true
  val require_all_settled_before_close = true

  var strong_frozen: bool
  var weak_open: bool
  var ledger_sealed: bool
  var receipts_published: bool
  var roots_closed: bool
  var accepted: int
  var claimed: int
  var settled: int
  var observed_unsealed: bool
  var premature_accept: bool
  var closed_with_open_child: bool

  action init = all {
    strong_frozen' = false,
    weak_open' = false,
    ledger_sealed' = false,
    receipts_published' = false,
    roots_closed' = false,
    accepted' = 0,
    claimed' = 0,
    settled' = 0,
    observed_unsealed' = false,
    premature_accept' = false,
    closed_with_open_child' = false,
  }

  action freeze_strong = all {
    not(strong_frozen),
    strong_frozen' = true,
    weak_open' = weak_open,
    ledger_sealed' = ledger_sealed,
    receipts_published' = receipts_published,
    roots_closed' = roots_closed,
    accepted' = accepted,
    claimed' = claimed,
    settled' = settled,
    observed_unsealed' = observed_unsealed,
    premature_accept' = premature_accept,
    closed_with_open_child' = closed_with_open_child,
  }

  action open_weak = all {
    strong_frozen,
    not(weak_open),
    not(roots_closed),
    weak_open' = true,
    strong_frozen' = strong_frozen,
    ledger_sealed' = ledger_sealed,
    receipts_published' = receipts_published,
    roots_closed' = roots_closed,
    accepted' = accepted,
    claimed' = claimed,
    settled' = settled,
    observed_unsealed' = observed_unsealed,
    premature_accept' = premature_accept,
    closed_with_open_child' = closed_with_open_child,
  }

  action accept_delayed = all {
    if (require_weak_open_for_accept) weak_open else true,
    not(ledger_sealed),
    accepted < 3,
    accepted' = accepted + 1,
    premature_accept' = (premature_accept or not(weak_open)),
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    ledger_sealed' = ledger_sealed,
    receipts_published' = receipts_published,
    roots_closed' = roots_closed,
    claimed' = claimed,
    settled' = settled,
    observed_unsealed' = observed_unsealed,
    closed_with_open_child' = closed_with_open_child,
  }

  action seal_ledger = all {
    weak_open,
    not(ledger_sealed),
    ledger_sealed' = true,
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    receipts_published' = receipts_published,
    roots_closed' = roots_closed,
    accepted' = accepted,
    claimed' = claimed,
    settled' = settled,
    observed_unsealed' = observed_unsealed,
    premature_accept' = premature_accept,
    closed_with_open_child' = closed_with_open_child,
  }

  action publish_and_observe_receipt = all {
    if (require_seal_before_observe) ledger_sealed else weak_open,
    not(receipts_published),
    receipts_published' = true,
    observed_unsealed' = (observed_unsealed or not(ledger_sealed)),
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    ledger_sealed' = ledger_sealed,
    roots_closed' = roots_closed,
    accepted' = accepted,
    claimed' = claimed,
    settled' = settled,
    premature_accept' = premature_accept,
    closed_with_open_child' = closed_with_open_child,
  }

  action claim_child = all {
    receipts_published,
    claimed < accepted,
    claimed' = claimed + 1,
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    ledger_sealed' = ledger_sealed,
    receipts_published' = receipts_published,
    roots_closed' = roots_closed,
    accepted' = accepted,
    settled' = settled,
    observed_unsealed' = observed_unsealed,
    premature_accept' = premature_accept,
    closed_with_open_child' = closed_with_open_child,
  }

  action settle_child = all {
    receipts_published,
    settled < claimed,
    settled' = settled + 1,
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    ledger_sealed' = ledger_sealed,
    receipts_published' = receipts_published,
    roots_closed' = roots_closed,
    accepted' = accepted,
    claimed' = claimed,
    observed_unsealed' = observed_unsealed,
    premature_accept' = premature_accept,
    closed_with_open_child' = closed_with_open_child,
  }

  action close_roots = all {
    receipts_published,
    not(roots_closed),
    if (require_all_settled_before_close) (settled == accepted) else true,
    roots_closed' = true,
    closed_with_open_child' = (closed_with_open_child or (settled != accepted)),
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    ledger_sealed' = ledger_sealed,
    receipts_published' = receipts_published,
    accepted' = accepted,
    claimed' = claimed,
    settled' = settled,
    observed_unsealed' = observed_unsealed,
    premature_accept' = premature_accept,
  }

  action stutter = all {
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    ledger_sealed' = ledger_sealed,
    receipts_published' = receipts_published,
    roots_closed' = roots_closed,
    accepted' = accepted,
    claimed' = claimed,
    settled' = settled,
    observed_unsealed' = observed_unsealed,
    premature_accept' = premature_accept,
    closed_with_open_child' = closed_with_open_child,
  }

  action step = any {
    freeze_strong,
    open_weak,
    accept_delayed,
    seal_ledger,
    publish_and_observe_receipt,
    claim_child,
    settle_child,
    close_roots,
    stutter,
  }

  val inv_all = and {
    not(premature_accept),
    not(observed_unsealed),
    not(closed_with_open_child),
    settled <= claimed,
    claimed <= accepted,
  }
}
