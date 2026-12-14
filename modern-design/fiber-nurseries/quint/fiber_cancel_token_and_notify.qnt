// Protocol (Protocol): Hierarchical Cancellation Token Trees
// (fiber-cancel-token) & Permit-Storing Event Notify (fiber-notify) Formal Model.

module fiber_cancel_token_and_notify {
  // Hierarchical 2-level token tree: root -> childA, childB
  var rootCancelled: bool
  var childACreated: bool
  var childACancelled: bool
  var childADetached: bool
  var childBCancelled: bool

  // Permit-storing fiber-notify state
  var nStored: int      // 0 or 1 coalesced stored permit
  var nWaiters: int     // currently parked waiters (0..3)
  var nTickets: int     // wake tickets for notify-one! (<= nWaiters)
  var nBcastGen: int    // monotonic broadcast generation

  action init: bool = all {
    rootCancelled' = false,
    childACreated' = false,
    childACancelled' = false,
    childADetached' = false,
    childBCancelled' = false,
    nStored' = 0,
    nWaiters' = 0,
    nTickets' = 0,
    nBcastGen' = 0,
  }

  // Create childA from root: if root already cancelled, childA starts cancelled
  action tokCreateChildA: bool = all {
    not(childACreated),
    childACreated' = true,
    childACancelled' = rootCancelled,
    childADetached' = false,
    rootCancelled' = rootCancelled,
    childBCancelled' = childBCancelled,
    nStored' = nStored,
    nWaiters' = nWaiters,
    nTickets' = nTickets,
    nBcastGen' = nBcastGen,
  }

  // Detach childA from root
  action tokDetachChildA: bool = all {
    childACreated,
    not(childADetached),
    childADetached' = true,
    childACreated' = childACreated,
    childACancelled' = childACancelled,
    rootCancelled' = rootCancelled,
    childBCancelled' = childBCancelled,
    nStored' = nStored,
    nWaiters' = nWaiters,
    nTickets' = nTickets,
    nBcastGen' = nBcastGen,
  }

  // Cancel childA only: MUST NOT cancel root or sibling childB
  action tokCancelChildA: bool = all {
    childACreated,
    not(childACancelled),
    childACancelled' = true,
    rootCancelled' = rootCancelled,
    childACreated' = childACreated,
    childADetached' = childADetached,
    childBCancelled' = childBCancelled,
    nStored' = nStored,
    nWaiters' = nWaiters,
    nTickets' = nTickets,
    nBcastGen' = nBcastGen,
  }

  // Cancel root: cascades to all non-detached children (childA if attached, childB)
  action tokCancelRoot: bool = all {
    not(rootCancelled),
    rootCancelled' = true,
    childACancelled' = if (childACreated and not(childADetached)) true else childACancelled,
    childBCancelled' = true,
    childACreated' = childACreated,
    childADetached' = childADetached,
    nStored' = nStored,
    nWaiters' = nWaiters,
    nTickets' = nTickets,
    nBcastGen' = nBcastGen,
  }

  // fiber-notify-one!: grants a ticket if waiters > tickets, else stores coalesced permit (max 1)
  action notifyOne: bool = all {
    if (nTickets < nWaiters) all {
      nTickets' = nTickets + 1,
      nStored' = nStored,
    } else all {
      nTickets' = nTickets,
      nStored' = 1,
    },
    nWaiters' = nWaiters,
    nBcastGen' = nBcastGen,
    rootCancelled' = rootCancelled,
    childACreated' = childACreated,
    childACancelled' = childACancelled,
    childADetached' = childADetached,
    childBCancelled' = childBCancelled,
  }

  // fiber-notify-waiters!: wakes all currently parked waiters without storing a lingering permit
  action notifyWaiters: bool = all {
    if (nWaiters > 0) all {
      nBcastGen' = nBcastGen + 1,
      nWaiters' = 0,
      nTickets' = 0,
    } else all {
      nBcastGen' = nBcastGen,
      nWaiters' = 0,
      nTickets' = 0,
    },
    nStored' = nStored,
    rootCancelled' = rootCancelled,
    childACreated' = childACreated,
    childACancelled' = childACancelled,
    childADetached' = childADetached,
    childBCancelled' = childBCancelled,
  }

  // fiber-notify-wait!: consumes stored permit immediately, else parks as waiter
  action notifyWait: bool = all {
    nWaiters < 3,
    if (nStored == 1) all {
      nStored' = 0,
      nWaiters' = nWaiters,
      nTickets' = nTickets,
    } else all {
      nStored' = 0,
      nWaiters' = nWaiters + 1,
      nTickets' = nTickets,
    },
    nBcastGen' = nBcastGen,
    rootCancelled' = rootCancelled,
    childACreated' = childACreated,
    childACancelled' = childACancelled,
    childADetached' = childADetached,
    childBCancelled' = childBCancelled,
  }

  // Parked waiter consumes a notify-one! ticket and exits
  action notifyConsumeTicket: bool = all {
    nTickets > 0,
    nWaiters > 0,
    nTickets' = nTickets - 1,
    nWaiters' = nWaiters - 1,
    nStored' = nStored,
    nBcastGen' = nBcastGen,
    rootCancelled' = rootCancelled,
    childACreated' = childACreated,
    childACancelled' = childACancelled,
    childADetached' = childADetached,
    childBCancelled' = childBCancelled,
  }

  action step: bool = any {
    tokCreateChildA,
    tokDetachChildA,
    tokCancelChildA,
    tokCancelRoot,
    notifyOne,
    notifyWaiters,
    notifyWait,
    notifyConsumeTicket,
  }

  // Safety Invariants
  val invTokenHierarchy: bool =
    (rootCancelled implies childBCancelled) and
    ((rootCancelled and childACreated and not(childADetached)) implies childACancelled)

  val invNotifyCoalescedAndBounded: bool =
    (nStored == 0 or nStored == 1) and
    nTickets >= 0 and
    nTickets <= nWaiters

  val invAll: bool = and {
    invTokenHierarchy,
    invNotifyCoalescedAndBounded,
  }

  // 5 Unit Tests
  run tokRootCascadeCancelsChildrenTest = {
    init
      .then(tokCreateChildA)
      .then(tokCancelRoot)
      .then(all { assert(rootCancelled and childACancelled and childBCancelled), init })
  }

  run tokChildIsolationDoesNotCancelParentOrSiblingTest = {
    init
      .then(tokCreateChildA)
      .then(tokCancelChildA)
      .then(all { assert(childACancelled and not(rootCancelled) and not(childBCancelled)), init })
  }

  run tokCreateChildAfterCancelStartsCancelledTest = {
    init
      .then(tokCancelRoot)
      .then(tokCreateChildA)
      .then(all { assert(childACreated and childACancelled), init })
  }

  run notifyStoredPermitCoalescesAndConsumesTest = {
    init
      .then(notifyOne)
      .then(notifyOne)         // coalesces to 1 stored permit
      .then(all { assert(nStored == 1 and nWaiters == 0), notifyWait })
      .then(all { assert(nStored == 0 and nWaiters == 0), init })
  }

  run notifyWaitersWakesAllWithoutStoringPermitTest = {
    init
      .then(notifyWait)
      .then(notifyWait)
      .then(notifyWaiters)     // wakes both parked waiters, leaves nStored == 0
      .then(all { assert(nWaiters == 0 and nStored == 0 and nBcastGen == 1), init })
  }
}
