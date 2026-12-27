// Protocol (Protocol): Reactive State Watch (fiber-watch) & Bounded
// Multi-Subscriber Pub/Sub Broadcast (fiber-broadcast) Formal Model.

module fiber_watch_and_broadcast {
  // fiber-watch state
  var wVer: int
  var wClosed: bool
  var wSeen: int          // subscriber's last seen version
  var wGotEof: bool

  // fiber-broadcast state (cap = 3)
  val BC_CAP: int = 3
  var bcTail: int         // monotonic published count (0..)
  var bcClosed: bool
  var subInit: int        // subscriber start seq
  var subNext: int        // subscriber next seq to read
  var subDelivered: int   // cumulative items delivered
  var subLagged: int      // cumulative items skipped due to ring overwrite
  var subGotEof: bool

  action init: bool = all {
    wVer' = 0,
    wClosed' = false,
    wSeen' = 0,
    wGotEof' = false,
    bcTail' = 0,
    bcClosed' = false,
    subInit' = 0,
    subNext' = 0,
    subDelivered' = 0,
    subLagged' = 0,
    subGotEof' = false,
  }

  // Watch producer publishes a new value (rejected once closed)
  action watchSend: bool = all {
    not(wClosed),
    wVer < 6,
    wVer' = wVer + 1,
    wClosed' = wClosed,
    wSeen' = wSeen,
    wGotEof' = wGotEof,
    bcTail' = bcTail,
    bcClosed' = bcClosed,
    subInit' = subInit,
    subNext' = subNext,
    subDelivered' = subDelivered,
    subLagged' = subLagged,
    subGotEof' = subGotEof,
  }

  // Watch close (idempotent)
  action watchClose: bool = all {
    not(wClosed),
    wClosed' = true,
    wVer' = wVer,
    wSeen' = wSeen,
    wGotEof' = wGotEof,
    bcTail' = bcTail,
    bcClosed' = bcClosed,
    subInit' = subInit,
    subNext' = subNext,
    subDelivered' = subDelivered,
    subLagged' = subLagged,
    subGotEof' = subGotEof,
  }

  // Watch subscriber checks for change: observes latest unseen update BEFORE eof
  action watchChanged: bool = all {
    not(wGotEof),
    if (wVer > wSeen) all {
      wSeen' = wVer,
      wGotEof' = false,
    } else if (wClosed) all {
      wSeen' = wSeen,
      wGotEof' = true,
    } else all {
      wSeen' = wSeen,
      wGotEof' = false,
    },
    wVer' = wVer,
    wClosed' = wClosed,
    bcTail' = bcTail,
    bcClosed' = bcClosed,
    subInit' = subInit,
    subNext' = subNext,
    subDelivered' = subDelivered,
    subLagged' = subLagged,
    subGotEof' = subGotEof,
  }

  // Broadcast producer sends an item into bounded ring of capacity BC_CAP
  action bcSend: bool = all {
    not(bcClosed),
    bcTail < 8,
    bcTail' = bcTail + 1,
    bcClosed' = bcClosed,
    subInit' = subInit,
    subNext' = subNext,
    subDelivered' = subDelivered,
    subLagged' = subLagged,
    subGotEof' = subGotEof,
    wVer' = wVer,
    wClosed' = wClosed,
    wSeen' = wSeen,
    wGotEof' = wGotEof,
  }

  // Broadcast close
  action bcClose: bool = all {
    not(bcClosed),
    bcClosed' = true,
    bcTail' = bcTail,
    subInit' = subInit,
    subNext' = subNext,
    subDelivered' = subDelivered,
    subLagged' = subLagged,
    subGotEof' = subGotEof,
    wVer' = wVer,
    wClosed' = wClosed,
    wSeen' = wSeen,
    wGotEof' = wGotEof,
  }

  // Broadcast subscriber recv: clamps lag to [bcTail - BC_CAP], drains before eof
  action bcRecv: bool = all {
    not(subGotEof),
    val oldest = if (bcTail > BC_CAP) bcTail - BC_CAP else 0
    val effNext = if (subNext < oldest) oldest else subNext
    val skip = effNext - subNext
    if (effNext < bcTail) all {
      subNext' = effNext + 1,
      subDelivered' = subDelivered + 1,
      subLagged' = subLagged + skip,
      subGotEof' = false,
    } else if (bcClosed) all {
      subNext' = effNext,
      subDelivered' = subDelivered,
      subLagged' = subLagged + skip,
      subGotEof' = true,
    } else all {
      subNext' = effNext,
      subDelivered' = subDelivered,
      subLagged' = subLagged + skip,
      subGotEof' = false,
    },
    bcTail' = bcTail,
    bcClosed' = bcClosed,
    subInit' = subInit,
    wVer' = wVer,
    wClosed' = wClosed,
    wSeen' = wSeen,
    wGotEof' = wGotEof,
  }

  action step: bool = any {
    watchSend,
    watchClose,
    watchChanged,
    bcSend,
    bcClose,
    bcRecv,
  }

  // Safety Invariants
  val invWatchMonotonicAndDrainBeforeEof: bool =
    wSeen <= wVer and
    (wGotEof implies (wClosed and wSeen == wVer))

  val invBroadcastConservationAndSafeWindow: bool =
    subNext <= bcTail and
    (subDelivered + subLagged + (bcTail - subNext) == bcTail - subInit) and
    (subGotEof implies (bcClosed and subNext == bcTail))

  val invAll: bool = and {
    invWatchMonotonicAndDrainBeforeEof,
    invBroadcastConservationAndSafeWindow,
  }

  // 5 Unit Tests
  run watchSeesFinalValueBeforeEofTest = {
    init
      .then(watchSend)
      .then(watchSend)
      .then(watchClose)
      .then(watchChanged)  // sees v=2 before eof
      .then(all { assert(wSeen == 2 and not(wGotEof)), watchChanged })
      .then(all { assert(wGotEof and wSeen == 2), init })
  }

  run watchMultipleUpdatesCoalesceTest = {
    init
      .then(watchSend)
      .then(watchSend)
      .then(watchSend)
      .then(watchChanged)
      .then(all { assert(wSeen == 3 and not(wGotEof)), init })
  }

  run bcExactFifoWithinCapacityTest = {
    init
      .then(bcSend)
      .then(bcSend)
      .then(bcSend)
      .then(bcRecv)
      .then(bcRecv)
      .then(bcRecv)
      .then(all { assert(subDelivered == 3 and subLagged == 0 and subNext == 3), init })
  }

  run bcSlowSubscriberLagAccountingTest = {
    init
      .then(bcSend)
      .then(bcSend)
      .then(bcSend)
      .then(bcSend)
      .then(bcSend)        // 5 sent into cap=3 -> oldest=2, so 2 skipped
      .then(bcRecv)
      .then(all { assert(subLagged == 2 and subDelivered == 1 and subNext == 3), init })
  }

  run bcCloseDrainsRetainedWindowBeforeEofTest = {
    init
      .then(bcSend)
      .then(bcSend)
      .then(bcClose)
      .then(bcRecv)
      .then(bcRecv)
      .then(all { assert(subDelivered == 2 and not(subGotEof)), bcRecv })
      .then(all { assert(subGotEof and subNext == 2), init })
  }
}
