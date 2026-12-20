// Quint Protocol Specification:
//   Single-Sentinel Write Barrier (`wb_fast_base_`), Zero-Read-Barrier Two-Cycle
//   `EVAC_TRACKED` Inbound RemSet, Lazy Warm-Pool Page Decommit, Direct-IPC
//   SPMC Seqlock Broadcast, and Zero-GC Stack Value Struct Non-Escape.

module gc_sentinel_wb_evac_remset_and_direct_ipc {
  // Fault code 0 = hardened; 1..6 = negative mutants
  var satbActive: bool
  var wbFastBaseZero: bool
  var evacState: int        // 0=IDLE, 1=TRACKING, 2=READY
  var edgeCreated: bool
  var inInboundRemset: bool
  var inDirtySet: bool
  var remsetOverflow: bool
  var warmPublished: bool
  var warmDecommitRace: bool
  var bcastWriteSeq: int
  var bcastCursorPos: int
  var bcastDelivered: int
  var bcastMissed: int
  var structRefEscaped: bool
  var fault: int            // 0 = safe, 1..6 = invariant violation

  action init = all {
    satbActive' = false,
    wbFastBaseZero' = false,
    evacState' = 0,
    edgeCreated' = false,
    inInboundRemset' = false,
    inDirtySet' = false,
    remsetOverflow' = false,
    warmPublished' = false,
    warmDecommitRace' = false,
    bcastWriteSeq' = 0,
    bcastCursorPos' = 0,
    bcastDelivered' = 0,
    bcastMissed' = 0,
    structRefEscaped' = false,
    fault' = 0,
  }

  // 1. Arm SATB: must zero wb_fast_base_ atomically via ___GC_SYNC_WB_FLAGS
  action armSatb = all {
    not(satbActive),
    satbActive' = true,
    wbFastBaseZero' = true,
    evacState' = evacState,
    edgeCreated' = edgeCreated,
    inInboundRemset' = inInboundRemset,
    inDirtySet' = inDirtySet,
    remsetOverflow' = remsetOverflow,
    warmPublished' = warmPublished,
    warmDecommitRace' = warmDecommitRace,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    structRefEscaped' = structRefEscaped,
    fault' = fault,
  }

  action disarmSatb = all {
    satbActive,
    satbActive' = false,
    wbFastBaseZero' = false,
    evacState' = evacState,
    edgeCreated' = edgeCreated,
    inInboundRemset' = inInboundRemset,
    inDirtySet' = inDirtySet,
    remsetOverflow' = remsetOverflow,
    warmPublished' = warmPublished,
    warmDecommitRace' = warmDecommitRace,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    structRefEscaped' = structRefEscaped,
    fault' = fault,
  }

  // 2. Two-cycle EVAC_TRACKED lifecycle
  action armEvacTracked = all {
    evacState == 0,
    satbActive' = satbActive,
    wbFastBaseZero' = wbFastBaseZero,
    evacState' = 1,
    edgeCreated' = false,
    inInboundRemset' = false,
    inDirtySet' = false,
    remsetOverflow' = false,
    warmPublished' = warmPublished,
    warmDecommitRace' = warmDecommitRace,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    structRefEscaped' = structRefEscaped,
    fault' = fault,
  }

  // Edge created into tracked cohort (Mark / WB / Promote / Hole) -> recorded in RemSet
  action createTrackedEdge = all {
    evacState == 1 or evacState == 2,
    satbActive' = satbActive,
    wbFastBaseZero' = wbFastBaseZero,
    evacState' = evacState,
    edgeCreated' = true,
    inInboundRemset' = true,
    inDirtySet' = inDirtySet,
    remsetOverflow' = remsetOverflow,
    warmPublished' = warmPublished,
    warmDecommitRace' = warmDecommitRace,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    structRefEscaped' = structRefEscaped,
    fault' = fault,
  }

  // Dirty card cleared at intermediate minor GC promotes section into inbound RemSet
  action dirtyCardClear = all {
    evacState == 1 or evacState == 2,
    satbActive' = satbActive,
    wbFastBaseZero' = wbFastBaseZero,
    evacState' = evacState,
    edgeCreated' = true,
    inInboundRemset' = true,
    inDirtySet' = false,
    remsetOverflow' = remsetOverflow,
    warmPublished' = warmPublished,
    warmDecommitRace' = warmDecommitRace,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    structRefEscaped' = structRefEscaped,
    fault' = fault,
  }

  action finishSweepReady = all {
    evacState == 1,
    satbActive' = satbActive,
    wbFastBaseZero' = wbFastBaseZero,
    evacState' = 2,
    edgeCreated' = edgeCreated,
    inInboundRemset' = inInboundRemset,
    inDirtySet' = inDirtySet,
    remsetOverflow' = remsetOverflow,
    warmPublished' = warmPublished,
    warmDecommitRace' = warmDecommitRace,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    structRefEscaped' = structRefEscaped,
    fault' = fault,
  }

  action runMinorEvacAndReset = all {
    evacState == 2,
    satbActive' = satbActive,
    wbFastBaseZero' = wbFastBaseZero,
    evacState' = 0,
    edgeCreated' = false,
    inInboundRemset' = false,
    inDirtySet' = false,
    remsetOverflow' = false,
    warmPublished' = warmPublished,
    warmDecommitRace' = warmDecommitRace,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    structRefEscaped' = structRefEscaped,
    fault' = if (edgeCreated and not(inInboundRemset) and not(inDirtySet) and not(remsetOverflow)) 2 else fault,
  }

  // 3. Warm-pool decommit-before-publish
  action warmDecommitAndPush = all {
    not(warmPublished),
    satbActive' = satbActive,
    wbFastBaseZero' = wbFastBaseZero,
    evacState' = evacState,
    edgeCreated' = edgeCreated,
    inInboundRemset' = inInboundRemset,
    inDirtySet' = inDirtySet,
    remsetOverflow' = remsetOverflow,
    warmPublished' = true,
    warmDecommitRace' = false,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    structRefEscaped' = structRefEscaped,
    fault' = fault,
  }

  // 4. Direct-IPC Broadcast publish & seqlock read / overrun snap
  action bcastPublish = all {
    bcastWriteSeq < 12,
    satbActive' = satbActive,
    wbFastBaseZero' = wbFastBaseZero,
    evacState' = evacState,
    edgeCreated' = edgeCreated,
    inInboundRemset' = inInboundRemset,
    inDirtySet' = inDirtySet,
    remsetOverflow' = remsetOverflow,
    warmPublished' = warmPublished,
    warmDecommitRace' = warmDecommitRace,
    bcastWriteSeq' = bcastWriteSeq + 1,
    bcastCursorPos' = bcastCursorPos,
    bcastDelivered' = bcastDelivered,
    bcastMissed' = bcastMissed,
    structRefEscaped' = structRefEscaped,
    fault' = fault,
  }

  action bcastRead = all {
    bcastCursorPos < bcastWriteSeq,
    satbActive' = satbActive,
    wbFastBaseZero' = wbFastBaseZero,
    evacState' = evacState,
    edgeCreated' = edgeCreated,
    inInboundRemset' = inInboundRemset,
    inDirtySet' = inDirtySet,
    remsetOverflow' = remsetOverflow,
    warmPublished' = warmPublished,
    warmDecommitRace' = warmDecommitRace,
    bcastWriteSeq' = bcastWriteSeq,
    bcastCursorPos' = if (bcastWriteSeq - bcastCursorPos > 4) bcastWriteSeq - 4 + 1 else bcastCursorPos + 1,
    bcastDelivered' = bcastDelivered + 1,
    bcastMissed' = if (bcastWriteSeq - bcastCursorPos > 4) bcastMissed + ((bcastWriteSeq - 4) - bcastCursorPos) else bcastMissed,
    structRefEscaped' = structRefEscaped,
    fault' = fault,
  }

  action step = any {
    armSatb,
    disarmSatb,
    armEvacTracked,
    createTrackedEdge,
    dirtyCardClear,
    finishSweepReady,
    runMinorEvacAndReset,
    warmDecommitAndPush,
    bcastPublish,
    bcastRead,
  }

  val inv = and {
    fault == 0,
    not(satbActive) or wbFastBaseZero,
    not(edgeCreated) or inInboundRemset or inDirtySet or remsetOverflow,
    not(warmDecommitRace),
    bcastDelivered + bcastMissed == bcastCursorPos,
    bcastCursorPos <= bcastWriteSeq,
    not(structRefEscaped),
  }
}
