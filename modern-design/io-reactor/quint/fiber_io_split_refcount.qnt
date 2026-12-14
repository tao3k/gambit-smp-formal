// -*- mode: quint -*-
// Protocol / Protocol: Formal Model of Zero-dup Refcounted Full-Duplex
// Stream Split (`fiber-tcp-split` / `fiber-unix-split`) Lifecycle Protocol:
//   - Single-winner per-half close CAS (`rdClosed`, `wrClosed`: 0 -> 1)
//   - Stripe-locked `shutdown(SHUT_RD / SHUT_WR)` strictly BEFORE `fetch_sub(refs, 1)`
//   - Last surviving half (`prev == 1`) performs single-winner CAS `fdClosed: 0 -> 1`
//     and closes OS fd once (zero premature close, zero double-close, zero leak,
//     and zero stale shutdown on OS-recycled FD!).

module fiber_io_split_refcount {

  var refs: int            // 2 -> 1 -> 0
  var rdClosed: int        // 0 = open, 1 = closed
  var wrClosed: int        // 0 = open, 1 = closed
  var rdPhase: int         // 0 = open, 1 = cas_won, 2 = shut_done, 3 = ref_dropped
  var wrPhase: int         // 0 = open, 1 = cas_won, 2 = shut_done, 3 = ref_dropped
  var fdClosed: int        // 0 = open, 1 = closed
  var osFdOwner: int       // 1 = this stream, 2 = recycled unrelated stream S2
  var osCloseCount: int    // must stay <= 1, and == 1 when both halves done
  var osShutMask: int      // 0 = none, 1 = RD, 2 = WR, 3 = BOTH
  var staleOpHit: bool     // true if any half ever touched recycled S2 or closed live sibling

  action init = all {
    refs' = 2,
    rdClosed' = 0,
    wrClosed' = 0,
    rdPhase' = 0,
    wrPhase' = 0,
    fdClosed' = 0,
    osFdOwner' = 1,
    osCloseCount' = 0,
    osShutMask' = 0,
    staleOpHit' = false,
  }

  // ---- Reader Half Close (3 interleaved steps + idempotent duplicate close) ----
  action rdCloseCas = all {
    rdPhase == 0,
    rdClosed == 0,
    rdClosed' = 1,
    rdPhase' = 1,
    refs' = refs,
    wrClosed' = wrClosed,
    wrPhase' = wrPhase,
    fdClosed' = fdClosed,
    osFdOwner' = osFdOwner,
    osCloseCount' = osCloseCount,
    osShutMask' = osShutMask,
    staleOpHit' = staleOpHit,
  }

  // Duplicate close on already-closed reader half MUST be a strict no-op
  action rdCloseDupNoop = all {
    rdClosed == 1,
    refs' = refs,
    rdClosed' = rdClosed,
    wrClosed' = wrClosed,
    rdPhase' = rdPhase,
    wrPhase' = wrPhase,
    fdClosed' = fdClosed,
    osFdOwner' = osFdOwner,
    osCloseCount' = osCloseCount,
    osShutMask' = osShutMask,
    staleOpHit' = staleOpHit,
  }

  action rdShutdown = all {
    rdPhase == 1,
    rdPhase' = 2,
    if (fdClosed == 0) all {
      staleOpHit' = if (osFdOwner != 1) true else staleOpHit,
      osShutMask' = if (osShutMask == 0 or osShutMask == 1) 1 else 3,
    } else all {
      staleOpHit' = staleOpHit,
      osShutMask' = osShutMask,
    },
    refs' = refs,
    rdClosed' = rdClosed,
    wrClosed' = wrClosed,
    wrPhase' = wrPhase,
    fdClosed' = fdClosed,
    osFdOwner' = osFdOwner,
    osCloseCount' = osCloseCount,
  }

  action rdDropRef = all {
    rdPhase == 2,
    rdPhase' = 3,
    refs' = refs - 1,
    if (refs == 1 and fdClosed == 0) all {
      fdClosed' = 1,
      osCloseCount' = osCloseCount + 1,
      osFdOwner' = 2,
      osShutMask' = 0,
    } else all {
      fdClosed' = fdClosed,
      osCloseCount' = osCloseCount,
      osFdOwner' = osFdOwner,
      osShutMask' = osShutMask,
    },
    rdClosed' = rdClosed,
    wrClosed' = wrClosed,
    wrPhase' = wrPhase,
    staleOpHit' = staleOpHit,
  }

  // ---- Writer Half Close (3 interleaved steps + idempotent duplicate close) ----
  action wrCloseCas = all {
    wrPhase == 0,
    wrClosed == 0,
    wrClosed' = 1,
    wrPhase' = 1,
    refs' = refs,
    rdClosed' = rdClosed,
    rdPhase' = rdPhase,
    fdClosed' = fdClosed,
    osFdOwner' = osFdOwner,
    osCloseCount' = osCloseCount,
    osShutMask' = osShutMask,
    staleOpHit' = staleOpHit,
  }

  action wrCloseDupNoop = all {
    wrClosed == 1,
    refs' = refs,
    rdClosed' = rdClosed,
    wrClosed' = wrClosed,
    rdPhase' = rdPhase,
    wrPhase' = wrPhase,
    fdClosed' = fdClosed,
    osFdOwner' = osFdOwner,
    osCloseCount' = osCloseCount,
    osShutMask' = osShutMask,
    staleOpHit' = staleOpHit,
  }

  action wrShutdown = all {
    wrPhase == 1,
    wrPhase' = 2,
    if (fdClosed == 0) all {
      staleOpHit' = if (osFdOwner != 1) true else staleOpHit,
      osShutMask' = if (osShutMask == 0 or osShutMask == 2) 2 else 3,
    } else all {
      staleOpHit' = staleOpHit,
      osShutMask' = osShutMask,
    },
    refs' = refs,
    rdClosed' = rdClosed,
    wrClosed' = wrClosed,
    rdPhase' = rdPhase,
    fdClosed' = fdClosed,
    osFdOwner' = osFdOwner,
    osCloseCount' = osCloseCount,
  }

  action wrDropRef = all {
    wrPhase == 2,
    wrPhase' = 3,
    refs' = refs - 1,
    if (refs == 1 and fdClosed == 0) all {
      fdClosed' = 1,
      osCloseCount' = osCloseCount + 1,
      osFdOwner' = 2,
      osShutMask' = 0,
    } else all {
      fdClosed' = fdClosed,
      osCloseCount' = osCloseCount,
      osFdOwner' = osFdOwner,
      osShutMask' = osShutMask,
    },
    rdClosed' = rdClosed,
    wrClosed' = wrClosed,
    rdPhase' = rdPhase,
    staleOpHit' = staleOpHit,
  }

  // Active reader reads while rdClosed == 0: OS fd MUST still belong to owner 1!
  action rdReadActive = all {
    rdClosed == 0,
    staleOpHit' = if (osFdOwner != 1 or fdClosed != 0) true else staleOpHit,
    refs' = refs,
    rdClosed' = rdClosed,
    wrClosed' = wrClosed,
    rdPhase' = rdPhase,
    wrPhase' = wrPhase,
    fdClosed' = fdClosed,
    osFdOwner' = osFdOwner,
    osCloseCount' = osCloseCount,
    osShutMask' = osShutMask,
  }

  action step = any {
    rdCloseCas,
    rdCloseDupNoop,
    rdShutdown,
    rdDropRef,
    wrCloseCas,
    wrCloseDupNoop,
    wrShutdown,
    wrDropRef,
    rdReadActive,
  }

  // ---- Safety & Liveness Invariants ----
  // 1. Zero double-close of OS fd
  val singleOsCloseInv = osCloseCount <= 1

  // 2. Zero premature close while any half is still live
  val noPrematureCloseInv = (rdClosed == 0 or wrClosed == 0) implies (fdClosed == 0 and osFdOwner == 1)

  // 3. Zero FD leak once both halves complete drop
  val noFdLeakInv = (rdPhase == 3 and wrPhase == 3) implies (fdClosed == 1 and osCloseCount == 1 and refs == 0)

  // 4. Exact refcount accounting
  val refCountExactInv = refs == (if (rdPhase == 3) 0 else 1) + (if (wrPhase == 3) 0 else 1)

  // 5. Zero stale shutdown / ABA touch on recycled S2
  val noStaleAbaInv = not(staleOpHit) and ((osFdOwner == 2) implies (osShutMask == 0))

  val allInv =
    singleOsCloseInv and
    noPrematureCloseInv and
    noFdLeakInv and
    refCountExactInv and
    noStaleAbaInv

  // ---- Deterministic Verification Runs ----
  run writerClosePreservesActiveReaderTest = {
    init
      .then(wrCloseCas)
      .then(wrShutdown)
      .then(wrDropRef)
      .then(wrCloseDupNoop)       // duplicate writer close MUST NOT touch refs!
      .then(rdReadActive)         // reader STILL reads response after writer SHUT_WR!
      .then(all { assert(allInv and refs == 1 and fdClosed == 0 and osShutMask == 2), rdCloseCas })
      .then(rdShutdown)
      .then(rdDropRef)
      .then(all { assert(allInv and refs == 0 and fdClosed == 1 and osCloseCount == 1), init })
  }

  run concurrentHalfCloseInterleavedTest = {
    init
      .then(rdCloseCas)
      .then(wrCloseCas)
      .then(wrShutdown)
      .then(rdShutdown)
      .then(rdDropRef)
      .then(wrDropRef)
      .then(all { assert(allInv and refs == 0 and fdClosed == 1 and osCloseCount == 1 and osFdOwner == 2 and osShutMask == 0), init })
  }
}
