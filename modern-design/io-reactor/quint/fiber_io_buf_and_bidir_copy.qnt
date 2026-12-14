// -*- mode: quint -*-
// Protocol / Protocol: Formal Model of:
//   1. `fiber-buf-reader` Exact Byte Conservation across Fill, Consume, Compact,
//      Growth & Timeout-Abort (Zero Lost/Duplicated Bytes)
//   2. `fiber-buf-writer` Partial-Flush Compaction Conservation
//   3. `fiber-io-copy-bidirectional!` Asymmetric Half-Close Liveness & Borrow Safety

module fiber_io_buf_and_bidir_copy {

  // ---- Part 1: BufReader byte conservation (total input = 12 bytes) ----
  val TOTAL_IN = 12
  var brPos: int
  var brEnd: int
  var brCap: int
  var brConsumed: int
  var brUnread: int

  // ---- Part 2: BufWriter byte conservation ----
  var bwBuffered: int
  var bwFlushed: int
  var bwWritten: int
  var bwCap: int

  // ---- Part 3: Bidirectional copy asymmetric half-close (A <-> B) ----
  // A sends 4 bytes then EOF; B waits for EOF on A before sending 3 reply bytes then EOF!
  var aToBRem: int
  var bToARem: int
  var bShutWr: bool      // copy_a_to_b calls SHUT_WR on B when A hits EOF
  var aShutWr: bool      // copy_b_to_a calls SHUT_WR on A when B hits EOF
  var aClosed: bool      // MUST remain false (borrowed semantics!)
  var bClosed: bool      // MUST remain false (borrowed semantics!)

  action init = all {
    brPos' = 0,
    brEnd' = 0,
    brCap' = 4,
    brConsumed' = 0,
    brUnread' = TOTAL_IN,
    bwBuffered' = 0,
    bwFlushed' = 0,
    bwWritten' = 0,
    bwCap' = 4,
    aToBRem' = 4,
    bToARem' = 3,
    bShutWr' = false,
    aShutWr' = false,
    aClosed' = false,
    bClosed' = false,
  }

  // BufReader: compact [pos..end) -> [0..end-pos)
  action brCompact = all {
    brPos > 0,
    brEnd' = brEnd - brPos,
    brPos' = 0,
    brCap' = brCap,
    brConsumed' = brConsumed,
    brUnread' = brUnread,
    bwBuffered' = bwBuffered,
    bwFlushed' = bwFlushed,
    bwWritten' = bwWritten,
    bwCap' = bwCap,
    aToBRem' = aToBRem,
    bToARem' = bToARem,
    bShutWr' = bShutWr,
    aShutWr' = aShutWr,
    aClosed' = aClosed,
    bClosed' = bClosed,
  }

  // BufReader: grow buffer when full (pos == 0 and end == cap)
  action brGrow = all {
    brPos == 0,
    brEnd == brCap,
    brCap < 16,
    brCap' = brCap * 2,
    brPos' = brPos,
    brEnd' = brEnd,
    brConsumed' = brConsumed,
    brUnread' = brUnread,
    bwBuffered' = bwBuffered,
    bwFlushed' = bwFlushed,
    bwWritten' = bwWritten,
    bwCap' = bwCap,
    aToBRem' = aToBRem,
    bToARem' = bToARem,
    bShutWr' = bShutWr,
    aShutWr' = aShutWr,
    aClosed' = aClosed,
    bClosed' = bClosed,
  }

  // BufReader: fill k bytes from underlying stream into [end..cap)
  action brFill(k: int): bool = all {
    k >= 1,
    k <= brCap - brEnd,
    k <= brUnread,
    brEnd' = brEnd + k,
    brUnread' = brUnread - k,
    brPos' = brPos,
    brCap' = brCap,
    brConsumed' = brConsumed,
    bwBuffered' = bwBuffered,
    bwFlushed' = bwFlushed,
    bwWritten' = bwWritten,
    bwCap' = bwCap,
    aToBRem' = aToBRem,
    bToARem' = bToARem,
    bShutWr' = bShutWr,
    aShutWr' = aShutWr,
    aClosed' = aClosed,
    bClosed' = bClosed,
  }

  // BufReader: timeout during read-until! leaves [pos..end) completely intact!
  action brTimeoutAbort = all {
    brPos' = brPos,
    brEnd' = brEnd,
    brCap' = brCap,
    brConsumed' = brConsumed,
    brUnread' = brUnread,
    bwBuffered' = bwBuffered,
    bwFlushed' = bwFlushed,
    bwWritten' = bwWritten,
    bwCap' = bwCap,
    aToBRem' = aToBRem,
    bToARem' = bToARem,
    bShutWr' = bShutWr,
    aShutWr' = aShutWr,
    aClosed' = aClosed,
    bClosed' = bClosed,
  }

  // BufReader: consume k buffered bytes from [pos..end)
  action brConsume(k: int): bool = all {
    k >= 1,
    k <= brEnd - brPos,
    brPos' = brPos + k,
    brConsumed' = brConsumed + k,
    brEnd' = brEnd,
    brCap' = brCap,
    brUnread' = brUnread,
    bwBuffered' = bwBuffered,
    bwFlushed' = bwFlushed,
    bwWritten' = bwWritten,
    bwCap' = bwCap,
    aToBRem' = aToBRem,
    bToARem' = bToARem,
    bShutWr' = bShutWr,
    aShutWr' = aShutWr,
    aClosed' = aClosed,
    bClosed' = bClosed,
  }

  // BufWriter: buffer k bytes (k <= bwCap - bwBuffered)
  action bwWrite(k: int): bool = all {
    k >= 1,
    k <= bwCap - bwBuffered,
    bwWritten < 20,
    bwBuffered' = bwBuffered + k,
    bwWritten' = bwWritten + k,
    bwFlushed' = bwFlushed,
    bwCap' = bwCap,
    brPos' = brPos,
    brEnd' = brEnd,
    brCap' = brCap,
    brConsumed' = brConsumed,
    brUnread' = brUnread,
    aToBRem' = aToBRem,
    bToARem' = bToARem,
    bShutWr' = bShutWr,
    aShutWr' = aShutWr,
    aClosed' = aClosed,
    bClosed' = bClosed,
  }

  // BufWriter: partial or full flush of k bytes (compacts remaining buffered - k)
  action bwFlushPartial(k: int): bool = all {
    k >= 1,
    k <= bwBuffered,
    bwBuffered' = bwBuffered - k,
    bwFlushed' = bwFlushed + k,
    bwWritten' = bwWritten,
    bwCap' = bwCap,
    brPos' = brPos,
    brEnd' = brEnd,
    brCap' = brCap,
    brConsumed' = brConsumed,
    brUnread' = brUnread,
    aToBRem' = aToBRem,
    bToARem' = bToARem,
    bShutWr' = bShutWr,
    aShutWr' = aShutWr,
    aClosed' = aClosed,
    bClosed' = bClosed,
  }

  // Bidirectional copy: A -> B byte pump & write half-close on EOF
  action bidirPumpAtoB = all {
    aToBRem > 0,
    aToBRem' = aToBRem - 1,
    bToARem' = bToARem,
    bShutWr' = bShutWr,
    aShutWr' = aShutWr,
    aClosed' = aClosed,
    bClosed' = bClosed,
    brPos' = brPos, brEnd' = brEnd, brCap' = brCap, brConsumed' = brConsumed, brUnread' = brUnread,
    bwBuffered' = bwBuffered, bwFlushed' = bwFlushed, bwWritten' = bwWritten, bwCap' = bwCap,
  }

  action bidirFinishAtoB = all {
    aToBRem == 0,
    not(bShutWr),
    bShutWr' = true,
    aToBRem' = aToBRem,
    bToARem' = bToARem,
    aShutWr' = aShutWr,
    aClosed' = aClosed,
    bClosed' = bClosed,
    brPos' = brPos, brEnd' = brEnd, brCap' = brCap, brConsumed' = brConsumed, brUnread' = brUnread,
    bwBuffered' = bwBuffered, bwFlushed' = bwFlushed, bwWritten' = bwWritten, bwCap' = bwCap,
  }

  // Peer B sends reply ONLY after observing A's EOF (bShutWr == true)!
  action bidirPumpBtoA = all {
    bShutWr,
    bToARem > 0,
    bToARem' = bToARem - 1,
    aToBRem' = aToBRem,
    bShutWr' = bShutWr,
    aShutWr' = aShutWr,
    aClosed' = aClosed,
    bClosed' = bClosed,
    brPos' = brPos, brEnd' = brEnd, brCap' = brCap, brConsumed' = brConsumed, brUnread' = brUnread,
    bwBuffered' = bwBuffered, bwFlushed' = bwFlushed, bwWritten' = bwWritten, bwCap' = bwCap,
  }

  action bidirFinishBtoA = all {
    bShutWr,
    bToARem == 0,
    not(aShutWr),
    aShutWr' = true,
    aToBRem' = aToBRem,
    bToARem' = bToARem,
    bShutWr' = bShutWr,
    aClosed' = aClosed,
    bClosed' = bClosed,
    brPos' = brPos, brEnd' = brEnd, brCap' = brCap, brConsumed' = brConsumed, brUnread' = brUnread,
    bwBuffered' = bwBuffered, bwFlushed' = bwFlushed, bwWritten' = bwWritten, bwCap' = bwCap,
  }

  action step = any {
    brCompact,
    brGrow,
    nondet kf = oneOf(Set(1, 2, 3, 4)) brFill(kf),
    brTimeoutAbort,
    nondet kc = oneOf(Set(1, 2, 3, 4)) brConsume(kc),
    nondet kw = oneOf(Set(1, 2, 3, 4)) bwWrite(kw),
    nondet kfl = oneOf(Set(1, 2, 3, 4)) bwFlushPartial(kfl),
    bidirPumpAtoB,
    bidirFinishAtoB,
    bidirPumpBtoA,
    bidirFinishBtoA,
  }

  // ---- Safety Invariants ----
  val brBoundsInv = 0 <= brPos and brPos <= brEnd and brEnd <= brCap
  val brConservationInv = brConsumed + (brEnd - brPos) + brUnread == TOTAL_IN
  val bwBoundsInv = 0 <= bwBuffered and bwBuffered <= bwCap
  val bwConservationInv = bwFlushed + bwBuffered == bwWritten
  val bidirBorrowInv = not(aClosed) and not(bClosed)
  val bidirOrderInv = (bToARem < 3) implies bShutWr

  val allInv =
    brBoundsInv and brConservationInv and
    bwBoundsInv and bwConservationInv and
    bidirBorrowInv and bidirOrderInv

  // ---- Deterministic Verification Runs ----
  run bufReaderCompactGrowTimeoutTest = {
    init
      .then(brFill(4))
      .then(brConsume(2))
      .then(brCompact)       // [2..4) -> [0..2)
      .then(brFill(2))       // [0..4) full
      .then(brGrow)          // cap 4 -> 8
      .then(brFill(4))       // [0..8)
      .then(brTimeoutAbort)  // timeout preserves all 8 buffered bytes!
      .then(brConsume(4))
      .then(brConsume(4))
      .then(all { assert(allInv and brConsumed == 10 and brUnread == 2), init })
  }

  run bufWriterPartialFlushTest = {
    init
      .then(bwWrite(3))
      .then(bwFlushPartial(1)) // partial flush leaves 2 buffered
      .then(bwWrite(2))
      .then(bwFlushPartial(4))
      .then(all { assert(allInv and bwFlushed == 5 and bwBuffered == 0), init })
  }

  run bidirAsymmetricHalfCloseTest = {
    init
      .then(bidirPumpAtoB).then(bidirPumpAtoB).then(bidirPumpAtoB).then(bidirPumpAtoB)
      .then(bidirFinishAtoB) // SHUT_WR on B unblocks B's reply!
      .then(bidirPumpBtoA).then(bidirPumpBtoA).then(bidirPumpBtoA)
      .then(bidirFinishBtoA) // SHUT_WR on A completes bidirectional copy with both borrowed!
      .then(all { assert(allInv and aShutWr and bShutWr and not(aClosed) and not(bClosed)), init })
  }
}
