// Vectored Zero-Copy Off-Heap Slab <-> OS FD Scatter-Gather I/O Protocol Specification.
//
// Models concurrent interactions among:
//   - IoThread: executes multi-slot scatter-gather `readv`/`writev` (both
//     enclave-safe non-blocking `try-readv!`/`try-writev!` and cooperative
//     blocking-FFI `readv!`/`writev!`) over 2-entry iovec batches that may
//     reference either distinct slab slots `[0, 1]` OR aliased duplicate handles
//     `[0, 0]`.
//   - PeerThread: holds external handles to slot 0 and/or slot 1 and may drop
//     them at any interleaving point (including between pin-0 and pin-1, or
//     mid-syscall during blocking `readv`/`writev`).
//   - GcThread: concurrent Major SATB / Sweep collector that may reclaim the
//     backing `___STILL` slab whenever `stillRefcnt == 0` while `IoThread` is
//     parked in `blocking_ffi`.
//
// Verifies:
//   1. Atomic multi-slot pin acquisition & exact partial-pin rollback when
//      entry 1 fails validation (even if PeerThread drops slot 0 mid-pin).
//   2. Duplicate-handle aliasing `[0, 0]` multiplicity conservation (double
//      pin + double unwind, exact `1 -> 0` reclaim with zero leak / double-free).
//   3. Exact partial-transfer `payloadLen` distribution strictly BEFORE any
//      slot unpin, never overwriting untouched tail slots.
//   4. Two-level custody (`stillRefcnt` + all `K` slot pins) across blocking
//      `readv`/`writev`, strict unwind ordering, fail-closed enclave trap, and
//      mandatory `O_NONBLOCK` check on `try-readv!`/`try-writev!`.

module zero_gc_slab_fd_iov {
  // IO phases
  pure val PH_IDLE: int = 0
  pure val PH_PIN_0: int = 1
  pure val PH_PIN_1: int = 2
  pure val PH_ROLLBACK_0: int = 3
  pure val PH_PIN_STILL: int = 4
  pure val PH_IN_SYSCALL: int = 5
  pure val PH_DIST_LEN_0: int = 6
  pure val PH_DIST_LEN_1: int = 7
  pure val PH_UNPIN_0: int = 8
  pure val PH_UNPIN_1: int = 9
  pure val PH_UNPARK_FFI: int = 10
  pure val PH_UNPIN_STILL: int = 11

  // Two slab slots (0 and 1)
  var gen0: int
  var rc0: int
  var free0: bool
  var len0: int
  var peerHolds0: bool
  var peerGen0: int

  var gen1: int
  var rc1: int
  var free1: bool
  var len1: int
  var peerHolds1: bool
  var peerGen1: int

  // Backing ___STILL slab state
  var slabAlive: bool
  var stillRefcnt: int

  // IO thread batch state (2 iovec entries: entry 0 targets slot 0;
  // entry 1 targets either slot 1 [distinct] or slot 0 [aliased])
  var ioPhase: int
  var ioInEnclave: bool
  var ioIsBlocking: bool
  var ioFdNonBlock: bool
  var ioParkedFfi: bool
  var ioIsRead: bool
  var ioAlias: bool
  var ioHGen0: int
  var ioHGen1: int
  var ioPinned0: bool
  var ioPinned1: bool
  var ioReqLen0: int
  var ioReqLen1: int
  var ioRemBytes: int
  var ioUntouched1ExpectedLen: int
  var ioLen1WasUntouched: bool

  // Safety fault latches
  var uafFault: bool
  var leakFault: bool
  var doubleFreeFault: bool
  var orderFault: bool
  var lenCorruptFault: bool
  var enclaveBlockFault: bool
  var tryBlockFault: bool

  action init = all {
    gen0' = 1,
    rc0' = 1,
    free0' = false,
    len0' = 10,
    peerHolds0' = true,
    peerGen0' = 1,
    gen1' = 1,
    rc1' = 1,
    free1' = false,
    len1' = 20,
    peerHolds1' = true,
    peerGen1' = 1,
    slabAlive' = true,
    stillRefcnt' = 1,
    ioPhase' = PH_IDLE,
    ioInEnclave' = false,
    ioIsBlocking' = false,
    ioFdNonBlock' = true,
    ioParkedFfi' = false,
    ioIsRead' = true,
    ioAlias' = false,
    ioHGen0' = 1,
    ioHGen1' = 1,
    ioPinned0' = false,
    ioPinned1' = false,
    ioReqLen0' = 2,
    ioReqLen1' = 2,
    ioRemBytes' = 0,
    ioUntouched1ExpectedLen' = 20,
    ioLen1WasUntouched' = false,
    uafFault' = false,
    leakFault' = false,
    doubleFreeFault' = false,
    orderFault' = false,
    lenCorruptFault' = false,
    enclaveBlockFault' = false,
    tryBlockFault' = false,
  }

  // Re-allocate free slots when idle so multi-cycle ABA is explored
  action peerAllocFresh0 = all {
    ioPhase == PH_IDLE,
    free0 == true,
    slabAlive == true,
    rc0' = 1,
    free0' = false,
    len0' = 10,
    peerHolds0' = true,
    peerGen0' = gen0,
    gen0' = gen0, gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioPhase' = ioPhase, ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  action peerAllocFresh1 = all {
    ioPhase == PH_IDLE,
    free1 == true,
    slabAlive == true,
    rc1' = 1,
    free1' = false,
    len1' = 20,
    peerHolds1' = true,
    peerGen1' = gen1,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioPhase' = ioPhase, ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Peer concurrently releases slot 0 at ANY phase (even between pin-0 and pin-1 or mid-syscall!)
  action peerRelease0 = all {
    peerHolds0 == true,
    slabAlive == true,
    peerHolds0' = false,
    if (rc0 > 1) all {
      rc0' = rc0 - 1,
      gen0' = gen0,
      free0' = false,
      len0' = len0,
      uafFault' = uafFault,
    } else all {
      rc0' = 0,
      gen0' = gen0 + 1,
      free0' = true,
      len0' = 0,
      // If IO thread is actively inside syscall using slot 0, freeing it is UAF!
      uafFault' = (uafFault or (ioPhase == PH_IN_SYSCALL)),
    },
    peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioPhase' = ioPhase, ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Peer concurrently releases slot 1 at ANY phase
  action peerRelease1 = all {
    peerHolds1 == true,
    slabAlive == true,
    peerHolds1' = false,
    if (rc1 > 1) all {
      rc1' = rc1 - 1,
      gen1' = gen1,
      free1' = false,
      len1' = len1,
      uafFault' = uafFault,
    } else all {
      rc1' = 0,
      gen1' = gen1 + 1,
      free1' = true,
      len1' = 0,
      uafFault' = (uafFault or (ioPhase == PH_IN_SYSCALL and not(ioAlias))),
    },
    peerGen1' = peerGen1,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioPhase' = ioPhase, ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Toggle enclave / FD mode when idle
  action toggleMode = all {
    ioPhase == PH_IDLE,
    nondet enc = oneOf(Set(false, true))
    nondet nb = oneOf(Set(false, true))
    all {
      ioInEnclave' = enc,
      ioFdNonBlock' = nb,
      gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
      peerHolds0' = peerHolds0, peerGen0' = peerGen0,
      gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
      peerHolds1' = peerHolds1, peerGen1' = peerGen1,
      slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
      ioPhase' = ioPhase, ioIsBlocking' = ioIsBlocking,
      ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
      ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
      ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
      ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
      ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
      ioLen1WasUntouched' = ioLen1WasUntouched,
      uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
      orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
      enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
    }
  }

  // Step 1: Begin a vectored readv/writev batch (distinct [0,1] or aliased [0,0],
  // with possibly stale entry-1 handle to exercise partial-pin rollback!)
  action ioBegin(blockingOp: bool, isRead: bool, alias: bool, staleSecond: bool): bool = all {
    ioPhase == PH_IDLE,
    slabAlive == true,
    // Fail-closed enclave trap on blocking readv/writev
    if (blockingOp and ioInEnclave) all {
      ioPhase' = PH_IDLE,
      ioIsBlocking' = false,
      ioIsRead' = ioIsRead,
      ioAlias' = ioAlias,
      ioHGen0' = ioHGen0,
      ioHGen1' = ioHGen1,
      enclaveBlockFault' = enclaveBlockFault,
      tryBlockFault' = tryBlockFault,
    } else (if (not(blockingOp) and not(ioFdNonBlock)) all {
      // Fail-closed O_NONBLOCK check on try-readv/try-writev
      ioPhase' = PH_IDLE,
      ioIsBlocking' = false,
      ioIsRead' = ioIsRead,
      ioAlias' = ioAlias,
      ioHGen0' = ioHGen0,
      ioHGen1' = ioHGen1,
      enclaveBlockFault' = enclaveBlockFault,
      tryBlockFault' = tryBlockFault,
    } else all {
      ioPhase' = PH_PIN_0,
      ioIsBlocking' = blockingOp,
      ioIsRead' = isRead,
      ioAlias' = alias,
      ioHGen0' = peerGen0,
      ioHGen1' = if (staleSecond) 0 else (if (alias) peerGen0 else peerGen1),
      enclaveBlockFault' = enclaveBlockFault,
      tryBlockFault' = tryBlockFault,
    }),
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioFdNonBlock' = ioFdNonBlock,
    ioParkedFfi' = ioParkedFfi,
    ioPinned0' = false, ioPinned1' = false,
    ioReqLen0' = 2, ioReqLen1' = 2, ioRemBytes' = 0,
    ioUntouched1ExpectedLen' = len1,
    ioLen1WasUntouched' = false,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
  }

  // Step 2a: Pin entry 0 (slot 0)
  action ioPin0 = all {
    ioPhase == PH_PIN_0,
    slabAlive == true,
    if (ioHGen0 == gen0 and rc0 > 0 and not(free0)) all {
      rc0' = rc0 + 1,
      ioPinned0' = true,
      ioPhase' = PH_PIN_1,
    } else all {
      rc0' = rc0,
      ioPinned0' = false,
      ioPhase' = PH_IDLE,
    },
    gen0' = gen0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Step 2b: Pin entry 1 (slot 0 if aliased, else slot 1). On failure, enter PH_ROLLBACK_0!
  action ioPin1 = all {
    ioPhase == PH_PIN_1,
    slabAlive == true,
    if (ioAlias) (
      if (ioHGen1 == gen0 and rc0 > 0 and not(free0)) all {
        rc0' = rc0 + 1,
        rc1' = rc1,
        ioPinned1' = true,
        ioPhase' = if (ioIsBlocking) PH_PIN_STILL else PH_IN_SYSCALL,
      } else all {
        rc0' = rc0,
        rc1' = rc1,
        ioPinned1' = false,
        ioPhase' = PH_ROLLBACK_0,
      }
    ) else (
      if (ioHGen1 == gen1 and rc1 > 0 and not(free1)) all {
        rc0' = rc0,
        rc1' = rc1 + 1,
        ioPinned1' = true,
        ioPhase' = if (ioIsBlocking) PH_PIN_STILL else PH_IN_SYSCALL,
      } else all {
        rc0' = rc0,
        rc1' = rc1,
        ioPinned1' = false,
        ioPhase' = PH_ROLLBACK_0,
      }
    ),
    gen0' = gen0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = len1,
    ioLen1WasUntouched' = false,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Step 2c: Roll back slot 0 pin on partial-pin failure (handles 1->0 reclaim!)
  action ioRollback0 = all {
    ioPhase == PH_ROLLBACK_0,
    slabAlive == true,
    ioPinned0 == true,
    ioPinned0' = false,
    ioPhase' = PH_IDLE,
    if (rc0 > 1) all {
      rc0' = rc0 - 1,
      gen0' = gen0,
      free0' = false,
      len0' = len0,
      doubleFreeFault' = doubleFreeFault,
    } else (if (rc0 == 1) all {
      rc0' = 0,
      gen0' = gen0 + 1,
      free0' = true,
      len0' = 0,
      doubleFreeFault' = doubleFreeFault,
    } else all {
      rc0' = 0,
      gen0' = gen0,
      free0' = true,
      len0' = 0,
      doubleFreeFault' = true,
    }),
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned1' = false,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    uafFault' = uafFault, leakFault' = leakFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Step 3: Pin backing ___STILL slab and enter blocking_ffi
  action ioPinStillAndPark = all {
    ioPhase == PH_PIN_STILL,
    slabAlive == true,
    stillRefcnt' = stillRefcnt + 1,
    ioParkedFfi' = true,
    ioPhase' = PH_IN_SYSCALL,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = len1,
    ioLen1WasUntouched' = false,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Step 4: Kernel readv/writev completes with total_n in {0, 1, 2, 3, 4}
  action ioSyscallComplete(totalN: int): bool = all {
    ioPhase == PH_IN_SYSCALL,
    // Check live custody during kernel access
    uafFault' = (uafFault or not(slabAlive) or free0 or (not(ioAlias) and free1)),
    enclaveBlockFault' = (enclaveBlockFault or (ioIsBlocking and ioInEnclave)),
    tryBlockFault' = (tryBlockFault or (not(ioIsBlocking) and not(ioFdNonBlock))),
    ioRemBytes' = if (ioIsRead) totalN else 0,
    ioUntouched1ExpectedLen' = len1,
    ioLen1WasUntouched' = (ioIsRead and not(ioAlias) and totalN <= ioReqLen0),
    ioPhase' = if (ioIsRead and totalN > 0) PH_DIST_LEN_0 else PH_UNPIN_0,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1,
    leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
  }

  // Step 5a: Distribute payloadLen to entry 0 (strictly before unpinning!)
  action ioDistLen0 = all {
    ioPhase == PH_DIST_LEN_0,
    orderFault' = (orderFault or not(ioPinned0)),
    uafFault' = (uafFault or not(slabAlive) or free0),
    val got0 = if (ioRemBytes >= ioReqLen0) ioReqLen0 else ioRemBytes
    all {
      len0' = if (got0 > 0) got0 else len0,
      ioRemBytes' = ioRemBytes - got0,
      ioPhase' = PH_DIST_LEN_1,
    },
    gen0' = gen0, rc0' = rc0, free0' = free0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Step 5b: Distribute remaining payloadLen to entry 1 (ONLY if ioRemBytes > 0!)
  action ioDistLen1 = all {
    ioPhase == PH_DIST_LEN_1,
    orderFault' = (orderFault or not(ioPinned1)),
    uafFault' = (uafFault or not(slabAlive) or (if (ioAlias) free0 else free1)),
    val got1 = if (ioRemBytes >= ioReqLen1) ioReqLen1 else ioRemBytes
    all {
      len0' = if (ioAlias and got1 > 0) (if (len0 > got1) len0 else got1) else len0,
      len1' = if (not(ioAlias) and got1 > 0) got1 else len1,
      ioRemBytes' = ioRemBytes - got1,
      ioPhase' = PH_UNPIN_0,
      lenCorruptFault' = (lenCorruptFault or
        (ioLen1WasUntouched and not(ioAlias) and got1 > 0)),
    },
    gen0' = gen0, rc0' = rc0, free0' = free0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Step 6a: Unpin entry 0 (slot 0)
  action ioUnpin0 = all {
    ioPhase == PH_UNPIN_0,
    uafFault' = (uafFault or not(slabAlive)),
    ioPinned0' = false,
    ioPhase' = PH_UNPIN_1,
    if (rc0 > 1) all {
      rc0' = rc0 - 1,
      gen0' = gen0,
      free0' = false,
      len0' = len0,
      doubleFreeFault' = doubleFreeFault,
    } else (if (rc0 == 1) all {
      rc0' = 0,
      gen0' = gen0 + 1,
      free0' = true,
      len0' = 0,
      doubleFreeFault' = doubleFreeFault,
    } else all {
      rc0' = 0,
      gen0' = gen0,
      free0' = true,
      len0' = 0,
      doubleFreeFault' = true,
    }),
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    leakFault' = leakFault, orderFault' = orderFault,
    lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Step 6b: Unpin entry 1 (slot 0 if aliased, else slot 1)
  action ioUnpin1 = all {
    ioPhase == PH_UNPIN_1,
    uafFault' = (uafFault or not(slabAlive)),
    ioPinned1' = false,
    ioPhase' = if (ioIsBlocking) PH_UNPARK_FFI else PH_IDLE,
    if (ioAlias) (
      if (rc0 > 1) all {
        rc0' = rc0 - 1, gen0' = gen0, free0' = false, len0' = len0,
        rc1' = rc1, gen1' = gen1, free1' = free1, len1' = len1,
        doubleFreeFault' = doubleFreeFault,
      } else (if (rc0 == 1) all {
        rc0' = 0, gen0' = gen0 + 1, free0' = true, len0' = 0,
        rc1' = rc1, gen1' = gen1, free1' = free1, len1' = len1,
        doubleFreeFault' = doubleFreeFault,
      } else all {
        rc0' = 0, gen0' = gen0, free0' = true, len0' = 0,
        rc1' = rc1, gen1' = gen1, free1' = free1, len1' = len1,
        doubleFreeFault' = true,
      })
    ) else (
      if (rc1 > 1) all {
        rc0' = rc0, gen0' = gen0, free0' = free0, len0' = len0,
        rc1' = rc1 - 1, gen1' = gen1, free1' = false, len1' = len1,
        doubleFreeFault' = doubleFreeFault,
      } else (if (rc1 == 1) all {
        rc0' = rc0, gen0' = gen0, free0' = free0, len0' = len0,
        rc1' = 0, gen1' = gen1 + 1, free1' = true, len1' = 0,
        doubleFreeFault' = doubleFreeFault,
      } else all {
        rc0' = rc0, gen0' = gen0, free0' = free0, len0' = len0,
        rc1' = 0, gen1' = gen1, free1' = true, len1' = 0,
        doubleFreeFault' = true,
      })
    ),
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    leakFault' = leakFault, orderFault' = orderFault,
    lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Step 7: Leave blocking_ffi
  action ioUnparkFfi = all {
    ioPhase == PH_UNPARK_FFI,
    ioParkedFfi' = false,
    ioPhase' = PH_UNPIN_STILL,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Step 8: Unpin ___STILL slab
  action ioUnpinStill = all {
    ioPhase == PH_UNPIN_STILL,
    stillRefcnt' = stillRefcnt - 1,
    ioPhase' = PH_IDLE,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Concurrent GC sweep while IO thread is parked in blocking_ffi
  action gcSweepWhenParked = all {
    ioParkedFfi == true,
    slabAlive == true,
    // Implicit root is hidden while parked; only explicit stillRefcnt > 1 protects slab
    if (stillRefcnt <= 1) all {
      slabAlive' = false,
      uafFault' = true,
    } else all {
      slabAlive' = true,
      uafFault' = uafFault,
    },
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    stillRefcnt' = stillRefcnt,
    ioPhase' = ioPhase, ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // =========================================================================
  // 6 Ultra-Aggressive Negative Mutants (each MUST violate `invAll`)
  // =========================================================================

  // Mutant 1: Skip partial-pin rollback on entry-1 failure -> leaks slot 0 pin!
  action mutSkipPartialPinRollback = all {
    ioPhase == PH_ROLLBACK_0,
    ioPinned0 == true,
    ioPinned0' = false,
    ioPhase' = PH_IDLE,
    leakFault' = true,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned1' = false,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    uafFault' = uafFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Mutant 2: Deduplicate unpin on aliased [0, 0] batch -> skips second unpin -> leaks slot 0!
  action mutDedupUnpinAlias = all {
    ioPhase == PH_UNPIN_1,
    ioAlias == true,
    ioPinned1' = false,
    ioPhase' = if (ioIsBlocking) PH_UNPARK_FFI else PH_IDLE,
    leakFault' = true,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    uafFault' = uafFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Mutant 3: Unpin slot 0 before distributing payload_len -> order violation!
  action mutUnpinBeforePayloadDist = all {
    ioPhase == PH_DIST_LEN_0,
    ioPinned0 == true,
    ioPinned0' = false,
    orderFault' = true,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioPhase' = ioPhase, ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Mutant 4: Skip stillRefcnt pin before blocking_ffi park -> GC sweeps slab!
  action mutSkipStillPinOnBlockingIov = all {
    ioPhase == PH_PIN_STILL,
    slabAlive == true,
    ioParkedFfi' = true,
    ioPhase' = PH_IN_SYSCALL,
    stillRefcnt' = stillRefcnt,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Mutant 5: Overwrite untouched slot 1 payloadLen when partial read stopped inside slot 0
  action mutOverwriteUntouchedSlotLen = all {
    ioPhase == PH_DIST_LEN_1,
    ioLen1WasUntouched == true,
    not(ioAlias),
    len1' = 0,
    lenCorruptFault' = true,
    ioPhase' = PH_UNPIN_0,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioIsBlocking' = ioIsBlocking,
    ioFdNonBlock' = ioFdNonBlock, ioParkedFfi' = ioParkedFfi, ioIsRead' = ioIsRead,
    ioAlias' = ioAlias, ioHGen0' = ioHGen0, ioHGen1' = ioHGen1,
    ioPinned0' = ioPinned0, ioPinned1' = ioPinned1,
    ioReqLen0' = ioReqLen0, ioReqLen1' = ioReqLen1, ioRemBytes' = ioRemBytes,
    ioUntouched1ExpectedLen' = ioUntouched1ExpectedLen,
    ioLen1WasUntouched' = ioLen1WasUntouched,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault,
    enclaveBlockFault' = enclaveBlockFault, tryBlockFault' = tryBlockFault,
  }

  // Mutant 6: Allow blocking readv/writev inside enclave without trapping!
  action mutAllowBlockingIovInEnclave = all {
    ioPhase == PH_IDLE,
    ioInEnclave == true,
    slabAlive == true,
    ioPhase' = PH_PIN_0,
    ioIsBlocking' = true,
    ioIsRead' = true,
    ioAlias' = false,
    ioHGen0' = peerGen0,
    ioHGen1' = peerGen1,
    enclaveBlockFault' = true,
    gen0' = gen0, rc0' = rc0, free0' = free0, len0' = len0,
    peerHolds0' = peerHolds0, peerGen0' = peerGen0,
    gen1' = gen1, rc1' = rc1, free1' = free1, len1' = len1,
    peerHolds1' = peerHolds1, peerGen1' = peerGen1,
    slabAlive' = slabAlive, stillRefcnt' = stillRefcnt,
    ioInEnclave' = ioInEnclave, ioFdNonBlock' = ioFdNonBlock,
    ioParkedFfi' = ioParkedFfi,
    ioPinned0' = false, ioPinned1' = false,
    ioReqLen0' = 2, ioReqLen1' = 2, ioRemBytes' = 0,
    ioUntouched1ExpectedLen' = len1,
    ioLen1WasUntouched' = false,
    uafFault' = uafFault, leakFault' = leakFault, doubleFreeFault' = doubleFreeFault,
    orderFault' = orderFault, lenCorruptFault' = lenCorruptFault,
    tryBlockFault' = tryBlockFault,
  }

  // =========================================================================
  // Step relations & safety invariants
  // =========================================================================

  action step = any {
    peerAllocFresh0,
    peerAllocFresh1,
    peerRelease0,
    peerRelease1,
    toggleMode,
    nondet blk = oneOf(Set(false, true))
    nondet isRd = oneOf(Set(false, true))
    nondet al = oneOf(Set(false, true))
    nondet st2 = oneOf(Set(false, true))
    ioBegin(blk, isRd, al, st2),
    ioPin0,
    ioPin1,
    ioRollback0,
    ioPinStillAndPark,
    nondet tot = oneOf(Set(0, 1, 2, 3, 4))
    ioSyscallComplete(tot),
    ioDistLen0,
    ioDistLen1,
    ioUnpin0,
    ioUnpin1,
    ioUnparkFfi,
    ioUnpinStill,
    gcSweepWhenParked,
  }

  action stepMutSkipRollback = any { step, mutSkipPartialPinRollback }
  action stepMutDedupAlias = any { step, mutDedupUnpinAlias }
  action stepMutUnpinBeforeDist = any { step, mutUnpinBeforePayloadDist }
  action stepMutSkipStillPin = any { step, mutSkipStillPinOnBlockingIov }
  action stepMutOverwriteUntouched = any { step, mutOverwriteUntouchedSlotLen }
  action stepMutEnclaveBlock = any { step, mutAllowBlockingIovInEnclave }

  val invNoUaf: bool = not(uafFault) and slabAlive
  val invNoLeaksOrDoubleFree: bool = not(leakFault) and not(doubleFreeFault) and
    (ioPhase == PH_IDLE implies (
      stillRefcnt == 1 and
      rc0 == (if (peerHolds0) 1 else 0) and
      rc1 == (if (peerHolds1) 1 else 0)
    ))
  val invExactRefcntConservation: bool =
    (rc0 == (if (peerHolds0) 1 else 0) + (if (ioPinned0) 1 else 0) + (if (ioAlias and ioPinned1) 1 else 0)) and
    (rc1 == (if (peerHolds1) 1 else 0) + (if (not(ioAlias) and ioPinned1) 1 else 0)) and
    (free0 == (rc0 == 0)) and
    (free1 == (rc1 == 0))
  val invOrderAndLenIntegrity: bool = not(orderFault) and not(lenCorruptFault)
  val invIsolationGuards: bool = not(enclaveBlockFault) and not(tryBlockFault)

  val invAll: bool =
    invNoUaf and
    invNoLeaksOrDoubleFree and
    invExactRefcntConservation and
    invOrderAndLenIntegrity and
    invIsolationGuards
}
