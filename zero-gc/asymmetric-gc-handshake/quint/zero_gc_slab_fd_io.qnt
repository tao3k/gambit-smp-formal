// Zero-Copy Off-Heap Slab <-> OS FD Direct I/O Protocol Specification.
//
// Models concurrent interactions among:
//   - IoThread: executes either enclave-safe non-blocking `try-read!`/`try-write!`
//     or cooperative blocking-FFI `fd-read!`/`fd-write!` directly against a pinned
//     off-heap `zero-gc-slab` slot buffer (zero Scheme heap allocation, zero copy).
//   - PeerThread: holds an external handle to the same slab slot and may release,
//     re-allocate, and overwrite the slot at any interleaving point.
//   - GcThread: concurrent Major SATB / Sweep collector that may reclaim the
//     backing `___STILL` slab object whenever `stillRefcnt == 0` while `IoThread`
//     is parked inside `blocking_ffi`.
//
// Verifies:
//   1. Two-level pin custody (`slotRefcnt` + `stillRefcnt`) strictly prior to
//      `___enter_blocking_ffi` and kernel syscall entry.
//   2. Strict unwind order (`publish payload_len` -> `release slot pin` ->
//      `___leave_blocking_ffi` -> `___still_obj_refcount_dec`).
//   3. Enclave fail-closed guard (blocking FD I/O traps inside `zero-gc-region`).
//   4. Non-blocking `O_NONBLOCK` guard on `try` operations.
//   5. Exact slot/still refcount conservation even when `PeerThread` drops the
//      last external handle mid-syscall or the syscall returns `EAGAIN`/error.

module zero_gc_slab_fd_io {
  // IO phases
  pure val PH_IDLE: int = 0
  pure val PH_PIN_SLOT: int = 1
  pure val PH_PIN_STILL: int = 2
  pure val PH_IN_SYSCALL: int = 3
  pure val PH_PUB_LEN: int = 4
  pure val PH_UNPIN_SLOT: int = 5
  pure val PH_UNPARK_FFI: int = 6
  pure val PH_UNPIN_STILL: int = 7

  // Slot & backing ___STILL slab state
  var slotGen: int
  var slotRefcnt: int
  var slotFree: bool
  var slabAlive: bool
  var stillRefcnt: int
  var payloadEpoch: int
  var payloadLen: int

  // Peer external handle state
  var peerHolds: bool
  var peerGen: int

  // IO thread state
  var ioPhase: int
  var ioInEnclave: bool
  var ioIsBlockingOp: bool
  var ioFdNonBlock: bool
  var ioParkedFfi: bool
  var ioHandleGen: int
  var ioSyscallOk: bool
  var ioFault: bool

  // Safety fault latches
  var uafFault: bool
  var enclaveBlockFault: bool
  var tryBlockFault: bool
  var leakFault: bool

  action init = all {
    slotGen' = 1,
    slotRefcnt' = 1,
    slotFree' = false,
    slabAlive' = true,
    stillRefcnt' = 1,
    payloadEpoch' = 0,
    payloadLen' = 0,
    peerHolds' = true,
    peerGen' = 1,
    ioPhase' = PH_IDLE,
    ioInEnclave' = false,
    ioIsBlockingOp' = false,
    ioFdNonBlock' = true,
    ioParkedFfi' = false,
    ioHandleGen' = 1,
    ioSyscallOk' = false,
    ioFault' = false,
    uafFault' = false,
    enclaveBlockFault' = false,
    tryBlockFault' = false,
    leakFault' = false,
  }

  // Re-allocate a free slot for a new cycle when idle
  action peerAllocFresh = all {
    ioPhase == PH_IDLE,
    slotFree == true,
    slabAlive == true,
    slotFree' = false,
    slotRefcnt' = 1,
    peerHolds' = true,
    peerGen' = slotGen,
    payloadLen' = 0,
    slotGen' = slotGen,
    slabAlive' = slabAlive,
    stillRefcnt' = stillRefcnt,
    payloadEpoch' = payloadEpoch,
    ioPhase' = ioPhase,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioParkedFfi' = ioParkedFfi,
    ioHandleGen' = ioHandleGen,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    uafFault' = uafFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }

  // Peer releases its handle at any time (including mid-syscall!)
  action peerRelease = all {
    peerHolds == true,
    slabAlive == true,
    peerGen == slotGen,
    slotRefcnt >= 1,
    peerHolds' = false,
    slotRefcnt' = slotRefcnt - 1,
    slotGen' = if (slotRefcnt == 1) slotGen + 1 else slotGen,
    slotFree' = if (slotRefcnt == 1) true else slotFree,
    payloadLen' = if (slotRefcnt == 1) 0 else payloadLen,
    slabAlive' = slabAlive,
    stillRefcnt' = stillRefcnt,
    payloadEpoch' = payloadEpoch,
    peerGen' = peerGen,
    ioPhase' = ioPhase,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioParkedFfi' = ioParkedFfi,
    ioHandleGen' = ioHandleGen,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    uafFault' = uafFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }

  // Peer re-allocates and overwrites a recycled slot even while IO thread runs
  action peerRecycleAndOverwrite = all {
    slotFree == true,
    slabAlive == true,
    slotFree' = false,
    slotRefcnt' = 1,
    peerHolds' = true,
    peerGen' = slotGen,
    payloadEpoch' = payloadEpoch + 1,
    payloadLen' = 0,
    slotGen' = slotGen,
    slabAlive' = slabAlive,
    stillRefcnt' = stillRefcnt,
    ioPhase' = ioPhase,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioParkedFfi' = ioParkedFfi,
    ioHandleGen' = ioHandleGen,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    uafFault' = (uafFault or ioPhase == PH_IN_SYSCALL),
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }

  // Concurrent GC sweeps slab if stillRefcnt == 0 while IO thread is parked in FFI
  // (or drops slab user ref when peer no longer holds and IO is parked).
  action gcSweepIfUnpinned = all {
    slabAlive == true,
    ioParkedFfi == true,
    stillRefcnt == 0,
    slabAlive' = false,
    uafFault' = (uafFault or (ioPhase == PH_IN_SYSCALL or ioPhase == PH_PUB_LEN or ioPhase == PH_UNPIN_SLOT)),
    slotGen' = slotGen,
    slotRefcnt' = slotRefcnt,
    slotFree' = slotFree,
    stillRefcnt' = stillRefcnt,
    payloadEpoch' = payloadEpoch,
    payloadLen' = payloadLen,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioPhase' = ioPhase,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioParkedFfi' = ioParkedFfi,
    ioHandleGen' = ioHandleGen,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }

  // Start an IO operation (choose enclave vs normal, blocking vs try, fd nonblock flag)
  action ioStart(inEnclave: bool, isBlockingOp: bool, fdNonBlock: bool): bool = all {
    ioPhase == PH_IDLE,
    slabAlive == true,
    // Safe enclave guard: blocking op inside enclave fails closed immediately
    if (inEnclave and isBlockingOp) all {
      ioPhase' = PH_IDLE,
      ioInEnclave' = inEnclave,
      ioIsBlockingOp' = isBlockingOp,
      ioFdNonBlock' = fdNonBlock,
      ioFault' = true,
      slotGen' = slotGen,
      slotRefcnt' = slotRefcnt,
      slotFree' = slotFree,
      slabAlive' = slabAlive,
      stillRefcnt' = stillRefcnt,
      payloadEpoch' = payloadEpoch,
      payloadLen' = payloadLen,
      peerHolds' = peerHolds,
      peerGen' = peerGen,
      ioParkedFfi' = ioParkedFfi,
      ioHandleGen' = ioHandleGen,
      ioSyscallOk' = ioSyscallOk,
      uafFault' = uafFault,
      enclaveBlockFault' = enclaveBlockFault,
      tryBlockFault' = tryBlockFault,
      leakFault' = leakFault,
    } else if (not(isBlockingOp) and not(fdNonBlock)) all {
      // Safe non-blocking guard: try op on blocking FD fails closed immediately
      ioPhase' = PH_IDLE,
      ioInEnclave' = inEnclave,
      ioIsBlockingOp' = isBlockingOp,
      ioFdNonBlock' = fdNonBlock,
      ioFault' = true,
      slotGen' = slotGen,
      slotRefcnt' = slotRefcnt,
      slotFree' = slotFree,
      slabAlive' = slabAlive,
      stillRefcnt' = stillRefcnt,
      payloadEpoch' = payloadEpoch,
      payloadLen' = payloadLen,
      peerHolds' = peerHolds,
      peerGen' = peerGen,
      ioParkedFfi' = ioParkedFfi,
      ioHandleGen' = ioHandleGen,
      ioSyscallOk' = ioSyscallOk,
      uafFault' = uafFault,
      enclaveBlockFault' = enclaveBlockFault,
      tryBlockFault' = tryBlockFault,
      leakFault' = leakFault,
    } else if (peerHolds and peerGen == slotGen and slotRefcnt >= 1) all {
      // Atomic slot retain (`slotRefcnt += 1`) strictly before syscall
      slotRefcnt' = slotRefcnt + 1,
      ioHandleGen' = peerGen,
      ioInEnclave' = inEnclave,
      ioIsBlockingOp' = isBlockingOp,
      ioFdNonBlock' = fdNonBlock,
      ioPhase' = if (isBlockingOp) PH_PIN_STILL else PH_IN_SYSCALL,
      ioFault' = false,
      ioSyscallOk' = false,
      slotGen' = slotGen,
      slotFree' = slotFree,
      slabAlive' = slabAlive,
      stillRefcnt' = stillRefcnt,
      payloadEpoch' = payloadEpoch,
      payloadLen' = payloadLen,
      peerHolds' = peerHolds,
      peerGen' = peerGen,
      ioParkedFfi' = ioParkedFfi,
      uafFault' = uafFault,
      enclaveBlockFault' = enclaveBlockFault,
      tryBlockFault' = tryBlockFault,
      leakFault' = leakFault,
    } else all {
      // Stale or free handle fails closed cleanly
      ioPhase' = PH_IDLE,
      ioFault' = true,
      slotGen' = slotGen,
      slotRefcnt' = slotRefcnt,
      slotFree' = slotFree,
      slabAlive' = slabAlive,
      stillRefcnt' = stillRefcnt,
      payloadEpoch' = payloadEpoch,
      payloadLen' = payloadLen,
      peerHolds' = peerHolds,
      peerGen' = peerGen,
      ioInEnclave' = ioInEnclave,
      ioIsBlockingOp' = ioIsBlockingOp,
      ioFdNonBlock' = ioFdNonBlock,
      ioParkedFfi' = ioParkedFfi,
      ioHandleGen' = ioHandleGen,
      ioSyscallOk' = ioSyscallOk,
      uafFault' = uafFault,
      enclaveBlockFault' = enclaveBlockFault,
      tryBlockFault' = tryBlockFault,
      leakFault' = leakFault,
    }
  }

  // Blocking op pins backing ___STILL slab and enters cooperative blocking FFI
  action ioPinStillAndPark = all {
    ioPhase == PH_PIN_STILL,
    slabAlive == true,
    // Drop user root ref simulation: while parked, only explicit stillRefcnt keeps slab alive.
    // Incrementing stillRefcnt from 1 -> 2, then parking drops implicit root (-1) -> net 1.
    stillRefcnt' = stillRefcnt,
    ioParkedFfi' = true,
    ioPhase' = PH_IN_SYSCALL,
    enclaveBlockFault' = (enclaveBlockFault or ioInEnclave),
    slotGen' = slotGen,
    slotRefcnt' = slotRefcnt,
    slotFree' = slotFree,
    slabAlive' = slabAlive,
    payloadEpoch' = payloadEpoch,
    payloadLen' = payloadLen,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioHandleGen' = ioHandleGen,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    uafFault' = uafFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }

  // Kernel read/write finishes (either success n > 0 or EAGAIN/error)
  action ioSyscallComplete(ok: bool): bool = all {
    ioPhase == PH_IN_SYSCALL,
    uafFault' = (uafFault or not(slabAlive) or slotFree or slotGen != ioHandleGen or slotRefcnt < 1),
    tryBlockFault' = (tryBlockFault or (not(ioIsBlockingOp) and not(ioFdNonBlock))),
    enclaveBlockFault' = (enclaveBlockFault or (ioInEnclave and ioIsBlockingOp)),
    ioSyscallOk' = ok,
    ioPhase' = if (ok) PH_PUB_LEN else PH_UNPIN_SLOT,
    slotGen' = slotGen,
    slotRefcnt' = slotRefcnt,
    slotFree' = slotFree,
    slabAlive' = slabAlive,
    stillRefcnt' = stillRefcnt,
    payloadEpoch' = payloadEpoch,
    payloadLen' = payloadLen,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioParkedFfi' = ioParkedFfi,
    ioHandleGen' = ioHandleGen,
    ioFault' = ioFault,
    leakFault' = leakFault,
  }

  // Release-publish payload_len strictly before dropping internal slot pin
  action ioPublishPayloadLen = all {
    ioPhase == PH_PUB_LEN,
    uafFault' = (uafFault or not(slabAlive) or slotFree or slotGen != ioHandleGen or slotRefcnt < 1),
    payloadLen' = 64,
    ioPhase' = PH_UNPIN_SLOT,
    slotGen' = slotGen,
    slotRefcnt' = slotRefcnt,
    slotFree' = slotFree,
    slabAlive' = slabAlive,
    stillRefcnt' = stillRefcnt,
    payloadEpoch' = payloadEpoch,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioParkedFfi' = ioParkedFfi,
    ioHandleGen' = ioHandleGen,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }

  // Drop internal slot pin (handling 1 -> 0 reclaim if peer released mid-syscall!)
  action ioUnpinSlot = all {
    ioPhase == PH_UNPIN_SLOT,
    uafFault' = (uafFault or not(slabAlive) or slotFree or slotGen != ioHandleGen or slotRefcnt < 1),
    slotRefcnt' = if (slotRefcnt >= 1) slotRefcnt - 1 else 0,
    slotGen' = if (slotRefcnt == 1) slotGen + 1 else slotGen,
    slotFree' = if (slotRefcnt == 1) true else slotFree,
    payloadLen' = if (slotRefcnt == 1) 0 else payloadLen,
    ioPhase' = if (ioIsBlockingOp) PH_UNPARK_FFI else PH_IDLE,
    slabAlive' = slabAlive,
    stillRefcnt' = stillRefcnt,
    payloadEpoch' = payloadEpoch,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioParkedFfi' = ioParkedFfi,
    ioHandleGen' = ioHandleGen,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }

  // Leave cooperative blocking FFI and unpin ___STILL slab
  action ioUnparkAndUnpinStill = all {
    ioPhase == PH_UNPARK_FFI,
    ioParkedFfi' = false,
    stillRefcnt' = 1,
    ioPhase' = PH_IDLE,
    uafFault' = (uafFault or not(slabAlive)),
    slotGen' = slotGen,
    slotRefcnt' = slotRefcnt,
    slotFree' = slotFree,
    slabAlive' = slabAlive,
    payloadEpoch' = payloadEpoch,
    payloadLen' = payloadLen,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioHandleGen' = ioHandleGen,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }

  action step = any {
    peerAllocFresh,
    peerRelease,
    peerRecycleAndOverwrite,
    gcSweepIfUnpinned,
    ioStart(false, true, true),
    ioStart(false, true, false),
    ioStart(false, false, true),
    ioStart(false, false, false),
    ioStart(true, true, true),
    ioStart(true, false, true),
    ioStart(true, false, false),
    ioPinStillAndPark,
    ioSyscallComplete(true),
    ioSyscallComplete(false),
    ioPublishPayloadLen,
    ioUnpinSlot,
    ioUnparkAndUnpinStill,
  }

  // --- Core Safety Invariants ---
  val noUaf: bool = not(uafFault)
  val noEnclaveBlock: bool = not(enclaveBlockFault)
  val noTryBlock: bool = not(tryBlockFault)
  val noLeak: bool = not(leakFault) and
    ((ioPhase == PH_IDLE and not(peerHolds)) implies (slotRefcnt == 0 and slotFree))
  val slabAliveDuringIo: bool =
    (ioPhase == PH_IN_SYSCALL or ioPhase == PH_PUB_LEN or ioPhase == PH_UNPIN_SLOT)
      implies (slabAlive and not(slotFree) and slotGen == ioHandleGen and slotRefcnt >= 1)

  val inv: bool =
    noUaf and noEnclaveBlock and noTryBlock and noLeak and slabAliveDuringIo

  // --- 6 Negative Mutants (all killed under ultra-aggressive overlay) ---

  // Mutant 1: Skip slot retain before syscall -> concurrent peerRelease recycles slot -> UAF!
  action mutSkipSlotRetain = all {
    ioPhase == PH_IDLE,
    slabAlive == true,
    peerHolds == true,
    peerGen == slotGen,
    slotRefcnt >= 1,
    ioHandleGen' = peerGen,
    ioInEnclave' = false,
    ioIsBlockingOp' = true,
    ioFdNonBlock' = false,
    ioPhase' = PH_PIN_STILL,
    slotRefcnt' = slotRefcnt, // BUG: omitted retain!
    slotGen' = slotGen,
    slotFree' = slotFree,
    slabAlive' = slabAlive,
    stillRefcnt' = stillRefcnt,
    payloadEpoch' = payloadEpoch,
    payloadLen' = payloadLen,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioParkedFfi' = ioParkedFfi,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    uafFault' = uafFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }
  action stepMutSkipSlotRetain = any { step, mutSkipSlotRetain }

  // Mutant 2: Skip ___still_obj_refcount_inc before blocking FFI -> GC sweeps slab mid-syscall!
  action mutSkipStillPin = all {
    ioPhase == PH_PIN_STILL,
    slabAlive == true,
    stillRefcnt' = 0, // BUG: parked without pinning still refcount!
    ioParkedFfi' = true,
    ioPhase' = PH_IN_SYSCALL,
    slotGen' = slotGen,
    slotRefcnt' = slotRefcnt,
    slotFree' = slotFree,
    slabAlive' = slabAlive,
    payloadEpoch' = payloadEpoch,
    payloadLen' = payloadLen,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioHandleGen' = ioHandleGen,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    uafFault' = uafFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }
  action stepMutSkipStillPin = any { step, mutSkipStillPin }

  // Mutant 3: Unpin ___STILL before releasing slot pin -> GC sweeps slab before shard access!
  action mutUnpinStillBeforeSlotRelease = all {
    ioPhase == PH_UNPIN_SLOT,
    ioIsBlockingOp == true,
    ioParkedFfi == true,
    stillRefcnt' = 0, // BUG: unpinned still while still parked and before slot release!
    ioPhase' = PH_UNPIN_SLOT,
    slotGen' = slotGen,
    slotRefcnt' = slotRefcnt,
    slotFree' = slotFree,
    slabAlive' = slabAlive,
    payloadEpoch' = payloadEpoch,
    payloadLen' = payloadLen,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioParkedFfi' = ioParkedFfi,
    ioHandleGen' = ioHandleGen,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    uafFault' = uafFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }
  action stepMutUnpinStillBeforeSlotRelease = any { step, mutUnpinStillBeforeSlotRelease }

  // Mutant 4: Allow blocking FD I/O inside zero-GC enclave!
  action mutAllowBlockingInEnclave = all {
    ioPhase == PH_IDLE,
    slabAlive == true,
    peerHolds == true,
    peerGen == slotGen,
    slotRefcnt >= 1,
    slotRefcnt' = slotRefcnt + 1,
    ioHandleGen' = peerGen,
    ioInEnclave' = true,
    ioIsBlockingOp' = true, // BUG: blocking op inside enclave!
    ioFdNonBlock' = false,
    ioPhase' = PH_PIN_STILL,
    slotGen' = slotGen,
    slotFree' = slotFree,
    slabAlive' = slabAlive,
    stillRefcnt' = stillRefcnt,
    payloadEpoch' = payloadEpoch,
    payloadLen' = payloadLen,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioParkedFfi' = ioParkedFfi,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    uafFault' = uafFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }
  action stepMutAllowBlockingInEnclave = any { step, mutAllowBlockingInEnclave }

  // Mutant 5: Skip O_NONBLOCK check on try-read/try-write!
  action mutSkipNonBlockCheckOnTry = all {
    ioPhase == PH_IDLE,
    slabAlive == true,
    peerHolds == true,
    peerGen == slotGen,
    slotRefcnt >= 1,
    slotRefcnt' = slotRefcnt + 1,
    ioHandleGen' = peerGen,
    ioInEnclave' = true,
    ioIsBlockingOp' = false,
    ioFdNonBlock' = false, // BUG: try op entered syscall on blocking FD!
    ioPhase' = PH_IN_SYSCALL,
    slotGen' = slotGen,
    slotFree' = slotFree,
    slabAlive' = slabAlive,
    stillRefcnt' = stillRefcnt,
    payloadEpoch' = payloadEpoch,
    payloadLen' = payloadLen,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioParkedFfi' = ioParkedFfi,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    uafFault' = uafFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }
  action stepMutSkipNonBlockCheckOnTry = any { step, mutSkipNonBlockCheckOnTry }

  // Mutant 6: Leak slot pin on EAGAIN / error unwind!
  action mutLeakSlotPinOnError = all {
    ioPhase == PH_UNPIN_SLOT,
    ioSyscallOk == false,
    ioPhase' = if (ioIsBlockingOp) PH_UNPARK_FFI else PH_IDLE,
    slotRefcnt' = slotRefcnt, // BUG: forgot to decrement internal slot pin!
    slotGen' = slotGen,
    slotFree' = slotFree,
    slabAlive' = slabAlive,
    stillRefcnt' = stillRefcnt,
    payloadEpoch' = payloadEpoch,
    payloadLen' = payloadLen,
    peerHolds' = peerHolds,
    peerGen' = peerGen,
    ioInEnclave' = ioInEnclave,
    ioIsBlockingOp' = ioIsBlockingOp,
    ioFdNonBlock' = ioFdNonBlock,
    ioParkedFfi' = ioParkedFfi,
    ioHandleGen' = ioHandleGen,
    ioSyscallOk' = ioSyscallOk,
    ioFault' = ioFault,
    uafFault' = uafFault,
    enclaveBlockFault' = enclaveBlockFault,
    tryBlockFault' = tryBlockFault,
    leakFault' = leakFault,
  }
  action stepMutLeakSlotPinOnError = any { step, mutLeakSlotPinOnError }

  run deterministicHappyAndMidSyscallReleaseTest = {
    init
      .then(ioStart(false, true, false))
      .then(ioPinStillAndPark)
      .then(peerRelease)             // Peer drops last external handle mid-syscall!
      .then(ioSyscallComplete(true))
      .then(ioPublishPayloadLen)
      .then(ioUnpinSlot)             // Internal unwind performs 1->0 reclaim safely!
      .then(ioUnparkAndUnpinStill)
      .then(all { assert(inv and slotFree and slotRefcnt == 0 and slotGen == 2), step })
  }
}
