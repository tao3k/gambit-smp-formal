// Program P23 / Stage M71 / Phase C124 — Formal Specification
// Models:
//   (1) Single-C-block fused edge-triggered I/O park (`%io-park-edge-and-pop-c!`)
//       + single-C-block fast event dispatch (`%io-dispatch-fast-c!`) under
//       stripe-locked 2-variable Dekker (`has_waiter` seq_cst vs monotonic `gen`
//       seq_cst) + concurrent `kevent` harvest and `close(fd)` drain.
//   (2) Zero-spin blocking-pool carrier handoff (`pause-limit = 0` when
//       `bp.pending > 0`) without `%parker-evict-for-blocking!` (carriers
//       sleeping in `__ulock_wait` inside `___BEGIN_BLOCKING_FFI` already
//       detached their VM processors; job completion wakes both `parker` and
//       `bp.car-cv`) + exact-demand worker signaling (`min(idle, pend)`).

module fiber_fused_io_park_and_blocking_handoff_smp {
  // --- Part 1: Fused C Edge-Triggered I/O Park & Dispatch ---
  // fdGen          : monotonic readiness epoch in C FD slab
  // seenGen        : epoch snapshotted before EAGAIN syscall
  // hasWaiter      : C FD slab waiter bit (Dekker variable 1)
  // rFast          : Scheme slot[6] single direct waiter (false=empty, true=fk parked)
  // fdClosed       : bool (closed under stripe lock)
  // ioPhase        : 0=BEFORE_SYSCALL, 1=EAGAIN_SEEN, 2=PARKED, 3=WOKEN_OR_RETRY
  // kernelPending  : bool (an edge arrived in kernel kqueue not yet harvested)
  // ioWakeCount    : number of times parked fk was woken (MUST be <= 1!)

  var fdGen: int
  var seenGen: int
  var hasWaiter: bool
  var rFast: bool
  var fdClosed: bool
  var ioPhase: int
  var kernelPending: bool
  var ioWakeCount: int

  // --- Part 2: Blocking-Pool Carrier Handoff (No-Evict-Sleeping-Parker) ---
  // bpPending      : queued + in-flight blocking jobs
  // bpIdleWorkers  : blocking pool workers parked on bp.cv
  // bpActiveWorkers: blocking pool workers awake/running
  // ulockCarriers  : carriers asleep in __ulock_wait (VM proc ALREADY free!)
  // carCvCarriers  : carriers parked on bp.car-cv (VM proc ALREADY free!)
  // awakeCarriers  : carriers currently awake on VM procs
  // globalPending  : completed fiber-task continuations in sched global-q
  // parkerSeq      : monotonic __ulock_wait wakeup epoch
  // seenParkerSeq  : epoch observed when ulockCarriers entered __ulock_wait

  var bpPending: int
  var bpIdleWorkers: int
  var bpActiveWorkers: int
  var ulockCarriers: int
  var carCvCarriers: int
  var awakeCarriers: int
  var globalPending: int
  var parkerSeq: int
  var seenParkerSeq: int

  action init = all {
    fdGen' = 0,
    seenGen' = 0,
    hasWaiter' = false,
    rFast' = false,
    fdClosed' = false,
    ioPhase' = 0,
    kernelPending' = false,
    ioWakeCount' = 0,
    bpPending' = 0,
    bpIdleWorkers' = 1,
    bpActiveWorkers' = 0,
    ulockCarriers' = 1,
    carCvCarriers' = 0,
    awakeCarriers' = 1,
    globalPending' = 0,
    parkerSeq' = 0,
    seenParkerSeq' = 0,
  }

  // I/O Fiber snapshots fdGen before non-blocking read() -> EAGAIN
  action ioSnapshotEagain = all {
    ioPhase == 0,
    not(fdClosed),
    seenGen' = fdGen,
    ioPhase' = 1,
    fdGen' = fdGen, hasWaiter' = hasWaiter, rFast' = rFast,
    fdClosed' = fdClosed, kernelPending' = kernelPending, ioWakeCount' = ioWakeCount,
    bpPending' = bpPending, bpIdleWorkers' = bpIdleWorkers, bpActiveWorkers' = bpActiveWorkers,
    ulockCarriers' = ulockCarriers, carCvCarriers' = carCvCarriers, awakeCarriers' = awakeCarriers,
    globalPending' = globalPending, parkerSeq' = parkerSeq, seenParkerSeq' = seenParkerSeq,
  }

  // Fused C %io-park-edge-and-pop-c! under stripe lock:
  //   Step 1: hasWaiter = true (seq_cst)
  //   Step 2: re-read fdGen (seq_cst); if != seenGen -> abort (clear hasWaiter, retry)
  //           else -> install rFast = true and park!
  action ioFusedPark = all {
    ioPhase == 1,
    if (fdClosed) all {
      ioPhase' = 3,
      hasWaiter' = hasWaiter,
      rFast' = rFast,
    } else if (fdGen != seenGen) all {
      // Dekker abort: epoch already advanced -> clear hasWaiter (no other waiter) and retry
      hasWaiter' = false,
      rFast' = false,
      ioPhase' = 3,
    } else all {
      // Dekker commit: publish hasWaiter + install rFast atomically under stripe lock
      hasWaiter' = true,
      rFast' = true,
      ioPhase' = 2,
    },
    fdGen' = fdGen, seenGen' = seenGen, fdClosed' = fdClosed,
    kernelPending' = kernelPending, ioWakeCount' = ioWakeCount,
    bpPending' = bpPending, bpIdleWorkers' = bpIdleWorkers, bpActiveWorkers' = bpActiveWorkers,
    ulockCarriers' = ulockCarriers, carCvCarriers' = carCvCarriers, awakeCarriers' = awakeCarriers,
    globalPending' = globalPending, parkerSeq' = parkerSeq, seenParkerSeq' = seenParkerSeq,
  }

  // Kernel edge arrives on fd (e.g. peer writes pipe/socket)
  action ioKernelEdgeArrive = all {
    not(fdClosed),
    not(kernelPending),
    fdGen < 4,
    kernelPending' = true,
    fdGen' = fdGen, seenGen' = seenGen, hasWaiter' = hasWaiter, rFast' = rFast,
    fdClosed' = fdClosed, ioPhase' = ioPhase, ioWakeCount' = ioWakeCount,
    bpPending' = bpPending, bpIdleWorkers' = bpIdleWorkers, bpActiveWorkers' = bpActiveWorkers,
    ulockCarriers' = ulockCarriers, carCvCarriers' = carCvCarriers, awakeCarriers' = awakeCarriers,
    globalPending' = globalPending, parkerSeq' = parkerSeq, seenParkerSeq' = seenParkerSeq,
  }

  // kevent harvests edge: bumps fdGen (seq_cst), reads hasWaiter (seq_cst);
  // if hasWaiter, runs fused C %io-dispatch-fast-c! under stripe lock to pop rFast & clear hasWaiter.
  action ioKeventHarvestAndFastDispatch = all {
    kernelPending,
    kernelPending' = false,
    fdGen' = fdGen + 1,
    if (hasWaiter and rFast) all {
      rFast' = false,
      hasWaiter' = false,
      ioWakeCount' = ioWakeCount + 1,
      ioPhase' = 3,
    } else all {
      rFast' = rFast,
      hasWaiter' = if (hasWaiter) false else hasWaiter,
      ioWakeCount' = ioWakeCount,
      ioPhase' = ioPhase,
    },
    seenGen' = seenGen, fdClosed' = fdClosed,
    bpPending' = bpPending, bpIdleWorkers' = bpIdleWorkers, bpActiveWorkers' = bpActiveWorkers,
    ulockCarriers' = ulockCarriers, carCvCarriers' = carCvCarriers, awakeCarriers' = awakeCarriers,
    globalPending' = globalPending, parkerSeq' = parkerSeq, seenParkerSeq' = seenParkerSeq,
  }

  // Close fd under stripe lock: drains rFast if parked and clears hasWaiter
  action ioCloseFd = all {
    not(fdClosed),
    fdClosed' = true,
    hasWaiter' = false,
    if (rFast) all {
      rFast' = false,
      ioWakeCount' = ioWakeCount + 1,
      ioPhase' = 3,
    } else all {
      rFast' = false,
      ioWakeCount' = ioWakeCount,
      ioPhase' = ioPhase,
    },
    fdGen' = fdGen, seenGen' = seenGen, kernelPending' = kernelPending,
    bpPending' = bpPending, bpIdleWorkers' = bpIdleWorkers, bpActiveWorkers' = bpActiveWorkers,
    ulockCarriers' = ulockCarriers, carCvCarriers' = carCvCarriers, awakeCarriers' = awakeCarriers,
    globalPending' = globalPending, parkerSeq' = parkerSeq, seenParkerSeq' = seenParkerSeq,
  }

  // --- Blocking-Pool Actions (No-Evict-Sleeping-Parker + Exact-Demand Signal) ---

  // Awake carrier submits 1 blocking job:
  //   - Increments bpPending
  //   - Wakes min(bpIdleWorkers, bpPending) blocking workers (exact demand!)
  //   - Does NOT evict ulockCarriers (their VM procs are already detached!)
  action bpSubmitJob = all {
    awakeCarriers > 0,
    bpPending < 3,
    bpPending' = bpPending + 1,
    if (bpIdleWorkers > 0) all {
      bpIdleWorkers' = bpIdleWorkers - 1,
      bpActiveWorkers' = bpActiveWorkers + 1,
    } else all {
      bpIdleWorkers' = bpIdleWorkers,
      bpActiveWorkers' = bpActiveWorkers,
    },
    ulockCarriers' = ulockCarriers,
    carCvCarriers' = carCvCarriers,
    awakeCarriers' = awakeCarriers,
    globalPending' = globalPending,
    parkerSeq' = parkerSeq,
    seenParkerSeq' = seenParkerSeq,
    fdGen' = fdGen, seenGen' = seenGen, hasWaiter' = hasWaiter, rFast' = rFast,
    fdClosed' = fdClosed, ioPhase' = ioPhase, kernelPending' = kernelPending, ioWakeCount' = ioWakeCount,
  }

  // Idle awake carrier sees bpPending > 0 (pause-limit = 0!) -> parks on bp.car-cv immediately
  action bpCarrierParkOnCarCv = all {
    awakeCarriers > 0,
    bpPending > 0,
    globalPending == 0,
    awakeCarriers' = awakeCarriers - 1,
    carCvCarriers' = carCvCarriers + 1,
    bpPending' = bpPending, bpIdleWorkers' = bpIdleWorkers, bpActiveWorkers' = bpActiveWorkers,
    ulockCarriers' = ulockCarriers, globalPending' = globalPending,
    parkerSeq' = parkerSeq, seenParkerSeq' = seenParkerSeq,
    fdGen' = fdGen, seenGen' = seenGen, hasWaiter' = hasWaiter, rFast' = rFast,
    fdClosed' = fdClosed, ioPhase' = ioPhase, kernelPending' = kernelPending, ioWakeCount' = ioWakeCount,
  }

  // Blocking worker finishes a job:
  //   - Decrements bpPending
  //   - Enqueues completion task to globalPending and wakes BOTH parker (if ulock) AND car-cv (if parked)!
  action bpWorkerCompleteJob = all {
    bpActiveWorkers > 0,
    bpPending > 0,
    bpPending' = bpPending - 1,
    globalPending' = globalPending + 1,
    // Wake carCvCarriers if any, or ulockCarriers via parkerSeq++
    if (carCvCarriers > 0) all {
      carCvCarriers' = carCvCarriers - 1,
      awakeCarriers' = awakeCarriers + 1,
      ulockCarriers' = ulockCarriers,
      parkerSeq' = parkerSeq + 1,
    } else if (ulockCarriers > 0) all {
      ulockCarriers' = ulockCarriers - 1,
      awakeCarriers' = awakeCarriers + 1,
      carCvCarriers' = carCvCarriers,
      parkerSeq' = parkerSeq + 1,
    } else all {
      carCvCarriers' = carCvCarriers,
      ulockCarriers' = ulockCarriers,
      awakeCarriers' = awakeCarriers,
      parkerSeq' = parkerSeq,
    },
    bpIdleWorkers' = bpIdleWorkers,
    bpActiveWorkers' = bpActiveWorkers,
    seenParkerSeq' = seenParkerSeq,
    fdGen' = fdGen, seenGen' = seenGen, hasWaiter' = hasWaiter, rFast' = rFast,
    fdClosed' = fdClosed, ioPhase' = ioPhase, kernelPending' = kernelPending, ioWakeCount' = ioWakeCount,
  }

  // Awake carrier consumes a completed task from globalPending
  action bpCarrierConsumeGlobal = all {
    awakeCarriers > 0,
    globalPending > 0,
    globalPending' = globalPending - 1,
    bpPending' = bpPending, bpIdleWorkers' = bpIdleWorkers, bpActiveWorkers' = bpActiveWorkers,
    ulockCarriers' = ulockCarriers, carCvCarriers' = carCvCarriers, awakeCarriers' = awakeCarriers,
    parkerSeq' = parkerSeq, seenParkerSeq' = seenParkerSeq,
    fdGen' = fdGen, seenGen' = seenGen, hasWaiter' = hasWaiter, rFast' = rFast,
    fdClosed' = fdClosed, ioPhase' = ioPhase, kernelPending' = kernelPending, ioWakeCount' = ioWakeCount,
  }

  action step = any {
    ioSnapshotEagain,
    ioFusedPark,
    ioKernelEdgeArrive,
    ioKeventHarvestAndFastDispatch,
    ioCloseFd,
    bpSubmitJob,
    bpCarrierParkOnCarCv,
    bpWorkerCompleteJob,
    bpCarrierConsumeGlobal,
  }

  // INV-1: Fused I/O waiter woken at most once
  val invIoAtMostOnce: bool = ioWakeCount <= 1

  // INV-2: Zero lost I/O edge — if fiber is PARKED (ioPhase == 2) and fdGen advanced
  // past seenGen or fdClosed, that is impossible (Dekker + stripe lock prevents it!)
  val invIoNoLostEdge: bool =
    (ioPhase == 2) implies (rFast and hasWaiter and not(fdClosed) and fdGen == seenGen)

  // INV-3: No dangling waiter bit after close
  val invIoCleanClose: bool =
    fdClosed implies (not(rFast) and not(hasWaiter))

  // INV-4: Blocking-pool work conservation — if blocking jobs are pending, at least
  // one blocking worker is active (zero stranded blocking jobs!)
  val invBpProgress: bool =
    (bpPending > 0) implies (bpActiveWorkers > 0)

  // INV-5: Carrier wakeup liveness — if completed tasks sit in globalPending, at least
  // one carrier is awake (even without %parker-evict-for-blocking!)
  val invBpNoLostCarrierWake: bool =
    (globalPending > 0) implies (awakeCarriers > 0)

  // INV-6: Exact carrier conservation (total carriers == 2)
  val invCarrierConservation: bool =
    (ulockCarriers + carCvCarriers + awakeCarriers) == 2

  val invAll: bool =
    invIoAtMostOnce and
    invIoNoLostEdge and
    invIoCleanClose and
    invBpProgress and
    invBpNoLostCarrierWake and
    invCarrierConservation
}
