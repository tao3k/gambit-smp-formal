// -*- mode: quint -*-
// Program P9 / Stage M57 / Phase C110 Formal Model:
//   1. Atomic Reference-Counted Admission (rtAdmit: closed bit 0 + inFlight<<1)
//      protecting concurrent external fiber-runtime-spawn / fiber-runtime-block-on
//      against concurrent fiber-runtime-shutdown! (zero spawn-after-drain, zero orphaned tasks).
//   2. Per-call completion handle independence: block-on task A completes immediately
//      while background spawned task B is still running; shutdown drains B before exit.
//   3. Unified 2-level lazy chunked Scheme FD directory (chunkInstalled never overwritten).

module fiber_rt_admit_spawn_shutdown_smp {
  // Admission state
  var rtClosed: bool
  var inFlightAdmits: int
  var extSpawned: int
  var completed: int
  var shutdownPhase: int   // 0=OPEN, 1=DRAINING_ADMITS, 2=DRAINING_TASKS, 3=STOPPED

  // External Task A (block-on) & Task B (background spawn):
  // 0=not-started, 1=admitted(enqueuing), 2=queued/running, 3=done, 4=rejected(closed)
  var taskA: int
  var taskB: int
  var callerAReturned: bool

  // 2-level lazy Scheme FD chunk directory (chunk 0 for fd=5, chunk 5 for fd=5120)
  var chunk0Installed: bool
  var chunk5Installed: bool
  var chunk0SlotCount: int
  var chunk5SlotCount: int

  action init = all {
    rtClosed' = false,
    inFlightAdmits' = 0,
    extSpawned' = 0,
    completed' = 0,
    shutdownPhase' = 0,
    taskA' = 0,
    taskB' = 0,
    callerAReturned' = false,
    chunk0Installed' = false,
    chunk5Installed' = false,
    chunk0SlotCount' = 0,
    chunk5SlotCount' = 0,
  }

  // Task A (block-on) attempts admission: CAS (+2) iff not closed
  action taskAAdmit = all {
    taskA == 0,
    if (rtClosed) all {
      taskA' = 4,
      inFlightAdmits' = inFlightAdmits,
    } else all {
      taskA' = 1,
      inFlightAdmits' = inFlightAdmits + 1,
    },
    rtClosed' = rtClosed, extSpawned' = extSpawned, completed' = completed,
    shutdownPhase' = shutdownPhase, taskB' = taskB, callerAReturned' = callerAReturned,
    chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed,
    chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  action taskAEnqueueAndReleaseAdmit = all {
    taskA == 1,
    taskA' = 2,
    extSpawned' = extSpawned + 1,
    inFlightAdmits' = inFlightAdmits - 1,
    rtClosed' = rtClosed, completed' = completed, shutdownPhase' = shutdownPhase,
    taskB' = taskB, callerAReturned' = callerAReturned,
    chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed,
    chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  action taskAComplete = all {
    taskA == 2,
    shutdownPhase < 3,
    taskA' = 3,
    completed' = completed + 1,
    rtClosed' = rtClosed, inFlightAdmits' = inFlightAdmits, extSpawned' = extSpawned,
    shutdownPhase' = shutdownPhase, taskB' = taskB, callerAReturned' = callerAReturned,
    chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed,
    chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  // Caller A returns from block-on immediately upon taskA == 3 (even if taskB == 2!)
  action callerAReturn = all {
    taskA == 3,
    not(callerAReturned),
    callerAReturned' = true,
    rtClosed' = rtClosed, inFlightAdmits' = inFlightAdmits, extSpawned' = extSpawned,
    completed' = completed, shutdownPhase' = shutdownPhase, taskA' = taskA, taskB' = taskB,
    chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed,
    chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  // Task B (background spawn) attempts admission
  action taskBAdmit = all {
    taskB == 0,
    if (rtClosed) all {
      taskB' = 4,
      inFlightAdmits' = inFlightAdmits,
    } else all {
      taskB' = 1,
      inFlightAdmits' = inFlightAdmits + 1,
    },
    rtClosed' = rtClosed, extSpawned' = extSpawned, completed' = completed,
    shutdownPhase' = shutdownPhase, taskA' = taskA, callerAReturned' = callerAReturned,
    chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed,
    chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  action taskBEnqueueAndReleaseAdmit = all {
    taskB == 1,
    taskB' = 2,
    extSpawned' = extSpawned + 1,
    inFlightAdmits' = inFlightAdmits - 1,
    rtClosed' = rtClosed, completed' = completed, shutdownPhase' = shutdownPhase,
    taskA' = taskA, callerAReturned' = callerAReturned,
    chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed,
    chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  action taskBComplete = all {
    taskB == 2,
    shutdownPhase < 3,
    taskB' = 3,
    completed' = completed + 1,
    rtClosed' = rtClosed, inFlightAdmits' = inFlightAdmits, extSpawned' = extSpawned,
    shutdownPhase' = shutdownPhase, taskA' = taskA, callerAReturned' = callerAReturned,
    chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed,
    chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  // Graceful shutdown phase 0 -> 1: atomically set CLOSED bit 0
  action shutdownCloseAdmission = all {
    shutdownPhase == 0,
    rtClosed' = true,
    shutdownPhase' = 1,
    inFlightAdmits' = inFlightAdmits, extSpawned' = extSpawned, completed' = completed,
    taskA' = taskA, taskB' = taskB, callerAReturned' = callerAReturned,
    chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed,
    chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  // Graceful shutdown phase 1 -> 2: wait until inFlightAdmits == 0
  action shutdownWaitAdmitsDrained = all {
    shutdownPhase == 1,
    inFlightAdmits == 0,
    shutdownPhase' = 2,
    rtClosed' = rtClosed, inFlightAdmits' = inFlightAdmits, extSpawned' = extSpawned,
    completed' = completed, taskA' = taskA, taskB' = taskB, callerAReturned' = callerAReturned,
    chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed,
    chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  // Graceful shutdown phase 2 -> 3: wait until completed == extSpawned, then stop carriers
  action shutdownDrainTasksAndStop = all {
    shutdownPhase == 2,
    completed == extSpawned,
    shutdownPhase' = 3,
    rtClosed' = rtClosed, inFlightAdmits' = inFlightAdmits, extSpawned' = extSpawned,
    completed' = completed, taskA' = taskA, taskB' = taskB, callerAReturned' = callerAReturned,
    chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed,
    chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  // Lazy 2-level Scheme FD chunk install (monotonic: once installed, never overwritten)
  action installFdInChunk0 = all {
    chunk0SlotCount < 2,
    chunk0Installed' = true,
    chunk0SlotCount' = chunk0SlotCount + 1,
    chunk5Installed' = chunk5Installed, chunk5SlotCount' = chunk5SlotCount,
    rtClosed' = rtClosed, inFlightAdmits' = inFlightAdmits, extSpawned' = extSpawned,
    completed' = completed, shutdownPhase' = shutdownPhase,
    taskA' = taskA, taskB' = taskB, callerAReturned' = callerAReturned,
  }

  action installFdInChunk5 = all {
    chunk5SlotCount < 2,
    chunk5Installed' = true,
    chunk5SlotCount' = chunk5SlotCount + 1,
    chunk0Installed' = chunk0Installed, chunk0SlotCount' = chunk0SlotCount,
    rtClosed' = rtClosed, inFlightAdmits' = inFlightAdmits, extSpawned' = extSpawned,
    completed' = completed, shutdownPhase' = shutdownPhase,
    taskA' = taskA, taskB' = taskB, callerAReturned' = callerAReturned,
  }

  action step = any {
    taskAAdmit,
    taskAEnqueueAndReleaseAdmit,
    taskAComplete,
    callerAReturn,
    taskBAdmit,
    taskBEnqueueAndReleaseAdmit,
    taskBComplete,
    shutdownCloseAdmission,
    shutdownWaitAdmitsDrained,
    shutdownDrainTasksAndStop,
    installFdInChunk0,
    installFdInChunk5,
  }

  // ---- Safety Invariants ----

  // 1. No spawn-after-drain: once in phase >= 2, no task can be in state 1 (enqueuing)
  val noSpawnAfterDrainInv =
    (shutdownPhase >= 2 implies (inFlightAdmits == 0 and taskA != 1 and taskB != 1))

  // 2. Zero orphaned tasks: once STOPPED (phase == 3), every admitted task MUST be done (3), never 1 or 2
  val zeroOrphanOnStopInv =
    (shutdownPhase == 3 implies (completed == extSpawned and taskA != 1 and taskA != 2 and taskB != 1 and taskB != 2))

  // 3. Exact task accounting & caller return soundness
  val accountingInv =
    (completed <= extSpawned) and
    (inFlightAdmits >= 0) and
    (callerAReturned implies taskA == 3)

  // 4. Chunk directory soundness: any slot count > 0 implies its chunk is installed
  val chunkDirInv =
    (chunk0SlotCount > 0 implies chunk0Installed) and
    (chunk5SlotCount > 0 implies chunk5Installed)

  val allInv = noSpawnAfterDrainInv and zeroOrphanOnStopInv and accountingInv and chunkDirInv

  // ---- Deterministic Tests ----

  // Block-on A returns immediately while background spawn B is still running; shutdown drains B cleanly!
  run blockOnIndependentOfBackgroundSpawnTest =
    init
      .then(taskBAdmit)
      .then(taskBEnqueueAndReleaseAdmit)  // B running in background
      .then(taskAAdmit)
      .then(taskAEnqueueAndReleaseAdmit)
      .then(taskAComplete)
      .then(callerAReturn)                // A returns while B is STILL running (taskB == 2)!
      .then(all {
        assert(callerAReturned and taskB == 2 and allInv),
        shutdownCloseAdmission,
      })
      .then(shutdownWaitAdmitsDrained)
      .then(taskBComplete)                // B finishes before shutdown stops carriers
      .then(shutdownDrainTasksAndStop)
      .then(all {
        assert(shutdownPhase == 3 and completed == 2 and allInv),
        init,
      })

  // Concurrent shutdown during in-flight admission waits for admission to finish & task to complete
  run shutdownWaitsForInFlightAdmissionTest =
    init
      .then(taskAAdmit)                   // inFlightAdmits == 1
      .then(shutdownCloseAdmission)       // closed=true, phase=1
      .then(taskBAdmit)                   // B rejected (taskB == 4) because rtClosed!
      .then(taskAEnqueueAndReleaseAdmit)  // A finishes admission -> inFlightAdmits == 0
      .then(shutdownWaitAdmitsDrained)    // phase -> 2
      .then(taskAComplete)
      .then(shutdownDrainTasksAndStop)    // phase -> 3
      .then(all {
        assert(taskA == 3 and taskB == 4 and shutdownPhase == 3 and allInv),
        init,
      })

  // High FD (> 4096, chunk 5) installs cleanly without touching chunk 0
  run highFdChunkDirectoryTest =
    init
      .then(installFdInChunk5)
      .then(all {
        assert(chunk5Installed and not(chunk0Installed) and chunk5SlotCount == 1 and allInv),
        installFdInChunk0,
      })
      .then(all {
        assert(chunk0Installed and chunk5Installed and allInv),
        step,
      })
}
