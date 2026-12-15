// -*- mode: quint -*-
// Program P8 / Stage M56 / Phase C109 Formal Model (Adversarially Hardened):
//   1. Lock-free C-side per-fd readiness epoch (cGen) + hasWaiter Dekker filter
//      (zero-lock absorption of zero-waiter edges; single source of truth via dynamic chunked slab).
//   2. Persistent multi-epoch fiber-runtime with monotonic odd/even epochSeq CAS (2k=IDLE, 2k+1=RUNNING)
//      and TWO concurrent carriers explicitly modeling stale Carrier-2 preemption across Epoch 1 -> Epoch 2
//      (proving complete ABA immunity!).

module fiber_persistent_rt_and_c_dekker_io_smp {
  // ---- Part 1: C-side lock-free gen + hasWaiter Dekker filter ----
  // pcA, pcB: 0=idle, 1=snapshotted cGen, 2=saw EAGAIN, 3=parked, 4=done
  var readable: bool
  var kernelEdge: bool
  var cGen: int
  var hasWaiter: bool
  var rFast: int        // 0=none, 1=A, 2=B
  var rList: int        // 0=none, 1=A, 2=B
  var pcA: int
  var pcB: int
  var seenA: int
  var seenB: int
  var wakesA: int
  var wakesB: int

  // ---- Part 2: Persistent multi-epoch fiber-runtime with 2 concurrent carriers ----
  // epochSeq: even (2k) = IDLE (epoch k completed), odd (2k+1) = RUNNING (epoch k+1 active)
  var epochSeq: int
  var shutdown: bool
  var spawned: int
  var completed: int
  var rootDone: bool
  var carriersExited: int
  var staleSnapC2: int  // -1 = none; odd e = delayed Carrier 2 observed quiescence at epoch e

  action init = all {
    readable' = false,
    kernelEdge' = false,
    cGen' = 0,
    hasWaiter' = false,
    rFast' = 0,
    rList' = 0,
    pcA' = 0,
    pcB' = 0,
    seenA' = -1,
    seenB' = -1,
    wakesA' = 0,
    wakesB' = 0,
    epochSeq' = 0,
    shutdown' = false,
    spawned' = 0,
    completed' = 0,
    rootDone' = true,
    carriersExited' = 0,
    staleSnapC2' = -1,
  }

  // ---- Part 1: C-Side Dekker Filter Actions ----

  action peerWrite = all {
    readable' = true,
    kernelEdge' = true,
    cGen' = cGen, hasWaiter' = hasWaiter, rFast' = rFast, rList' = rList,
    pcA' = pcA, pcB' = pcB, seenA' = seenA, seenB' = seenB,
    wakesA' = wakesA, wakesB' = wakesB,
    epochSeq' = epochSeq, shutdown' = shutdown, spawned' = spawned,
    completed' = completed, rootDone' = rootDone,
    carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
  }

  action cPollerHarvest = all {
    kernelEdge,
    kernelEdge' = false,
    cGen' = cGen + 1,
    readable' = readable,
    if (not(hasWaiter)) all {
      hasWaiter' = false,
      rFast' = rFast, rList' = rList,
      pcA' = pcA, pcB' = pcB, wakesA' = wakesA, wakesB' = wakesB,
    } else all {
      hasWaiter' = false,
      rFast' = 0, rList' = 0,
      pcA' = if (rFast == 1 or rList == 1) 0 else pcA,
      pcB' = if (rFast == 2 or rList == 2) 0 else pcB,
      wakesA' = if (rFast == 1 or rList == 1) wakesA + 1 else wakesA,
      wakesB' = if (rFast == 2 or rList == 2) wakesB + 1 else wakesB,
    },
    seenA' = seenA, seenB' = seenB,
    epochSeq' = epochSeq, shutdown' = shutdown, spawned' = spawned,
    completed' = completed, rootDone' = rootDone,
    carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
  }

  action readerASnapshot = all {
    pcA == 0,
    pcA' = 1, seenA' = cGen,
    readable' = readable, kernelEdge' = kernelEdge, cGen' = cGen,
    hasWaiter' = hasWaiter, rFast' = rFast, rList' = rList,
    pcB' = pcB, seenB' = seenB, wakesA' = wakesA, wakesB' = wakesB,
    epochSeq' = epochSeq, shutdown' = shutdown, spawned' = spawned,
    completed' = completed, rootDone' = rootDone,
    carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
  }

  action readerATryRead = all {
    pcA == 1,
    if (readable) all { readable' = false, pcA' = 4 }
    else all { readable' = readable, pcA' = 2 },
    kernelEdge' = kernelEdge, cGen' = cGen, hasWaiter' = hasWaiter,
    rFast' = rFast, rList' = rList, pcB' = pcB, seenA' = seenA,
    seenB' = seenB, wakesA' = wakesA, wakesB' = wakesB,
    epochSeq' = epochSeq, shutdown' = shutdown, spawned' = spawned,
    completed' = completed, rootDone' = rootDone,
    carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
  }

  action readerAParkUnderStripe = all {
    pcA == 2,
    if (cGen != seenA) all {
      pcA' = 0, rFast' = rFast, rList' = rList,
      hasWaiter' = (rFast != 0 or rList != 0),
    } else all {
      pcA' = 3, hasWaiter' = true,
      rFast' = if (rFast == 0) 1 else rFast,
      rList' = if (rFast == 0) rList else 1,
    },
    readable' = readable, kernelEdge' = kernelEdge, cGen' = cGen,
    pcB' = pcB, seenA' = seenA, seenB' = seenB, wakesA' = wakesA, wakesB' = wakesB,
    epochSeq' = epochSeq, shutdown' = shutdown, spawned' = spawned,
    completed' = completed, rootDone' = rootDone,
    carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
  }

  action readerBSnapshot = all {
    pcB == 0,
    pcB' = 1, seenB' = cGen,
    readable' = readable, kernelEdge' = kernelEdge, cGen' = cGen,
    hasWaiter' = hasWaiter, rFast' = rFast, rList' = rList,
    pcA' = pcA, seenA' = seenA, wakesA' = wakesA, wakesB' = wakesB,
    epochSeq' = epochSeq, shutdown' = shutdown, spawned' = spawned,
    completed' = completed, rootDone' = rootDone,
    carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
  }

  action readerBTryRead = all {
    pcB == 1,
    if (readable) all { readable' = false, pcB' = 4 }
    else all { readable' = readable, pcB' = 2 },
    kernelEdge' = kernelEdge, cGen' = cGen, hasWaiter' = hasWaiter,
    rFast' = rFast, rList' = rList, pcA' = pcA, seenA' = seenA,
    seenB' = seenB, wakesA' = wakesA, wakesB' = wakesB,
    epochSeq' = epochSeq, shutdown' = shutdown, spawned' = spawned,
    completed' = completed, rootDone' = rootDone,
    carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
  }

  action readerBParkUnderStripe = all {
    pcB == 2,
    if (cGen != seenB) all {
      pcB' = 0, rFast' = rFast, rList' = rList,
      hasWaiter' = (rFast != 0 or rList != 0),
    } else all {
      pcB' = 3, hasWaiter' = true,
      rFast' = if (rFast == 0) 2 else rFast,
      rList' = if (rFast == 0) rList else 2,
    },
    readable' = readable, kernelEdge' = kernelEdge, cGen' = cGen,
    pcA' = pcA, seenA' = seenA, seenB' = seenB, wakesA' = wakesA, wakesB' = wakesB,
    epochSeq' = epochSeq, shutdown' = shutdown, spawned' = spawned,
    completed' = completed, rootDone' = rootDone,
    carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
  }

  // ---- Part 2: Persistent Multi-Epoch Runtime (2 Concurrent Carriers + ABA Scenario) ----

  // Caller starts new epoch (even 2k -> odd 2k+1): sets rootDone=false, extSpawned++, epochSeq=2k+1
  action rtStartEpoch = all {
    not(shutdown),
    epochSeq % 2 == 0,
    epochSeq < 8,
    rootDone' = false,
    spawned' = spawned + 1,
    epochSeq' = epochSeq + 1,
    completed' = completed, shutdown' = shutdown,
    carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
    readable' = readable, kernelEdge' = kernelEdge, cGen' = cGen,
    hasWaiter' = hasWaiter, rFast' = rFast, rList' = rList,
    pcA' = pcA, pcB' = pcB, seenA' = seenA, seenB' = seenB,
    wakesA' = wakesA, wakesB' = wakesB,
  }

  action rtSpawnChild = all {
    epochSeq % 2 == 1,
    not(rootDone),
    spawned - completed < 4,
    spawned' = spawned + 1,
    completed' = completed, rootDone' = rootDone, epochSeq' = epochSeq,
    shutdown' = shutdown, carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
    readable' = readable, kernelEdge' = kernelEdge, cGen' = cGen,
    hasWaiter' = hasWaiter, rFast' = rFast, rList' = rList,
    pcA' = pcA, pcB' = pcB, seenA' = seenA, seenB' = seenB,
    wakesA' = wakesA, wakesB' = wakesB,
  }

  action rtCompleteTask = all {
    epochSeq % 2 == 1,
    completed < spawned,
    completed' = completed + 1,
    rootDone' = if (completed + 1 == spawned) true else rootDone,
    spawned' = spawned, epochSeq' = epochSeq, shutdown' = shutdown,
    carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
    readable' = readable, kernelEdge' = kernelEdge, cGen' = cGen,
    hasWaiter' = hasWaiter, rFast' = rFast, rList' = rList,
    pcA' = pcA, pcB' = pcB, seenA' = seenA, seenB' = seenB,
    wakesA' = wakesA, wakesB' = wakesB,
  }

  // Carrier 1 observes odd epochSeq & quiescence, atomically CAS epochSeq -> epochSeq+1 (even=IDLE)
  action rtCarrier1SignalEpochDone = all {
    epochSeq % 2 == 1,
    rootDone,
    completed == spawned,
    epochSeq' = epochSeq + 1,
    spawned' = spawned, completed' = completed, rootDone' = rootDone,
    shutdown' = shutdown, carriersExited' = carriersExited, staleSnapC2' = staleSnapC2,
    readable' = readable, kernelEdge' = kernelEdge, cGen' = cGen,
    hasWaiter' = hasWaiter, rFast' = rFast, rList' = rList,
    pcA' = pcA, pcB' = pcB, seenA' = seenA, seenB' = seenB,
    wakesA' = wakesA, wakesB' = wakesB,
  }

  // Carrier 2 snapshots odd epochSeq and observes quiescence, then gets preempted BEFORE CAS!
  action rtCarrier2SnapshotQuiescent = all {
    staleSnapC2 == -1,
    epochSeq % 2 == 1,
    rootDone,
    completed == spawned,
    staleSnapC2' = epochSeq,
    epochSeq' = epochSeq, spawned' = spawned, completed' = completed,
    rootDone' = rootDone, shutdown' = shutdown, carriersExited' = carriersExited,
    readable' = readable, kernelEdge' = kernelEdge, cGen' = cGen,
    hasWaiter' = hasWaiter, rFast' = rFast, rList' = rList,
    pcA' = pcA, pcB' = pcB, seenA' = seenA, seenB' = seenB,
    wakesA' = wakesA, wakesB' = wakesB,
  }

  // Delayed Carrier 2 wakes up (possibly in a LATER epoch!) and executes CAS(epochSeq, staleSnapC2 -> staleSnapC2+1)
  action rtCarrier2AttemptCas = all {
    staleSnapC2 != -1,
    epochSeq' = if (epochSeq == staleSnapC2) staleSnapC2 + 1 else epochSeq,
    staleSnapC2' = -1,
    spawned' = spawned, completed' = completed, rootDone' = rootDone,
    shutdown' = shutdown, carriersExited' = carriersExited,
    readable' = readable, kernelEdge' = kernelEdge, cGen' = cGen,
    hasWaiter' = hasWaiter, rFast' = rFast, rList' = rList,
    pcA' = pcA, pcB' = pcB, seenA' = seenA, seenB' = seenB,
    wakesA' = wakesA, wakesB' = wakesB,
  }

  action rtShutdown = all {
    not(shutdown),
    epochSeq % 2 == 0,
    shutdown' = true,
    carriersExited' = 2,
    epochSeq' = epochSeq, spawned' = spawned, completed' = completed,
    rootDone' = rootDone, staleSnapC2' = staleSnapC2,
    readable' = readable, kernelEdge' = kernelEdge, cGen' = cGen,
    hasWaiter' = hasWaiter, rFast' = rFast, rList' = rList,
    pcA' = pcA, pcB' = pcB, seenA' = seenA, seenB' = seenB,
    wakesA' = wakesA, wakesB' = wakesB,
  }

  action step = any {
    peerWrite,
    cPollerHarvest,
    readerASnapshot,
    readerATryRead,
    readerAParkUnderStripe,
    readerBSnapshot,
    readerBTryRead,
    readerBParkUnderStripe,
    rtStartEpoch,
    rtSpawnChild,
    rtCompleteTask,
    rtCarrier1SignalEpochDone,
    rtCarrier2SnapshotQuiescent,
    rtCarrier2AttemptCas,
    rtShutdown,
  }

  // ---- Safety Invariants ----

  val hasWaiterSoundInv =
    ((rFast != 0 or rList != 0) implies hasWaiter) and
    ((pcA == 3) implies (rFast == 1 or rList == 1)) and
    ((pcB == 3) implies (rFast == 2 or rList == 2))

  val zeroLostWakeupInv =
    ((pcA == 3 and readable) implies kernelEdge) and
    ((pcB == 3 and readable) implies kernelEdge)

  // Persistent multi-epoch ABA immunity invariant:
  // Whenever epochSeq is EVEN (IDLE / epoch signaled done), completed MUST equal spawned and rootDone MUST be true!
  // A stale Carrier 2 from Epoch 1 can NEVER prematurely flip Epoch 2 (odd 3) to even (4) while completed < spawned!
  val persistentRtAbaSafeInv =
    (not(shutdown) implies carriersExited == 0) and
    ((epochSeq % 2 == 0) implies (rootDone and completed == spawned)) and
    (completed <= spawned)

  val allInv = hasWaiterSoundInv and zeroLostWakeupInv and persistentRtAbaSafeInv

  // ---- Deterministic Verification Tests ----

  run zeroWaiterSpuriousEdgeAbsorbedInCTest =
    init
      .then(peerWrite)
      .then(cPollerHarvest)
      .then(all { assert(cGen == 1 and not(hasWaiter) and allInv), step })

  run concurrentReaderBAbortPreservesReaderAWaiterTest =
    init
      .then(readerASnapshot)
      .then(readerATryRead)
      .then(readerAParkUnderStripe)
      .then(readerBSnapshot)
      .then(readerBTryRead)
      .then(peerWrite)
      .then(cPollerHarvest)
      .then(readerBParkUnderStripe)
      .then(all { assert(pcA == 0 and wakesA == 1 and pcB == 0 and not(hasWaiter) and allInv), step })

  run dualWaiterBothWokenByCPollerTest =
    init
      .then(readerASnapshot)
      .then(readerATryRead)
      .then(readerAParkUnderStripe)
      .then(readerBSnapshot)
      .then(readerBTryRead)
      .then(readerBParkUnderStripe)
      .then(peerWrite)
      .then(cPollerHarvest)
      .then(all { assert(wakesA == 1 and wakesB == 1 and not(hasWaiter) and allInv), step })

  // Adversarial ABA test: Carrier 2 snapshots quiescence at Epoch 1 (seq=1), gets preempted;
  // Carrier 1 completes Epoch 1 (seq -> 2); Caller launches Epoch 2 (seq -> 3, completed < spawned);
  // Stale Carrier 2 resumes and attempts CAS(1 -> 2): MUST FAIL and leave Epoch 2 running (seq == 3)!
  run staleCarrierAbaRejectedAcrossEpochsTest =
    init
      .then(rtStartEpoch)                  // seq=1, spawned=1, completed=0
      .then(rtCompleteTask)                // seq=1, spawned=1, completed=1, rootDone=true
      .then(rtCarrier2SnapshotQuiescent)   // C2 snapshots seq=1, then preempted!
      .then(rtCarrier1SignalEpochDone)     // C1 CAS 1->2 (Epoch 1 done)
      .then(rtStartEpoch)                  // Caller starts Epoch 2: seq=3, spawned=2, completed=1, rootDone=false
      .then(rtCarrier2AttemptCas)          // Stale C2 tries CAS(1->2): REJECTED! seq stays 3!
      .then(all {
        assert(epochSeq == 3 and not(rootDone) and completed == 1 and spawned == 2 and allInv),
        rtCompleteTask,
      })
      .then(rtCarrier1SignalEpochDone)     // Epoch 2 legitimately completes: seq=4
      .then(rtShutdown)
      .then(all { assert(shutdown and carriersExited == 2 and allInv), init })
}
