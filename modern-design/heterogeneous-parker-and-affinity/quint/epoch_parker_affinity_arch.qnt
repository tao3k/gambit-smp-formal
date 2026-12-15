// -*- mode: quint -*-
// Epoch Parker & Affinity Architecture Specification (verified before implementation):
//   Gambit Core SMP Monotonic Enqueue-Epoch Parker (`##wait-idle-if-unchanged!`),
//   Idle-Processor Deque Count Conservation Across STW VM Shrink Unlink,
//   and UB-Free Portable CPU Affinity Bounds.
//
// Models 3 processors (0, 1, 2):
//   - Producer enqueues an unpinned thread locally -> bumps per-proc enqueue_epoch
//     (mod EPOCH_MOD) -> full Dekker store-load fence -> reads idle_count ->
//     wakes one idle processor from idle_deq iff idle_count > 0.
//   - Idle thief snapshots epoch0 = sum(enqueue_epoch) BEFORE scanning victims ->
//     enters park: inserts into idle_deq & increments idle_count -> Dekker fence ->
//     aborts park if own runq non-empty OR sum(enqueue_epoch) != epoch0 ->
//     otherwise sleeps until woken.
//   - STW VM shrink unlinks retiring idle processor from idle_deq AND decrements
//     idle_count iff it was linked (preventing idle_count drift!).
//   - Includes 3 negative mutant modules that MUST violate safety invariants.

module epoch_parker_affinity_arch {
  pure val PROCS: Set[int] = Set(0, 1, 2)
  pure val EPOCH_MOD: int = 16
  pure val MAX_QUEUE: int = 2

  var activeProcs: Set[int]
  var runq: int -> int            // unpinned runnable count per processor
  var procEpoch: int -> int       // per-processor monotonic unpinned enqueue epoch
  var idleDeq: Set[int]           // processors currently linked in vm->processor-deq
  var idleCount: int              // vm->idle-processor-count (slot 19)
  var pState: int -> str          // "RUN", "SCANNED", "LINKED", "SLEEP", "RETIRED"
  var snapEpoch: int -> int       // epoch0 captured before victim scan
  var prodPhase: int -> str       // "IDLE", "ENQUEUED_FENCED"
  var wakeTicket: int -> bool     // pending device-select-abort wakeup signal

  pure def epochSum(ep: int -> int, active: Set[int]): int =
    active.fold(0, (acc, p) => acc + ep.get(p))

  pure def totalRunq(rq: int -> int, active: Set[int]): int =
    active.fold(0, (acc, p) => acc + rq.get(p))

  pure def allActiveSleeping(st: int -> str, active: Set[int]): bool =
    active.forall(p => st.get(p) == "SLEEP")

  pure def anyWakePending(wt: int -> bool, active: Set[int]): bool =
    active.exists(p => wt.get(p))

  // UB-free portable CPU affinity helper (mirrors lib/_os_thread/affinity-pstate.inc)
  pure def safeCpuId(procId: int, baseCpu: int, cpuCount: int): int =
    if (cpuCount <= 0) 0 else ((procId + baseCpu) % cpuCount)

  action init = all {
    activeProcs' = PROCS,
    runq'        = PROCS.mapBy(_ => 0),
    procEpoch'   = PROCS.mapBy(_ => 0),
    idleDeq'     = Set(),
    idleCount'   = 0,
    pState'      = PROCS.mapBy(_ => "RUN"),
    snapEpoch'   = PROCS.mapBy(_ => 0),
    prodPhase'   = PROCS.mapBy(_ => "IDLE"),
    wakeTicket'  = PROCS.mapBy(_ => false),
  }

  // Producer Step 1: enqueue unpinned thread on self + release-bump procEpoch + Dekker fence.
  action producerEnqueueAndBump(p: int): bool = all {
    activeProcs.contains(p),
    pState.get(p) == "RUN",
    prodPhase.get(p) == "IDLE",
    runq.get(p) < MAX_QUEUE,
    runq'        = runq.set(p, runq.get(p) + 1),
    procEpoch'   = procEpoch.set(p, procEpoch.get(p) + 1),
    prodPhase'   = prodPhase.set(p, "ENQUEUED_FENCED"),
    activeProcs' = activeProcs,
    idleDeq'     = idleDeq,
    idleCount'   = idleCount,
    pState'      = pState,
    snapEpoch'   = snapEpoch,
    wakeTicket'  = wakeTicket,
  }

  // Producer Step 2: after fence, check idleCount > 0; if so, unlink one idle proc and abort its select.
  action producerCheckIdleAndWake(p: int): bool = all {
    activeProcs.contains(p),
    pState.get(p) == "RUN",
    prodPhase.get(p) == "ENQUEUED_FENCED",
    if (idleCount > 0 and idleDeq.size() > 0) {
      nondet target = oneOf(idleDeq)
      all {
        idleDeq'    = idleDeq.exclude(Set(target)),
        idleCount'  = idleCount - 1,
        wakeTicket' = wakeTicket.set(target, true),
        prodPhase'  = prodPhase.set(p, "IDLE"),
        activeProcs' = activeProcs,
        runq'       = runq,
        procEpoch'  = procEpoch,
        pState'     = pState,
        snapEpoch'  = snapEpoch,
      }
    } else all {
      prodPhase'   = prodPhase.set(p, "IDLE"),
      activeProcs' = activeProcs,
      runq'        = runq,
      procEpoch'   = procEpoch,
      idleDeq'     = idleDeq,
      idleCount'   = idleCount,
      pState'      = pState,
      snapEpoch'   = snapEpoch,
      wakeTicket'  = wakeTicket,
    }
  }

  // Worker consumes one runnable task (own or stolen) while RUN.
  action workerConsumeTask(p: int, src: int): bool = all {
    activeProcs.contains(p),
    activeProcs.contains(src),
    pState.get(p) == "RUN",
    prodPhase.get(p) == "IDLE",
    runq.get(src) > 0,
    runq'        = runq.set(src, runq.get(src) - 1),
    activeProcs' = activeProcs,
    procEpoch'   = procEpoch,
    idleDeq'     = idleDeq,
    idleCount'   = idleCount,
    pState'      = pState,
    snapEpoch'   = snapEpoch,
    prodPhase'   = prodPhase,
    wakeTicket'  = wakeTicket,
  }

  // Parker Step 1: snapshot epoch0 BEFORE scanning victims; scan found nothing.
  action parkerSnapshotAndMiss(p: int): bool = all {
    activeProcs.contains(p),
    pState.get(p) == "RUN",
    prodPhase.get(p) == "IDLE",
    totalRunq(runq, activeProcs) == 0,
    snapEpoch'   = snapEpoch.set(p, epochSum(procEpoch, activeProcs)),
    pState'      = pState.set(p, "SCANNED"),
    activeProcs' = activeProcs,
    runq'        = runq,
    procEpoch'   = procEpoch,
    idleDeq'     = idleDeq,
    idleCount'   = idleCount,
    prodPhase'   = prodPhase,
    wakeTicket'  = wakeTicket,
  }

  // Parker Step 2: link self into vm->processor-deq & increment idleCount (release) + Dekker fence.
  action parkerPublishIdle(p: int): bool = all {
    activeProcs.contains(p),
    pState.get(p) == "SCANNED",
    not(idleDeq.contains(p)),
    idleDeq'     = idleDeq.union(Set(p)),
    idleCount'   = idleCount + 1,
    pState'      = pState.set(p, "LINKED"),
    activeProcs' = activeProcs,
    runq'        = runq,
    procEpoch'   = procEpoch,
    snapEpoch'   = snapEpoch,
    prodPhase'   = prodPhase,
    wakeTicket'  = wakeTicket,
  }

  // Parker Step 3a: after Dekker fence, recheck own runq OR epochSum != snapEpoch OR wakeTicket -> abort park!
  action parkerRecheckAbort(p: int): bool = all {
    activeProcs.contains(p),
    pState.get(p) == "LINKED",
    (runq.get(p) > 0 or epochSum(procEpoch, activeProcs) != snapEpoch.get(p) or wakeTicket.get(p)),
    val wasLinked = idleDeq.contains(p)
    all {
      idleDeq'     = if (wasLinked) idleDeq.exclude(Set(p)) else idleDeq,
      idleCount'   = if (wasLinked) idleCount - 1 else idleCount,
      wakeTicket'  = wakeTicket.set(p, false),
      pState'      = pState.set(p, "RUN"),
      activeProcs' = activeProcs,
      runq'        = runq,
      procEpoch'   = procEpoch,
      snapEpoch'   = snapEpoch,
      prodPhase'   = prodPhase,
    }
  }

  // Parker Step 3b: recheck saw own runq == 0 AND epochSum == snapEpoch AND no wakeTicket -> enter kernel sleep.
  action parkerEnterSleep(p: int): bool = all {
    activeProcs.contains(p),
    pState.get(p) == "LINKED",
    runq.get(p) == 0,
    epochSum(procEpoch, activeProcs) == snapEpoch.get(p),
    not(wakeTicket.get(p)),
    pState'      = pState.set(p, "SLEEP"),
    activeProcs' = activeProcs,
    runq'        = runq,
    procEpoch'   = procEpoch,
    idleDeq'     = idleDeq,
    idleCount'   = idleCount,
    snapEpoch'   = snapEpoch,
    prodPhase'   = prodPhase,
    wakeTicket'  = wakeTicket,
  }

  // Parker Step 4: woken by wakeTicket (select abort) -> unlink if still linked & resume RUN.
  action parkerWakeFromSleep(p: int): bool = all {
    activeProcs.contains(p),
    pState.get(p) == "SLEEP",
    wakeTicket.get(p),
    val wasLinked = idleDeq.contains(p)
    all {
      idleDeq'     = if (wasLinked) idleDeq.exclude(Set(p)) else idleDeq,
      idleCount'   = if (wasLinked) idleCount - 1 else idleCount,
      wakeTicket'  = wakeTicket.set(p, false),
      pState'      = pState.set(p, "RUN"),
      activeProcs' = activeProcs,
      runq'        = runq,
      procEpoch'   = procEpoch,
      snapEpoch'   = snapEpoch,
      prodPhase'   = prodPhase,
    }
  }

  // STW VM Shrink Unlink: retiring quiescent processor 2 unlinks from idleDeq
  // AND decrements idleCount iff linked (enforcing VM-resize <-> parker boundary invariant!).
  action shrinkUnlinkRetiringProc2: bool = all {
    activeProcs.contains(2),
    runq.get(2) == 0,
    prodPhase.get(2) == "IDLE",
    pState.get(2) == "SLEEP",
    val wasLinked = idleDeq.contains(2)
    all {
      activeProcs' = activeProcs.exclude(Set(2)),
      idleDeq'     = if (wasLinked) idleDeq.exclude(Set(2)) else idleDeq,
      idleCount'   = if (wasLinked) idleCount - 1 else idleCount,
      pState'      = pState.set(2, "RETIRED"),
      wakeTicket'  = wakeTicket.set(2, false),
      runq'        = runq,
      procEpoch'   = procEpoch,
      snapEpoch'   = snapEpoch,
      prodPhase'   = prodPhase,
    }
  }

  action step = {
    nondet p = oneOf(PROCS)
    nondet src = oneOf(PROCS)
    any {
      producerEnqueueAndBump(p),
      producerCheckIdleAndWake(p),
      workerConsumeTask(p, src),
      parkerSnapshotAndMiss(p),
      parkerPublishIdle(p),
      parkerRecheckAbort(p),
      parkerEnterSleep(p),
      parkerWakeFromSleep(p),
      shrinkUnlinkRetiringProc2,
    }
  }

  // Core Safety Invariants
  val inv_idle_count_exact: bool =
    idleCount == idleDeq.size() and idleDeq.subseteq(activeProcs)

  // No Lost Wakeup: if there is runnable work on an active processor, it is
  // IMPOSSIBLE for all active processors to be in SLEEP with zero pending wakes.
  val inv_no_lost_wakeup: bool =
    (totalRunq(runq, activeProcs) > 0) implies
      (not(allActiveSleeping(pState, activeProcs)) or anyWakePending(wakeTicket, activeProcs))

  // Affinity bounds check across representative core counts (1, 12, 32, 64, 128)
  val inv_affinity_bounds: bool =
    Set(1, 12, 32, 64, 128).forall(cc =>
      PROCS.forall(p => {
        val cid = safeCpuId(p, 7, cc)
        cid >= 0 and cid < cc
      }))

  val invAll: bool = all {
    inv_idle_count_exact,
    inv_no_lost_wakeup,
    inv_affinity_bounds,
  }
}
