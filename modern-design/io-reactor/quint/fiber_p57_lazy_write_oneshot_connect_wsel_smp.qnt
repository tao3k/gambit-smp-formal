// Quint SMP model for Program P57 (Stage M105 / Phase C158):
//   1. Single-syscall EINPROGRESS connect arming (EVFILT_READ|EV_CLEAR +
//      EVFILT_WRITE|EV_ONESHOT) with armed=1 (read-only persistent), Dekker
//      w_gen non-stranding, zero spurious EVFILT_WRITE after connect, and lazy
//      EVFILT_WRITE|EV_CLEAR promotion (armed=3) on first bulk write EAGAIN.
//   2. Lock-free slot[9] (w-sel-fast) CAS register/unregister vs dispatch CAS
//      vs close/shutdown XCHG drain (4-state select claim: 0=REG, 1=PARKED,
//      2=CLAIMED, 3=EARLY).
//   3. Single-kqueue (ns=1) full parallel batch wakeup:
//      need = (woken > 1 ? woken - 1 : 0) + uncovered, bounded by parkedWaiters.

module fiber_p57_lazy_write_oneshot_connect_wsel_smp {
  // FD kernel & slab state
  var kqReadPersistent: bool   // EVFILT_READ | EV_CLEAR in kqueue
  var kqWriteOneshot: bool     // EVFILT_WRITE | EV_ONESHOT in kqueue (auto-clears on fire)
  var kqWritePersistent: bool  // EVFILT_WRITE | EV_CLEAR in kqueue (lazy-promoted on EAGAIN)
  var armedMask: int           // 0, 1 (read only), or 3 (read + lazy write)
  var wGen: int                // monotonic write epoch
  var wHasWaiter: bool         // bit 0 of w_state
  var fdClosed: bool

  // Connect waiter state (uses slot[7] = w-fast)
  // "INIT" -> "ARMED" -> "PARKED" -> "DONE"
  var connPhase: str
  var connSeenGen: int
  var slotWFast: int           // 0=empty, 1=connWaiter
  var connWakes: int

  // Subsequent bulk write / bidir select waiter on slot[9] (w-sel-fast)
  // "IDLE" -> "NEED_PROMOTE" -> "REG" -> "PARKED" -> "DONE"
  var wselPhase: str
  var wselSeenGen: int
  var wselEst: int             // 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY
  var slotWSelFast: int        // 0=empty, 2=wselEntry
  var wselWakes: int

  // Single-shard reactor & parker state
  var driverLocked: bool
  var parkedWaiters: int
  var wakingCount: int
  var spuriousWriteEvents: int
  var badConnectStrand: int
  var badDoubleWake: int
  var badReadLost: int

  action init = all {
    kqReadPersistent' = false,
    kqWriteOneshot' = false,
    kqWritePersistent' = false,
    armedMask' = 0,
    wGen' = 1,
    wHasWaiter' = false,
    fdClosed' = false,
    connPhase' = "INIT",
    connSeenGen' = 0,
    slotWFast' = 0,
    connWakes' = 0,
    wselPhase' = "IDLE",
    wselSeenGen' = 0,
    wselEst' = 0,
    slotWSelFast' = 0,
    wselWakes' = 0,
    driverLocked' = false,
    parkedWaiters' = 4,
    wakingCount' = 0,
    spuriousWriteEvents' = 0,
    badConnectStrand' = 0,
    badDoubleWake' = 0,
    badReadLost' = 0,
  }

  // Step 1: EINPROGRESS connect snapshots wGen BEFORE single kevent(READ|CLEAR, WRITE|ONESHOT),
  // leaving armedMask = 1 (read-only persistent!).
  action connectPrearmEinprogress = all {
    connPhase == "INIT",
    not(fdClosed),
    kqReadPersistent' = true,
    kqWriteOneshot' = true,
    kqWritePersistent' = false,
    armedMask' = 1,
    connSeenGen' = wGen,
    connPhase' = "ARMED",
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    fdClosed' = fdClosed,
    slotWFast' = slotWFast,
    connWakes' = connWakes,
    wselPhase' = wselPhase,
    wselSeenGen' = wselSeenGen,
    wselEst' = wselEst,
    slotWSelFast' = slotWSelFast,
    wselWakes' = wselWakes,
    driverLocked' = driverLocked,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    spuriousWriteEvents' = spuriousWriteEvents,
    badConnectStrand' = badConnectStrand,
    badDoubleWake' = badDoubleWake,
    badReadLost' = badReadLost,
  }

  // Kernel fires the one-shot EVFILT_WRITE for connect completion (auto-removes from kqueue!).
  // Never disturbs kqReadPersistent!
  action kernelFireOneshotWrite = all {
    kqWriteOneshot,
    not(fdClosed),
    kqWriteOneshot' = false,
    wGen' = wGen + 1,
    wHasWaiter' = false,
    // If waiter bit was set and slot[7] holds connWaiter, CAS-claim and wake once
    slotWFast' = if (wHasWaiter and slotWFast == 1) 0 else slotWFast,
    connPhase' = if (wHasWaiter and slotWFast == 1) "DONE" else connPhase,
    connWakes' = if (wHasWaiter and slotWFast == 1) connWakes + 1 else connWakes,
    badReadLost' = if (not(kqReadPersistent)) badReadLost + 1 else badReadLost,
    kqReadPersistent' = kqReadPersistent,
    kqWritePersistent' = kqWritePersistent,
    armedMask' = armedMask,
    fdClosed' = fdClosed,
    connSeenGen' = connSeenGen,
    wselPhase' = wselPhase,
    wselSeenGen' = wselSeenGen,
    wselEst' = wselEst,
    slotWSelFast' = slotWSelFast,
    wselWakes' = wselWakes,
    driverLocked' = driverLocked,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    spuriousWriteEvents' = spuriousWriteEvents,
    badConnectStrand' = badConnectStrand,
    badDoubleWake' = badDoubleWake,
  }

  // Connect fiber calls %io-wait-connect-write! (lock-free CAS slot[7] + publish_waiter_and_gen)
  action connectTryPark = all {
    connPhase == "ARMED",
    slotWFast == 0,
    not(fdClosed),
    if (wGen == connSeenGen) {
      // Dekker confirmed: publish waiter bit and park on slot[7]
      all {
        slotWFast' = 1,
        wHasWaiter' = true,
        connPhase' = "PARKED",
        connWakes' = connWakes,
      }
    } else {
      // Epoch already bumped by concurrent kernelFireOneshotWrite -> immediate return!
      all {
        slotWFast' = 0,
        wHasWaiter' = wHasWaiter,
        connPhase' = "DONE",
        connWakes' = connWakes + 1,
      }
    },
    kqReadPersistent' = kqReadPersistent,
    kqWriteOneshot' = kqWriteOneshot,
    kqWritePersistent' = kqWritePersistent,
    armedMask' = armedMask,
    wGen' = wGen,
    fdClosed' = fdClosed,
    connSeenGen' = connSeenGen,
    wselPhase' = wselPhase,
    wselSeenGen' = wselSeenGen,
    wselEst' = wselEst,
    slotWSelFast' = slotWSelFast,
    wselWakes' = wselWakes,
    driverLocked' = driverLocked,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    spuriousWriteEvents' = spuriousWriteEvents,
    badConnectStrand' = badConnectStrand,
    badDoubleWake' = badDoubleWake,
    badReadLost' = badReadLost,
  }

  // After connect is DONE, normal RPC writes NEVER arm EVFILT_WRITE -> 0 spurious write events!
  action rpcAckCheckNoSpuriousWrite = all {
    connPhase == "DONE",
    wselPhase == "IDLE",
    not(fdClosed),
    spuriousWriteEvents' = if (kqWriteOneshot or kqWritePersistent) spuriousWriteEvents + 1 else spuriousWriteEvents,
    kqReadPersistent' = kqReadPersistent,
    kqWriteOneshot' = kqWriteOneshot,
    kqWritePersistent' = kqWritePersistent,
    armedMask' = armedMask,
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    fdClosed' = fdClosed,
    connPhase' = connPhase,
    connSeenGen' = connSeenGen,
    slotWFast' = slotWFast,
    connWakes' = connWakes,
    wselPhase' = wselPhase,
    wselSeenGen' = wselSeenGen,
    wselEst' = wselEst,
    slotWSelFast' = slotWSelFast,
    wselWakes' = wselWakes,
    driverLocked' = driverLocked,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    badConnectStrand' = badConnectStrand,
    badDoubleWake' = badDoubleWake,
    badReadLost' = badReadLost,
  }

  // Step 2: Bulk writer or bidir_copy hits write EAGAIN -> sees armedMask == 1 -> lazy promotion to armedMask = 3
  action lazyPromoteWriteEdge = all {
    connPhase == "DONE",
    wselPhase == "IDLE",
    armedMask == 1,
    not(fdClosed),
    kqWritePersistent' = true,
    armedMask' = 3,
    wselPhase' = "PROMOTED",
    kqReadPersistent' = kqReadPersistent,
    kqWriteOneshot' = kqWriteOneshot,
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    fdClosed' = fdClosed,
    connPhase' = connPhase,
    connSeenGen' = connSeenGen,
    slotWFast' = slotWFast,
    connWakes' = connWakes,
    wselSeenGen' = wselSeenGen,
    wselEst' = wselEst,
    slotWSelFast' = slotWSelFast,
    wselWakes' = wselWakes,
    driverLocked' = driverLocked,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    spuriousWriteEvents' = spuriousWriteEvents,
    badConnectStrand' = badConnectStrand,
    badDoubleWake' = badDoubleWake,
    badReadLost' = badReadLost,
  }

  // Step 3: Lock-free slot[9] (w-sel-fast) registration with Dekker wGen check
  action wselRegisterFast = all {
    wselPhase == "PROMOTED",
    armedMask == 3,
    slotWSelFast == 0,
    not(fdClosed),
    wselSeenGen' = wGen,
    slotWSelFast' = 2,
    wHasWaiter' = true,
    wselEst' = 0, // REG
    wselPhase' = "REG",
    kqReadPersistent' = kqReadPersistent,
    kqWriteOneshot' = kqWriteOneshot,
    kqWritePersistent' = kqWritePersistent,
    armedMask' = armedMask,
    wGen' = wGen,
    fdClosed' = fdClosed,
    connPhase' = connPhase,
    connSeenGen' = connSeenGen,
    slotWFast' = slotWFast,
    connWakes' = connWakes,
    wselWakes' = wselWakes,
    driverLocked' = driverLocked,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    spuriousWriteEvents' = spuriousWriteEvents,
    badConnectStrand' = badConnectStrand,
    badDoubleWake' = badDoubleWake,
    badReadLost' = badReadLost,
  }

  // wsel transitions est: 0(REG) -> 1(PARKED), or observes 3(EARLY) and wakes itself once
  action wselCommitPark = all {
    wselPhase == "REG",
    if (wselEst == 0) {
      all {
        wselEst' = 1,
        wselPhase' = "PARKED",
        slotWSelFast' = slotWSelFast,
        wselWakes' = wselWakes,
      }
    } else {
      // est == 3 (EARLY): dispatch/close arrived before commit -> unregister slot[9] & self-wake once!
      all {
        wselEst' = wselEst,
        wselPhase' = "DONE",
        slotWSelFast' = if (slotWSelFast == 2) 0 else slotWSelFast,
        wselWakes' = wselWakes + 1,
      }
    },
    kqReadPersistent' = kqReadPersistent,
    kqWriteOneshot' = kqWriteOneshot,
    kqWritePersistent' = kqWritePersistent,
    armedMask' = armedMask,
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    fdClosed' = fdClosed,
    connPhase' = connPhase,
    connSeenGen' = connSeenGen,
    slotWFast' = slotWFast,
    connWakes' = connWakes,
    wselSeenGen' = wselSeenGen,
    driverLocked' = driverLocked,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    spuriousWriteEvents' = spuriousWriteEvents,
    badConnectStrand' = badConnectStrand,
    badDoubleWake' = badDoubleWake,
    badReadLost' = badReadLost,
  }

  // Kernel persistent EVFILT_WRITE event arrives and lock-free batch dispatch claims slot[9]
  action kernelDispatchPersistentWrite = all {
    kqWritePersistent,
    not(fdClosed),
    wGen' = wGen + 1,
    wHasWaiter' = false,
    if (wHasWaiter and slotWSelFast == 2) {
      if (wselEst == 1) {
        // PARKED -> CLAIMED (2): dispatch wakes wsel once
        all {
          slotWSelFast' = 0,
          wselEst' = 2,
          wselPhase' = "DONE",
          wselWakes' = wselWakes + 1,
        }
      } else if (wselEst == 0) {
        // REG -> EARLY (3): wselCommitPark will wake itself once
        all {
          slotWSelFast' = 0,
          wselEst' = 3,
          wselPhase' = wselPhase,
          wselWakes' = wselWakes,
        }
      } else {
        all {
          slotWSelFast' = 0,
          wselEst' = wselEst,
          wselPhase' = wselPhase,
          wselWakes' = wselWakes,
        }
      }
    } else {
      all {
        slotWSelFast' = slotWSelFast,
        wselEst' = wselEst,
        wselPhase' = wselPhase,
        wselWakes' = wselWakes,
      }
    },
    kqReadPersistent' = kqReadPersistent,
    kqWriteOneshot' = kqWriteOneshot,
    kqWritePersistent' = kqWritePersistent,
    armedMask' = armedMask,
    fdClosed' = fdClosed,
    connPhase' = connPhase,
    connSeenGen' = connSeenGen,
    slotWFast' = slotWFast,
    connWakes' = connWakes,
    wselSeenGen' = wselSeenGen,
    driverLocked' = driverLocked,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    spuriousWriteEvents' = spuriousWriteEvents,
    badConnectStrand' = badConnectStrand,
    badDoubleWake' = badDoubleWake,
    badReadLost' = badReadLost,
  }

  // Sibling arm of 2-FD bidir wait wins -> wsel unregisters slot[9] lock-free via CAS
  action wselUnregisterBySiblingArm = all {
    wselPhase == "PARKED",
    wselEst == 1,
    wselEst' = 2, // claimed by sibling arm
    slotWSelFast' = if (slotWSelFast == 2) 0 else slotWSelFast,
    wselPhase' = "DONE",
    wselWakes' = wselWakes + 1,
    kqReadPersistent' = kqReadPersistent,
    kqWriteOneshot' = kqWriteOneshot,
    kqWritePersistent' = kqWritePersistent,
    armedMask' = armedMask,
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    fdClosed' = fdClosed,
    connPhase' = connPhase,
    connSeenGen' = connSeenGen,
    slotWFast' = slotWFast,
    connWakes' = connWakes,
    wselSeenGen' = wselSeenGen,
    driverLocked' = driverLocked,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    spuriousWriteEvents' = spuriousWriteEvents,
    badConnectStrand' = badConnectStrand,
    badDoubleWake' = badDoubleWake,
    badReadLost' = badReadLost,
  }

  // Concurrent close: armed=0 BEFORE XCHG draining slot[7] and slot[9]
  action closeFdDrainAll = all {
    not(fdClosed),
    fdClosed' = true,
    armedMask' = 0,
    kqReadPersistent' = false,
    kqWriteOneshot' = false,
    kqWritePersistent' = false,
    wHasWaiter' = false,
    slotWFast' = 0,
    connPhase' = if (slotWFast == 1) "DONE" else connPhase,
    connWakes' = if (slotWFast == 1) connWakes + 1 else connWakes,
    slotWSelFast' = 0,
    wselEst' = if (slotWSelFast == 2 and wselEst == 1) 2
               else if (slotWSelFast == 2 and wselEst == 0) 3
               else wselEst,
    wselPhase' = if (slotWSelFast == 2 and wselEst == 1) "DONE" else wselPhase,
    wselWakes' = if (slotWSelFast == 2 and wselEst == 1) wselWakes + 1 else wselWakes,
    wGen' = wGen,
    connSeenGen' = connSeenGen,
    wselSeenGen' = wselSeenGen,
    driverLocked' = driverLocked,
    parkedWaiters' = parkedWaiters,
    wakingCount' = wakingCount,
    spuriousWriteEvents' = spuriousWriteEvents,
    badConnectStrand' = badConnectStrand,
    badDoubleWake' = badDoubleWake,
    badReadLost' = badReadLost,
  }

  // Amortized batch wakeup: need = (woken > 1 ? woken / 2 : 0) + uncovered
  action singleShardBatchWake = {
    nondet woken = oneOf(Set(1, 2, 4, 8))
    val uncovered = if (not(driverLocked)) 1 else 0
    val need = (if (woken > 1) woken / 2 else 0) + uncovered
    val target = if (need < parkedWaiters) need else parkedWaiters
    all {
      parkedWaiters > 0,
      wakingCount' = if (target > wakingCount) target else wakingCount,
      kqReadPersistent' = kqReadPersistent,
      kqWriteOneshot' = kqWriteOneshot,
      kqWritePersistent' = kqWritePersistent,
      armedMask' = armedMask,
      wGen' = wGen,
      wHasWaiter' = wHasWaiter,
      fdClosed' = fdClosed,
      connPhase' = connPhase,
      connSeenGen' = connSeenGen,
      slotWFast' = slotWFast,
      connWakes' = connWakes,
      wselPhase' = wselPhase,
      wselSeenGen' = wselSeenGen,
      wselEst' = wselEst,
      slotWSelFast' = slotWSelFast,
      wselWakes' = wselWakes,
      driverLocked' = driverLocked,
      parkedWaiters' = parkedWaiters,
      spuriousWriteEvents' = spuriousWriteEvents,
      badConnectStrand' = badConnectStrand,
      badDoubleWake' = badDoubleWake,
      badReadLost' = badReadLost,
    }
  }

  action sleeperWakes = all {
    parkedWaiters > 0,
    wakingCount > 0,
    parkedWaiters' = parkedWaiters - 1,
    wakingCount' = wakingCount - 1,
    kqReadPersistent' = kqReadPersistent,
    kqWriteOneshot' = kqWriteOneshot,
    kqWritePersistent' = kqWritePersistent,
    armedMask' = armedMask,
    wGen' = wGen,
    wHasWaiter' = wHasWaiter,
    fdClosed' = fdClosed,
    connPhase' = connPhase,
    connSeenGen' = connSeenGen,
    slotWFast' = slotWFast,
    connWakes' = connWakes,
    wselPhase' = wselPhase,
    wselSeenGen' = wselSeenGen,
    wselEst' = wselEst,
    slotWSelFast' = slotWSelFast,
    wselWakes' = wselWakes,
    driverLocked' = driverLocked,
    spuriousWriteEvents' = spuriousWriteEvents,
    badConnectStrand' = badConnectStrand,
    badDoubleWake' = badDoubleWake,
    badReadLost' = badReadLost,
  }

  action step = any {
    connectPrearmEinprogress,
    kernelFireOneshotWrite,
    connectTryPark,
    rpcAckCheckNoSpuriousWrite,
    lazyPromoteWriteEdge,
    wselRegisterFast,
    wselCommitPark,
    kernelDispatchPersistentWrite,
    wselUnregisterBySiblingArm,
    closeFdDrainAll,
    singleShardBatchWake,
    sleeperWakes,
  }

  // Safety & liveness invariants
  val inv_no_double_wake = connWakes <= 1 and wselWakes <= 1 and badDoubleWake == 0
  val inv_no_spurious_rpc_write = spuriousWriteEvents == 0
  val inv_no_read_lost = badReadLost == 0
  val inv_no_connect_strand = not(connPhase == "PARKED" and not(kqWriteOneshot) and not(fdClosed))
  val inv_no_wsel_strand = not(wselPhase == "PARKED" and not(kqWritePersistent) and not(fdClosed))
  val inv_close_clean = fdClosed implies (armedMask == 0 and slotWFast == 0 and slotWSelFast == 0)
  val inv_parker_bounds = wakingCount <= parkedWaiters and parkedWaiters >= 0

  val inv_all = and {
    inv_no_double_wake,
    inv_no_spurious_rpc_write,
    inv_no_read_lost,
    inv_no_connect_strand,
    inv_no_wsel_strand,
    inv_close_clean,
    inv_parker_bounds,
  }
}
