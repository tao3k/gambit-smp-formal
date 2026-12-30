// -*- mode: quint -*-
// Adversarial bounded game for Gerbil v0.19.1 Lock-Free Packed-Waiter `Completion`
// (`src/std/sync/completion.ss`):
//   state = (gen << 4) | (parked << 3) | tag
//   - Direct RPC `completion-try-post-gen!` publishes lock-free (0 mutex, 0 cv)
//     when `parked == 0`, and broadcasts `cv` under `mx` when `parked == 1`.
//   - General `completion-post!` always sets `parked == 1` when entering `PUBLISHING`
//     and commits under `mx` + broadcasts `cv` (preserving `supervisor.ss` raw mx/cv).
//   - Waiter under `mx`: spins briefly on `PUBLISHING && !parked` (non-interruptible
//     3-instruction direct publish never touches `mx`), sleeps on `cv` on
//     `PUBLISHING && parked` (releases `mx` for general publisher), and sets `parked=1`
//     via SeqCst CAS before sleeping on `PENDING`.

module completion_game {
  // Tag constants
  pure val TAG_PENDING    = 0
  pure val TAG_PUBLISHING = 1
  pure val TAG_VALUE      = 2
  pure val TAG_ABANDONED  = 4

  // State variables
  var gen        : int
  var tag        : int
  var parked     : bool
  var valGen     : int
  var mxHeldByW  : bool
  var wState     : str   // "idle", "hold_mx", "parked_cv", "done", "deadlock", "lost_wakeup", "aba"
  var pKind      : str   // "none", "direct_unlocked", "direct_locked", "general_locked"
  var pState     : str   // "idle", "mid_pub", "need_broadcast", "done", "hung_intr"
  var staleGen   : int   // -1 if none, else old gen carried by late DirectReplyPeer
  var droppedRep : bool

  action init = all {
    gen'        = 0,
    tag'        = TAG_PENDING,
    parked'     = false,
    valGen'     = -1,
    mxHeldByW'  = false,
    wState'     = "idle",
    pKind'      = "none",
    pState'     = "idle",
    staleGen'   = -1,
    droppedRep' = false,
  }

  // Waiter fast path observes VALUE without acquiring mx
  action wFastObserve = all {
    wState == "idle",
    tag == TAG_VALUE,
    mxHeldByW' = false,
    wState' = if (valGen == gen) "done" else "aba",
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen,
    pKind' = pKind, pState' = pState, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // Waiter enters slow path under mx
  action wEnterMx = all {
    wState == "idle",
    not(mxHeldByW),
    mxHeldByW' = true,
    wState' = "hold_mx",
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen,
    pKind' = pKind, pState' = pState, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // Waiter under mx sees PENDING -> SeqCst CAS sets parked=true and sleeps on cv (releasing mx)
  action wParkPending = all {
    wState == "hold_mx",
    mxHeldByW,
    tag == TAG_PENDING,
    parked' = true,
    mxHeldByW' = false,
    wState' = "parked_cv",
    gen' = gen, tag' = tag, valGen' = valGen,
    pKind' = pKind, pState' = pState, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // Waiter under mx sees PUBLISHING && !parked -> spins briefly without sleeping on cv
  action wSpinUnlockedPub = all {
    wState == "hold_mx",
    mxHeldByW,
    tag == TAG_PUBLISHING,
    not(parked),
    mxHeldByW' = true,
    wState' = "hold_mx",
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen,
    pKind' = pKind, pState' = pState, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // Waiter under mx sees PUBLISHING && parked -> atomically releases mx into cv-wait
  action wSleepLockedPub = all {
    wState == "hold_mx",
    mxHeldByW,
    tag == TAG_PUBLISHING,
    parked,
    mxHeldByW' = false,
    wState' = "parked_cv",
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen,
    pKind' = pKind, pState' = pState, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // Waiter under mx sees VALUE -> releases mx and delivers
  action wObserveUnderMx = all {
    wState == "hold_mx",
    mxHeldByW,
    tag == TAG_VALUE,
    mxHeldByW' = false,
    wState' = if (valGen == gen) "done" else "aba",
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen,
    pKind' = pKind, pState' = pState, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // Direct publisher wins fast CAS (gen, PENDING, false) -> (gen, PUBLISHING, false)
  action pDirectWinUnlocked = all {
    pState == "idle",
    tag == TAG_PENDING,
    not(parked),
    tag' = TAG_PUBLISHING,
    pKind' = "direct_unlocked",
    pState' = "mid_pub",
    gen' = gen, parked' = parked, valGen' = valGen, mxHeldByW' = mxHeldByW,
    wState' = wState, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // Direct publisher retries CAS (gen, PENDING, true) -> (gen, PUBLISHING, true)
  action pDirectWinParked = all {
    pState == "idle",
    tag == TAG_PENDING,
    parked,
    tag' = TAG_PUBLISHING,
    pKind' = "direct_locked",
    pState' = "mid_pub",
    gen' = gen, parked' = parked, valGen' = valGen, mxHeldByW' = mxHeldByW,
    wState' = wState, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // General completion-post! always sets parked=true on PENDING -> PUBLISHING
  action pGeneralWinLocked = all {
    pState == "idle",
    tag == TAG_PENDING,
    tag' = TAG_PUBLISHING,
    parked' = true,
    pKind' = "general_locked",
    pState' = "mid_pub",
    gen' = gen, valGen' = valGen, mxHeldByW' = mxHeldByW,
    wState' = wState, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // Direct publisher completes non-interruptible write of val + VALUE release store
  action pDirectFinish = all {
    pState == "mid_pub",
    pKind == "direct_unlocked" or pKind == "direct_locked",
    tag' = TAG_VALUE,
    valGen' = gen,
    pState' = if (pKind == "direct_locked") "need_broadcast" else "done",
    gen' = gen, parked' = parked, mxHeldByW' = mxHeldByW,
    wState' = wState, pKind' = pKind, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // Direct locked publisher acquires mx (requires !mxHeldByW) and broadcasts cv
  action pDirectBroadcast = all {
    pState == "need_broadcast",
    not(mxHeldByW),
    wState' = if (wState == "parked_cv") "idle" else wState,
    pState' = "done",
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen,
    mxHeldByW' = mxHeldByW, pKind' = pKind, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // General locked publisher acquires mx, writes val + VALUE, broadcasts cv
  action pGeneralCommit = all {
    pState == "mid_pub",
    pKind == "general_locked",
    not(mxHeldByW),
    tag' = TAG_VALUE,
    valGen' = gen,
    wState' = if (wState == "parked_cv") "idle" else wState,
    pState' = "done",
    gen' = gen, parked' = parked, mxHeldByW' = mxHeldByW,
    pKind' = pKind, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // Waiter times out (handles both parked=false and parked=true) and abandons
  action wTimeoutAbandon = all {
    wState == "idle" or wState == "parked_cv",
    tag == TAG_PENDING,
    tag' = TAG_ABANDONED,
    wState' = "done",
    mxHeldByW' = false,
    gen' = gen, parked' = parked, valGen' = valGen,
    pKind' = pKind, pState' = pState, staleGen' = staleGen, droppedRep' = droppedRep,
  }

  // Single-owner fast-reset after observing VALUE (advances gen, arms stale DirectReplyPeer)
  action wFastReset = all {
    wState == "done",
    tag == TAG_VALUE,
    pState == "done",
    not(mxHeldByW),
    gen < 4,
    gen' = gen + 1,
    tag' = TAG_PENDING,
    parked' = false,
    valGen' = -1,
    mxHeldByW' = false,
    wState' = "idle",
    pKind' = "none",
    pState' = "idle",
    staleGen' = gen,
    droppedRep' = false,
  }

  // Stale DirectReplyPeer attempts CAS with old gen -> fails because staleGen != gen
  action pStaleAttempt = all {
    staleGen >= 0,
    staleGen != gen,
    staleGen' = -1,
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen,
    mxHeldByW' = mxHeldByW, wState' = wState, pKind' = pKind,
    pState' = pState, droppedRep' = droppedRep,
  }

  action step = any {
    wFastObserve,
    wEnterMx,
    wParkPending,
    wSpinUnlockedPub,
    wSleepLockedPub,
    wObserveUnderMx,
    pDirectWinUnlocked,
    pDirectWinParked,
    pGeneralWinLocked,
    pDirectFinish,
    pDirectBroadcast,
    pGeneralCommit,
    wTimeoutAbandon,
    wFastReset,
    pStaleAttempt,
  }

  // Safety & liveness invariants
  val inv_no_deadlock    = wState != "deadlock"
  val inv_no_lost_wakeup = wState != "lost_wakeup" and not(wState == "parked_cv" and tag == TAG_VALUE and pState == "done")
  val inv_no_aba         = wState != "aba"
  val inv_no_intr_hang   = pState != "hung_intr"
  val inv_no_dropped_rep = not(droppedRep)

  val inv_all_safe = all {
    inv_no_deadlock,
    inv_no_lost_wakeup,
    inv_no_aba,
    inv_no_intr_hang,
    inv_no_dropped_rep,
  }

  // 5 Negative Mutants (MUST be caught as [violation])
  action mutSpinLockedDeadlock = all {
    wState == "hold_mx", mxHeldByW, tag == TAG_PUBLISHING, parked,
    wState' = "deadlock",
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen, mxHeldByW' = mxHeldByW,
    pKind' = pKind, pState' = pState, staleGen' = staleGen, droppedRep' = droppedRep,
  }
  action stepNegSpinLockedDeadlock = any { step, mutSpinLockedDeadlock }

  action mutWaitUnlockedLostWakeup = all {
    wState == "hold_mx", mxHeldByW, tag == TAG_PUBLISHING, not(parked),
    mxHeldByW' = false, wState' = "lost_wakeup",
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen,
    pKind' = pKind, pState' = pState, staleGen' = staleGen, droppedRep' = droppedRep,
  }
  action stepNegWaitUnlockedLostWakeup = any { step, mutWaitUnlockedLostWakeup }

  action mutIntrPubHang = all {
    pState == "mid_pub", pKind == "direct_unlocked",
    pState' = "hung_intr",
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen, mxHeldByW' = mxHeldByW,
    wState' = wState, pKind' = pKind, staleGen' = staleGen, droppedRep' = droppedRep,
  }
  action stepNegIntrPubHang = any { step, mutIntrPubHang }

  action mutDropParkedRetry = all {
    pState == "idle", tag == TAG_PENDING, parked,
    droppedRep' = true,
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen, mxHeldByW' = mxHeldByW,
    wState' = wState, pKind' = pKind, pState' = pState, staleGen' = staleGen,
  }
  action stepNegDropParkedRetry = any { step, mutDropParkedRetry }

  action mutSkipGenAba = all {
    wState == "done", tag == TAG_VALUE, pState == "done", not(mxHeldByW),
    wState' = "aba",
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen, mxHeldByW' = mxHeldByW,
    pKind' = pKind, pState' = pState, staleGen' = staleGen, droppedRep' = droppedRep,
  }
  action stepNegSkipGenAba = any { step, mutSkipGenAba }

  // Mutant 6: external mx/cv waiter sleeps on cv without calling completion-prepare-wait!
  // (leaves parked=false, so unlocked completion-post! skips cv broadcast -> lost wakeup)
  action mutSupervisorSkipPrepare = all {
    wState == "hold_mx", mxHeldByW, tag == TAG_PENDING, not(parked),
    mxHeldByW' = false, wState' = "parked_cv",
    gen' = gen, tag' = tag, parked' = parked, valGen' = valGen,
    pKind' = pKind, pState' = pState, staleGen' = staleGen, droppedRep' = droppedRep,
  }
  action stepNegSupervisorSkipPrepare = any { step, mutSupervisorSkipPrepare }

  // Unit tests
  run directZeroMutexFastPathTest = {
    init
      .then(pDirectWinUnlocked)
      .then(pDirectFinish)
      .then(wFastObserve)
      .expect(wState == "done" and not(parked) and inv_all_safe)
  }

  run parkedWaiterBroadcastAndReuseTest = {
    init
      .then(wEnterMx)
      .then(wParkPending)
      .then(pDirectWinParked)
      .then(pDirectFinish)
      .then(pDirectBroadcast)
      .then(wFastObserve)
      .then(wFastReset)
      .then(pStaleAttempt)
      .then(pDirectWinUnlocked)
      .then(pDirectFinish)
      .then(wFastObserve)
      .expect(gen == 1 and wState == "done" and inv_all_safe)
  }

  run generalPostMixedWaiterNoDeadlockTest = {
    init
      .then(pGeneralWinLocked)
      .then(wEnterMx)
      .then(wSleepLockedPub)
      .then(pGeneralCommit)
      .then(wFastObserve)
      .expect(wState == "done" and inv_all_safe)
  }

  run supervisorPrepareWaitAndPostTest = {
    init
      .then(wEnterMx)
      .then(wParkPending)
      .then(pDirectWinParked)
      .then(pDirectFinish)
      .then(pDirectBroadcast)
      .then(wFastObserve)
      .expect(wState == "done" and inv_all_safe)
  }
}
