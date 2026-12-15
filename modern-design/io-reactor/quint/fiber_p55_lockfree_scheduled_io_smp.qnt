// Program P55 (Stage M103 / Phase C156):
// Lock-Free Single-Waiter ScheduledIo Atomic Park/Dispatch, `kevent.udata` Direct
// Slab Pointer, and Single-Atomic-RMW `bump_and_clear` (`(cur + 2) & ~1`).
//
// Models a single FD with:
//   - Packed `rState = 2 * gen + hasWaiter` (updated by `fetch_or(1)` on park and
//     `(cur + 2) & ~1` on `kevent` arrival; NEVER cleared in dispatch!)
//   - `armed` & `closed` flags
//   - Lock-free `slotFast` (`0 = EMPTY`, `1 = FK1`, `2 = FK2`) accessed ONLY via
//     atomic `CAS(0 -> fk)` and `XCHG(-> 0)` across park, cancel, dispatch, and close.
//
// Proves:
//   1. Exact-once ownership of every parked `fk` (`inv_exact_once_ownership`)
//   2. Zero lost wakeup after edge or close (`inv_no_lost_wake`)
//   3. Zero waiter stranded after close drain (`inv_no_strand_after_close`)
//   4. Exact `bump_and_clear` binary arithmetic (`inv_bump_and_clear_exact`)
//   5. Zero use-after-reclaim on race cancellation (`inv_no_use_after_reclaim`)

module fiber_p55_lockfree_scheduled_io_smp {
  // Packed rState = 2 * gen + hasWaiter
  var rState: int
  var armed: bool
  var closed: bool
  var closeDrained: bool

  // Lock-free single-waiter slot: 0 = EMPTY, 1 = FK1
  var slotFast: int

  // Waiter 1 lifecycle:
  //   "IDLE" -> "SEEN" (snapshotted seenGen before EAGAIN)
  //          -> "INSTALLED" (CAS slotFast: 0 -> 1)
  //          -> "PARKED" (published waiter bit & Dekker passed)
  //          -> "NEED_CANCEL" (Dekker saw gen advanced or closed/disarmed)
  //          -> "DONE" (reclaimed via XCHG or resumed by reactor/close)
  var w1State: str
  var w1SeenGen: int
  var w1Wakes: int
  var w1Reclaims: int

  // Reactor pending dispatch queue (count of queued dispatches from bump_and_clear)
  var pendingDispatch: int
  var badBump: int
  var badReclaim: int

  pure def stateGen(s: int): int = s / 2
  pure def stateWaiter(s: int): int = s % 2

  // Exact single-word atomic `bump_and_clear`: `(cur + 2) & ~1`
  pure def bumpAndClearVal(cur: int): int =
    if (cur % 2 == 1) cur + 1 else cur + 2

  action init = all {
    rState' = 0,
    armed' = true,
    closed' = false,
    closeDrained' = false,
    slotFast' = 0,
    w1State' = "IDLE",
    w1SeenGen' = 0,
    w1Wakes' = 0,
    w1Reclaims' = 0,
    pendingDispatch' = 0,
    badBump' = 0,
    badReclaim' = 0,
  }

  // Step 1: Waiter snapshots `seenGen = stateGen(rState)` before non-blocking read -> EAGAIN
  action w1Snapshot = all {
    w1State == "IDLE",
    armed,
    not(closed),
    w1State' = "SEEN",
    w1SeenGen' = stateGen(rState),
    rState' = rState,
    armed' = armed,
    closed' = closed,
    closeDrained' = closeDrained,
    slotFast' = slotFast,
    w1Wakes' = w1Wakes,
    w1Reclaims' = w1Reclaims,
    pendingDispatch' = pendingDispatch,
    badBump' = badBump,
    badReclaim' = badReclaim,
  }

  // Step 2: Lock-free `CAS(&slotFast, 0, 1)` (ZERO st->lock!)
  action w1CasInstall = all {
    w1State == "SEEN",
    slotFast == 0,
    slotFast' = 1,
    w1State' = "INSTALLED",
    rState' = rState,
    armed' = armed,
    closed' = closed,
    closeDrained' = closeDrained,
    w1SeenGen' = w1SeenGen,
    w1Wakes' = w1Wakes,
    w1Reclaims' = w1Reclaims,
    pendingDispatch' = pendingDispatch,
    badBump' = badBump,
    badReclaim' = badReclaim,
  }

  // Step 3: Single-word atomic `fetch_or(&rState, 1, SEQ_CST)` returning old gen,
  // followed by `armed && !closed` check.
  action w1PublishAndCheck = {
    val oldGen = stateGen(rState)
    val newRState = if (stateWaiter(rState) == 1) rState else rState + 1
    val ok = (oldGen == w1SeenGen) and armed and not(closed)
    all {
      w1State == "INSTALLED",
      rState' = newRState,
      w1State' = if (ok) "PARKED" else "NEED_CANCEL",
      armed' = armed,
      closed' = closed,
      closeDrained' = closeDrained,
      slotFast' = slotFast,
      w1SeenGen' = w1SeenGen,
      w1Wakes' = w1Wakes,
      w1Reclaims' = w1Reclaims,
      pendingDispatch' = pendingDispatch,
      badBump' = badBump,
      badReclaim' = badReclaim,
    }
  }

  // Step 4: Race cancellation via atomic `XCHG(&slotFast, 0, SEQ_CST)`:
  //   - If prev == 1: waiter reclaimed its own fk cleanly (reclaim += 1, state -> DONE).
  //   - If prev == 0: reactor or close ALREADY popped fk and owns its wakeup (state -> PARKED).
  action w1CancelXchg = {
    val prev = slotFast
    all {
      w1State == "NEED_CANCEL",
      slotFast' = 0,
      w1Reclaims' = if (prev == 1) w1Reclaims + 1 else w1Reclaims,
      w1State' = if (prev == 1) "DONE" else "PARKED",
      badReclaim' = if (prev != 1 and w1Reclaims > 0) badReclaim + 1 else badReclaim,
      rState' = rState,
      armed' = armed,
      closed' = closed,
      closeDrained' = closeDrained,
      w1SeenGen' = w1SeenGen,
      w1Wakes' = w1Wakes,
      pendingDispatch' = pendingDispatch,
      badBump' = badBump,
    }
  }

  // Step 5: Reactor `kevent()` receives edge via `udata = st` and executes
  // single-atomic `bump_and_clear(&rState)`.
  action reactorEdgeBumpAndClear = {
    val oldGen = stateGen(rState)
    val hadWaiter = stateWaiter(rState)
    val nextS = bumpAndClearVal(rState)
    val arithOk = (stateGen(nextS) == oldGen + 1) and (stateWaiter(nextS) == 0)
    all {
      armed,
      not(closed),
      stateGen(rState) < 6,
      rState' = nextS,
      pendingDispatch' = if (hadWaiter == 1) pendingDispatch + 1 else pendingDispatch,
      badBump' = if (arithOk) badBump else badBump + 1,
      armed' = armed,
      closed' = closed,
      closeDrained' = closeDrained,
      slotFast' = slotFast,
      w1State' = w1State,
      w1SeenGen' = w1SeenGen,
      w1Wakes' = w1Wakes,
      w1Reclaims' = w1Reclaims,
      badReclaim' = badReclaim,
    }
  }

  // Step 6: Lock-free `%io-dispatch-batch-fast-c!` pops `slotFast` via atomic `XCHG(&slotFast, 0)`
  // (ZERO st->lock, ZERO clear_waiter!).
  action reactorLockfreeDispatch = {
    val popped = slotFast
    all {
      pendingDispatch > 0,
      pendingDispatch' = pendingDispatch - 1,
      slotFast' = 0,
      w1Wakes' = if (popped == 1) w1Wakes + 1 else w1Wakes,
      w1State' = if (popped == 1 and w1State == "PARKED") "DONE" else w1State,
      rState' = rState,
      armed' = armed,
      closed' = closed,
      closeDrained' = closeDrained,
      w1SeenGen' = w1SeenGen,
      w1Reclaims' = w1Reclaims,
      badBump' = badBump,
      badReclaim' = badReclaim,
    }
  }

  // Step 7: Concurrent close sets `closed = true, armed = false` (SEQ_CST) BEFORE
  // draining `slotFast` via atomic `XCHG(&slotFast, 0)`.
  action closeMarkDisarmed = all {
    not(closed),
    closed' = true,
    armed' = false,
    closeDrained' = false,
    rState' = rState,
    slotFast' = slotFast,
    w1State' = w1State,
    w1SeenGen' = w1SeenGen,
    w1Wakes' = w1Wakes,
    w1Reclaims' = w1Reclaims,
    pendingDispatch' = pendingDispatch,
    badBump' = badBump,
    badReclaim' = badReclaim,
  }

  action closeDrainXchg = {
    val popped = slotFast
    all {
      closed,
      not(closeDrained),
      closeDrained' = true,
      slotFast' = 0,
      w1Wakes' = if (popped == 1) w1Wakes + 1 else w1Wakes,
      w1State' = if (popped == 1 and w1State == "PARKED") "DONE" else w1State,
      rState' = rState,
      armed' = armed,
      closed' = closed,
      w1SeenGen' = w1SeenGen,
      w1Reclaims' = w1Reclaims,
      pendingDispatch' = pendingDispatch,
      badBump' = badBump,
      badReclaim' = badReclaim,
    }
  }

  action step = any {
    w1Snapshot,
    w1CasInstall,
    w1PublishAndCheck,
    w1CancelXchg,
    reactorEdgeBumpAndClear,
    reactorLockfreeDispatch,
    closeMarkDisarmed,
    closeDrainXchg,
  }

  // Invariant 1: Exact-once ownership (at most 1 wake + reclaim total!)
  val inv_exact_once_ownership: bool =
    (w1Wakes + w1Reclaims) <= 1

  // Invariant 2: Zero lost wakeup when parked and an edge already occurred after seenGen
  val inv_no_lost_wake: bool =
    if (w1State == "PARKED" and slotFast == 1 and stateGen(rState) > w1SeenGen)
      pendingDispatch > 0 or (closed and not(closeDrained))
    else true

  // Invariant 3: Zero waiter stranded in slotFast after close drain completes
  val inv_no_strand_after_close: bool =
    if (closeDrained and w1State == "PARKED") slotFast == 0 else true

  // Invariant 4: Exact bump_and_clear binary arithmetic
  val inv_bump_and_clear_exact: bool =
    badBump == 0

  // Invariant 5: Zero invalid reclaim
  val inv_no_use_after_reclaim: bool =
    badReclaim == 0

  val inv_all: bool = all {
    inv_exact_once_ownership,
    inv_no_lost_wake,
    inv_no_strand_after_close,
    inv_bump_and_clear_exact,
    inv_no_use_after_reclaim,
  }
}
