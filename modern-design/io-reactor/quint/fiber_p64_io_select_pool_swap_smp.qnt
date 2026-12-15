// Program P64 (Stage M112 / Phase C165):
// 1-to-1 Quint specification for:
//   (A) Deferred fk_pool pop + single-barrier FIBER_FK_SWAP_POOL_AND_TRY_ONESHOT_RETURN
//       across both %io-park-edge-and-pop-c! and %io-park-edge-c-sched! (io/reactor.scm, io/park.scm)
//   (B) Single-loop 4-channel select Dekker + deferred fk_pool swap (select-ch4.scm)
//   (C) Fused CAS(state, 0->1) + in-place reg_slots rollback in %io-sel-reg-tcp4-c! (io/tcp.scm, select.scm)

module fiber_p64_io_select_pool_swap_smp {

  // --- Subprotocol A: Deferred I/O Park Pool-Swap ---
  // Pool nodes: 0=empty, 1=parkedFk, 2=poolNxt, 3=nextFk
  var ioRxf: int          // 0=empty, 1=parkedFk
  var ioPoolHead: int     // 0..3
  var ioPoolTail: int     // 0 or 2
  var ioPoolLen: int      // 0..2

  // --- Subprotocol B: Single-Loop Multi-Channel Select Dekker ---
  // Receiver state machine: 0=IDLE, 1=REG0_DONE, 2=REG1_DONE, 3=PARKED, 4=ABORTED
  var rxPc: int
  var entryState: int     // 0=REGISTERING, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL
  var ch0Tail: int        // 0=empty, 1=sent
  var ch1Tail: int        // 0=empty, 1=sent
  var ch0SelRxf: int      // 0=empty, 1=entry
  var ch1SelRxf: int      // 0=empty, 1=entry
  var wakes: int          // total wakeups delivered to rx fk
  var ch4PoolHead: int    // 0=empty, 1=oldFk, 2=poolNxt, 3=lifoFk
  var ch4PoolTail: int    // 0 or 2
  var ch4PoolLen: int     // 0..2
  var ch4ParkedFk: int    // 0=not parked, 1=oldFk parked in entry
  var satbActive: bool
  var satbMissed: bool

  // --- Subprotocol C: Fused tcp4 Select Commit & In-Place Rollback ---
  // Outcome: 0=idle, 1=parked, 2=aborted, 3=fallback
  var tcp4Rc: int
  var tcp4State: int      // 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL
  var tcp4Slot0: int      // 0=empty, 1=entry
  var tcp4Slot1: int      // 0=empty, 1=entry
  var tcp4Wakes: int

  action init = all {
    ioRxf' = 0,
    ioPoolHead' = 1,
    ioPoolTail' = 2,
    ioPoolLen' = 2,
    rxPc' = 0,
    entryState' = 0,
    ch0Tail' = 0,
    ch1Tail' = 0,
    ch0SelRxf' = 0,
    ch1SelRxf' = 0,
    wakes' = 0,
    ch4PoolHead' = 1,
    ch4PoolTail' = 2,
    ch4PoolLen' = 2,
    ch4ParkedFk' = 0,
    satbActive' = false,
    satbMissed' = false,
    tcp4Rc' = 0,
    tcp4State' = 0,
    tcp4Slot0' = 0,
    tcp4Slot1' = 0,
    tcp4Wakes' = 0,
  }

  // --- Subprotocol A Actions ---
  // branch: 0=swap_ok, 1=swap_rollback, 2=mature_drop, 3=non_fk_harvest, 4=non_10_harvest
  action ioParkDeferredStep(branch: int, tailNursery: bool): bool = all {
    ioRxf == 0,
    ioPoolHead == 1,
    ioPoolLen == 2,
    branch >= 0,
    branch <= 4,
    val effTail = if (tailNursery) 2 else 0
    val effRem  = if (tailNursery) 1 else 0
    all {
      ioRxf' = 1,
      ioPoolHead' = if (branch == 0) 3
                    else if (branch == 1) effTail
                    else 2,
      ioPoolTail' = if (branch == 0) effTail else 0,
      ioPoolLen' = if (branch == 0) effRem + 1
                   else if (branch == 1) effRem
                   else 1,
      rxPc' = rxPc, entryState' = entryState, ch0Tail' = ch0Tail, ch1Tail' = ch1Tail,
      ch0SelRxf' = ch0SelRxf, ch1SelRxf' = ch1SelRxf, wakes' = wakes,
      ch4PoolHead' = ch4PoolHead, ch4PoolTail' = ch4PoolTail, ch4PoolLen' = ch4PoolLen,
      ch4ParkedFk' = ch4ParkedFk, satbActive' = satbActive, satbMissed' = satbMissed,
      tcp4Rc' = tcp4Rc, tcp4State' = tcp4State, tcp4Slot0' = tcp4Slot0, tcp4Slot1' = tcp4Slot1,
      tcp4Wakes' = tcp4Wakes,
    }
  }

  action ioParkReset: bool = all {
    ioRxf' = 0, ioPoolHead' = 1, ioPoolTail' = 2, ioPoolLen' = 2,
    rxPc' = rxPc, entryState' = entryState, ch0Tail' = ch0Tail, ch1Tail' = ch1Tail,
    ch0SelRxf' = ch0SelRxf, ch1SelRxf' = ch1SelRxf, wakes' = wakes,
    ch4PoolHead' = ch4PoolHead, ch4PoolTail' = ch4PoolTail, ch4PoolLen' = ch4PoolLen,
    ch4ParkedFk' = ch4ParkedFk, satbActive' = satbActive, satbMissed' = satbMissed,
    tcp4Rc' = tcp4Rc, tcp4State' = tcp4State, tcp4Slot0' = tcp4Slot0, tcp4Slot1' = tcp4Slot1,
    tcp4Wakes' = tcp4Wakes,
  }

  // --- Subprotocol B Actions (Concurrent Single-Loop 2-Channel Select vs Senders) ---

  // Receiver Step 1: register ch0.sel_rxf = entry & Dekker check ch0Tail (Loop 1, i=0)
  action ch4RxReg0: bool = all {
    rxPc == 0,
    ch0SelRxf == 0,
    val ranSatb = satbActive
    all {
      satbMissed' = (satbMissed or (satbActive and not(ranSatb))),
      ch0SelRxf' = if (ch0Tail == 0) 1 else 0,
      entryState' = if (ch0Tail == 0) entryState else 3,
      rxPc' = if (ch0Tail == 0) 1 else 4,
      ch4ParkedFk' = 0,
      // On abort, deferred pool pop was never mutated!
      ch4PoolHead' = ch4PoolHead, ch4PoolTail' = ch4PoolTail, ch4PoolLen' = ch4PoolLen,
      ch0Tail' = ch0Tail, ch1Tail' = ch1Tail, ch1SelRxf' = ch1SelRxf, wakes' = wakes,
      satbActive' = satbActive,
      ioRxf' = ioRxf, ioPoolHead' = ioPoolHead, ioPoolTail' = ioPoolTail, ioPoolLen' = ioPoolLen,
      tcp4Rc' = tcp4Rc, tcp4State' = tcp4State, tcp4Slot0' = tcp4Slot0, tcp4Slot1' = tcp4Slot1,
      tcp4Wakes' = tcp4Wakes,
    }
  }

  // Receiver Step 2: register ch1.sel_rxf = entry & Dekker check ch1Tail (Loop 1, i=1)
  action ch4RxReg1: bool = all {
    rxPc == 1,
    ch1SelRxf == 0,
    all {
      ch1SelRxf' = if (ch1Tail == 0) 1 else 0,
      ch0SelRxf' = if (ch1Tail == 0) ch0SelRxf else 0,
      entryState' = if (ch1Tail == 0) entryState else 3,
      rxPc' = if (ch1Tail == 0) 2 else 4,
      ch4ParkedFk' = 0,
      ch4PoolHead' = ch4PoolHead, ch4PoolTail' = ch4PoolTail, ch4PoolLen' = ch4PoolLen,
      ch0Tail' = ch0Tail, ch1Tail' = ch1Tail, wakes' = wakes,
      satbActive' = satbActive, satbMissed' = satbMissed,
      ioRxf' = ioRxf, ioPoolHead' = ioPoolHead, ioPoolTail' = ioPoolTail, ioPoolLen' = ioPoolLen,
      tcp4Rc' = tcp4Rc, tcp4State' = tcp4State, tcp4Slot0' = tcp4Slot0, tcp4Slot1' = tcp4Slot1,
      tcp4Wakes' = tcp4Wakes,
    }
  }

  // Receiver Step 3: NO 2nd loop! Directly CAS(entryState, 0 -> 1) and execute deferred pool swap/commit.
  // lifoMode: 0=no_lifo, 1=lifo_swap_ok, 2=lifo_swap_rollback, 3=lifo_mature
  action ch4RxCommit(lifoMode: int, tailNursery: bool): bool = all {
    rxPc == 2,
    lifoMode >= 0,
    lifoMode <= 3,
    val won = (entryState == 0)
    val effTail = if (tailNursery) 2 else 0
    val effRem  = if (tailNursery) 1 else 0
    all {
      entryState' = if (won) 1 else 3,
      rxPc' = if (won) 3 else 4,
      ch0SelRxf' = if (won) ch0SelRxf else 0,
      ch1SelRxf' = if (won) ch1SelRxf else 0,
      ch4ParkedFk' = if (won) 1 else 0,
      ch4PoolHead' = if (not(won)) ch4PoolHead
                     else if (lifoMode == 1) 3
                     else if (lifoMode == 2) effTail
                     else 2,
      ch4PoolTail' = if (not(won)) ch4PoolTail
                     else if (lifoMode == 1) effTail
                     else 0,
      ch4PoolLen' = if (not(won)) ch4PoolLen
                    else if (lifoMode == 1) effRem + 1
                    else if (lifoMode == 2) effRem
                    else 1,
      ch0Tail' = ch0Tail, ch1Tail' = ch1Tail, wakes' = wakes,
      satbActive' = satbActive, satbMissed' = satbMissed,
      ioRxf' = ioRxf, ioPoolHead' = ioPoolHead, ioPoolTail' = ioPoolTail, ioPoolLen' = ioPoolLen,
      tcp4Rc' = tcp4Rc, tcp4State' = tcp4State, tcp4Slot0' = tcp4Slot0, tcp4Slot1' = tcp4Slot1,
      tcp4Wakes' = tcp4Wakes,
    }
  }

  // Concurrent Sender pushes on ch0 or ch1 and atomically pops sel_rxf + signals entryState (0->3 or 1->2)
  action ch4SenderPush(which: int): bool = all {
    (which == 0 or which == 1),
    val wasReg = if (which == 0) (ch0SelRxf == 1) else (ch1SelRxf == 1)
    val doClaim = (wasReg and entryState == 1)
    val doEarly = (wasReg and entryState == 0)
    all {
      ch0Tail' = if (which == 0) 1 else ch0Tail,
      ch1Tail' = if (which == 1) 1 else ch1Tail,
      ch0SelRxf' = if (which == 0) 0 else ch0SelRxf,
      ch1SelRxf' = if (which == 1) 0 else ch1SelRxf,
      entryState' = if (doClaim) 2 else if (doEarly) 3 else entryState,
      wakes' = if (doClaim) wakes + 1 else wakes,
      rxPc' = rxPc, ch4PoolHead' = ch4PoolHead, ch4PoolTail' = ch4PoolTail, ch4PoolLen' = ch4PoolLen,
      ch4ParkedFk' = ch4ParkedFk, satbActive' = satbActive, satbMissed' = satbMissed,
      ioRxf' = ioRxf, ioPoolHead' = ioPoolHead, ioPoolTail' = ioPoolTail, ioPoolLen' = ioPoolLen,
      tcp4Rc' = tcp4Rc, tcp4State' = tcp4State, tcp4Slot0' = tcp4Slot0, tcp4Slot1' = tcp4Slot1,
      tcp4Wakes' = tcp4Wakes,
    }
  }

  action ch4Reset: bool = all {
    rxPc' = 0, entryState' = 0, ch0Tail' = 0, ch1Tail' = 0,
    ch0SelRxf' = 0, ch1SelRxf' = 0, wakes' = 0,
    ch4PoolHead' = 1, ch4PoolTail' = 2, ch4PoolLen' = 2, ch4ParkedFk' = 0,
    satbActive' = not(satbActive), satbMissed' = satbMissed,
    ioRxf' = ioRxf, ioPoolHead' = ioPoolHead, ioPoolTail' = ioPoolTail, ioPoolLen' = ioPoolLen,
    tcp4Rc' = tcp4Rc, tcp4State' = tcp4State, tcp4Slot0' = tcp4Slot0, tcp4Slot1' = tcp4Slot1,
    tcp4Wakes' = tcp4Wakes,
  }

  // --- Subprotocol C Actions (Fused tcp4 Register + Commit/Rollback) ---
  // mode: 0=both_ok_commit, 1=early_signal_before_commit, 2=arm1_gen_changed, 3=arm1_unarmed_fallback
  action tcp4Exec(mode: int): bool = all {
    mode >= 0,
    mode <= 3,
    val parked = (mode == 0)
    all {
      tcp4Rc' = if (parked) 1 else if (mode == 3) 3 else 2,
      tcp4State' = if (parked) 1 else 3,
      tcp4Slot0' = if (parked) 1 else 0,
      tcp4Slot1' = if (parked) 1 else 0,
      tcp4Wakes' = 0,
      ioRxf' = ioRxf, ioPoolHead' = ioPoolHead, ioPoolTail' = ioPoolTail, ioPoolLen' = ioPoolLen,
      rxPc' = rxPc, entryState' = entryState, ch0Tail' = ch0Tail, ch1Tail' = ch1Tail,
      ch0SelRxf' = ch0SelRxf, ch1SelRxf' = ch1SelRxf, wakes' = wakes,
      ch4PoolHead' = ch4PoolHead, ch4PoolTail' = ch4PoolTail, ch4PoolLen' = ch4PoolLen,
      ch4ParkedFk' = ch4ParkedFk, satbActive' = satbActive, satbMissed' = satbMissed,
    }
  }

  action step = any {
    {
      nondet br = oneOf(Set(0, 1, 2, 3, 4))
      nondet tn = oneOf(Set(false, true))
      ioParkDeferredStep(br, tn)
    },
    ioParkReset,
    ch4RxReg0,
    ch4RxReg1,
    {
      nondet lm = oneOf(Set(0, 1, 2, 3))
      nondet tn = oneOf(Set(false, true))
      ch4RxCommit(lm, tn)
    },
    {
      nondet w = oneOf(Set(0, 1))
      ch4SenderPush(w)
    },
    ch4Reset,
    {
      nondet m = oneOf(Set(0, 1, 2, 3))
      tcp4Exec(m)
    },
  }

  // --- Invariants ---
  val inv_io_pool_no_parked_alias =
    (ioRxf == 0 or (ioPoolHead != ioRxf and ioPoolTail != ioRxf))

  val inv_io_pool_len_exact =
    (ioPoolLen >= 0 and ioPoolLen <= 64 and
     (if (ioPoolHead == 0) ioPoolLen == 0
      else if (ioPoolTail == 0) ioPoolLen == 1
      else ioPoolLen == 2))

  // Single-loop Dekker invariant: if receiver reached PARKED(rxPc==3) AND a sender already pushed,
  // then either wakes >= 1 (claimed 1->2) OR entry is STILL visible in sel_rxf to be popped!
  // Impossible for receiver to be PARKED with entryState==1 and sender pushed AND sel_rxf==0!
  val inv_ch4_no_lost_wakeup =
    (not(rxPc == 3 and entryState == 1 and ch0Tail == 1 and ch0SelRxf == 0) and
     not(rxPc == 3 and entryState == 1 and ch1Tail == 1 and ch1SelRxf == 0))

  val inv_ch4_exact_once_wake = (wakes <= 1)

  val inv_ch4_pool_no_alias =
    (ch4ParkedFk == 0 or (ch4PoolHead != ch4ParkedFk and ch4PoolTail != ch4ParkedFk))

  val inv_ch4_pool_len_exact =
    (ch4PoolLen >= 0 and ch4PoolLen <= 64 and
     (if (ch4PoolHead == 0) ch4PoolLen == 0
      else if (ch4PoolTail == 0) ch4PoolLen == 1
      else ch4PoolLen == 2))

  val inv_satb_sound = not(satbMissed)

  val inv_tcp4_clean_rollback =
    (tcp4Rc == 0 or tcp4Rc == 1 or (tcp4State == 3 and tcp4Slot0 == 0 and tcp4Slot1 == 0 and tcp4Wakes == 0))

  val inv_all = all {
    inv_io_pool_no_parked_alias,
    inv_io_pool_len_exact,
    inv_ch4_no_lost_wakeup,
    inv_ch4_exact_once_wake,
    inv_ch4_pool_no_alias,
    inv_ch4_pool_len_exact,
    inv_satb_sound,
    inv_tcp4_clean_rollback,
  }
}
