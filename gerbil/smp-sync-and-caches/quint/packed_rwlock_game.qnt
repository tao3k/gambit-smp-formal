// -*- mode: quint; -*-
// Adversarial Red-Team Game for Gerbil v0.19.1 Packed Lock-Free Read-Fast-Path RWLock.
// Models fast-path readers (CAS on packed AtomicFxBox), slow-path readers (mx + rcv),
// writers (mx + wcv + seq_cst WRITER_WAIT registration + async-interrupt unwind), and
// 5 concrete red-team attack actions.

module packed_rwlock_game {
  var readers: int
  var writer_active: bool
  var writers_waiting: int
  var writer_registered: bool
  var writer_sleeping: bool
  var reader_sleeping: bool
  var mx_held_by_writer: bool

  // Fault registers
  var fault_mutex: bool
  var fault_lost_wakeup: bool
  var fault_starvation: bool
  var fault_underflow: bool
  var fault_leak: bool
  var peer_writer_waiting: bool
  var writer_held_box: bool

  action init = all {
    readers' = 0,
    writer_active' = false,
    writers_waiting' = 0,
    writer_registered' = false,
    writer_sleeping' = false,
    reader_sleeping' = false,
    mx_held_by_writer' = false,
    fault_mutex' = false,
    fault_lost_wakeup' = false,
    fault_starvation' = false,
    fault_underflow' = false,
    fault_leak' = false,
    peer_writer_waiting' = false,
    writer_held_box' = false,
  }

  // --- Hardened protocol transitions ---

  action readerFastAcquire = all {
    not(writer_active),
    writers_waiting == 0,
    readers < 3,
    readers' = readers + 1,
    writer_active' = writer_active,
    writers_waiting' = writers_waiting,
    writer_registered' = writer_registered,
    writer_sleeping' = writer_sleeping,
    reader_sleeping' = reader_sleeping,
    mx_held_by_writer' = mx_held_by_writer,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_starvation' = fault_starvation,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
    peer_writer_waiting' = peer_writer_waiting,
    writer_held_box' = writer_held_box,
  }

  action readerFastRelease = all {
    readers > 0,
    val r_next = readers - 1
    val wake_w = r_next == 0 and writers_waiting > 0 and writer_sleeping
    all {
      readers' = r_next,
      writer_sleeping' = if (wake_w) false else writer_sleeping,
      writer_active' = writer_active,
      writers_waiting' = writers_waiting,
      writer_registered' = writer_registered,
      reader_sleeping' = reader_sleeping,
      mx_held_by_writer' = mx_held_by_writer,
      fault_mutex' = fault_mutex,
      fault_lost_wakeup' = fault_lost_wakeup,
      fault_starvation' = fault_starvation,
      fault_underflow' = fault_underflow,
      fault_leak' = fault_leak,
      peer_writer_waiting' = peer_writer_waiting,
      writer_held_box' = writer_held_box,
    }
  }

  action readerSlowSleep = all {
    writer_active or writers_waiting > 0,
    not(reader_sleeping),
    not(mx_held_by_writer),
    reader_sleeping' = true,
    readers' = readers,
    writer_active' = writer_active,
    writers_waiting' = writers_waiting,
    writer_registered' = writer_registered,
    writer_sleeping' = writer_sleeping,
    mx_held_by_writer' = mx_held_by_writer,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_starvation' = fault_starvation,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
    peer_writer_waiting' = peer_writer_waiting,
    writer_held_box' = writer_held_box,
  }

  action readerSlowWakeAcquire = all {
    reader_sleeping,
    not(writer_active),
    writers_waiting == 0,
    readers < 3,
    reader_sleeping' = false,
    readers' = readers + 1,
    writer_active' = writer_active,
    writers_waiting' = writers_waiting,
    writer_registered' = writer_registered,
    writer_sleeping' = writer_sleeping,
    mx_held_by_writer' = mx_held_by_writer,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_starvation' = fault_starvation,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
    peer_writer_waiting' = peer_writer_waiting,
    writer_held_box' = writer_held_box,
  }

  action writerRegister = all {
    not(mx_held_by_writer),
    not(writer_registered),
    not(writer_sleeping),
    not(writer_active),
    writers_waiting < 2,
    mx_held_by_writer' = true,
    writers_waiting' = writers_waiting + 1,
    writer_registered' = true,
    readers' = readers,
    writer_active' = writer_active,
    writer_sleeping' = writer_sleeping,
    reader_sleeping' = reader_sleeping,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_starvation' = fault_starvation,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
    peer_writer_waiting' = peer_writer_waiting,
    writer_held_box' = writer_held_box,
  }

  action peerWriterQueue = all {
    writer_registered,
    not(peer_writer_waiting),
    writers_waiting < 2,
    peer_writer_waiting' = true,
    writers_waiting' = writers_waiting + 1,
    readers' = readers,
    writer_active' = writer_active,
    writer_registered' = writer_registered,
    writer_sleeping' = writer_sleeping,
    reader_sleeping' = reader_sleeping,
    mx_held_by_writer' = mx_held_by_writer,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_starvation' = fault_starvation,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
    writer_held_box' = writer_held_box,
  }

  action writerCheckAndSleep = all {
    mx_held_by_writer,
    writer_registered,
    readers > 0 or writer_active,
    mx_held_by_writer' = false,
    writer_sleeping' = true,
    readers' = readers,
    writer_active' = writer_active,
    writers_waiting' = writers_waiting,
    writer_registered' = writer_registered,
    reader_sleeping' = reader_sleeping,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_starvation' = fault_starvation,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
    peer_writer_waiting' = peer_writer_waiting,
    writer_held_box' = writer_held_box,
  }

  action writerAcquire = all {
    writer_registered,
    not(writer_sleeping),
    readers == 0,
    not(writer_active),
    writers_waiting > 0,
    mx_held_by_writer' = false,
    writer_registered' = false,
    writers_waiting' = writers_waiting - 1,
    writer_active' = true,
    writer_held_box' = true,
    readers' = readers,
    writer_sleeping' = writer_sleeping,
    reader_sleeping' = reader_sleeping,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_starvation' = fault_starvation,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
    peer_writer_waiting' = peer_writer_waiting,
  }

  action writerCancelUnwind = all {
    writer_registered,
    writers_waiting > 0,
    val w_next = writers_waiting - 1
    val wake_r = not(writer_active) and w_next == 0
    val wake_peer = peer_writer_waiting and not(writer_active) and readers == 0
    all {
      mx_held_by_writer' = false,
      writer_registered' = if (wake_peer) true else false,
      writer_sleeping' = false,
      writers_waiting' = w_next,
      reader_sleeping' = if (wake_r) false else reader_sleeping,
      peer_writer_waiting' = if (wake_peer) false else peer_writer_waiting,
      readers' = readers,
      writer_active' = writer_active,
      fault_mutex' = fault_mutex,
      fault_lost_wakeup' = fault_lost_wakeup,
      fault_starvation' = fault_starvation,
      fault_underflow' = fault_underflow,
      fault_leak' = fault_leak,
      writer_held_box' = writer_held_box,
    }
  }

  // Peer writer promotes to active registered writer when primary writer finishes.
  action peerWriterPromote = all {
    peer_writer_waiting,
    not(writer_registered),
    not(writer_active),
    not(mx_held_by_writer),
    writers_waiting > 0,
    peer_writer_waiting' = false,
    writer_registered' = true,
    writer_sleeping' = false,
    mx_held_by_writer' = true,
    readers' = readers,
    writer_active' = writer_active,
    writers_waiting' = writers_waiting,
    reader_sleeping' = reader_sleeping,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_starvation' = fault_starvation,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
    writer_held_box' = writer_held_box,
  }

  // Hardened post-commit async interrupt: held_box was set atomically under
  // (not interrupts-enabled) inside an already-installed exception handler, so
  // unwinding right after commit releases writer_active and wakes peer writer/readers.
  action writerPostCommitInterruptHandled = all {
    writer_active,
    writer_held_box,
    val has_peer = peer_writer_waiting
    val w_next = if (has_peer and writers_waiting > 0) writers_waiting - 1 else writers_waiting
    all {
      writer_active' = false,
      writer_held_box' = false,
      peer_writer_waiting' = false,
      writers_waiting' = w_next,
      writer_sleeping' = if (w_next > 0) false else writer_sleeping,
      reader_sleeping' = if (w_next == 0) false else reader_sleeping,
      readers' = readers,
      writer_registered' = writer_registered,
      mx_held_by_writer' = mx_held_by_writer,
      fault_mutex' = fault_mutex,
      fault_lost_wakeup' = fault_lost_wakeup,
      fault_starvation' = fault_starvation,
      fault_underflow' = fault_underflow,
      fault_leak' = fault_leak,
    }
  }

  action writerRelease = all {
    writer_active,
    writer_held_box,
    val has_peer = peer_writer_waiting
    val w_next = if (has_peer and writers_waiting > 0) writers_waiting - 1 else writers_waiting
    all {
      writer_active' = false,
      writer_held_box' = false,
      peer_writer_waiting' = false,
      writers_waiting' = w_next,
      writer_sleeping' = if (w_next > 0) false else writer_sleeping,
      reader_sleeping' = if (w_next == 0) false else reader_sleeping,
      readers' = readers,
      writer_registered' = writer_registered,
      mx_held_by_writer' = mx_held_by_writer,
      fault_mutex' = fault_mutex,
      fault_lost_wakeup' = fault_lost_wakeup,
      fault_starvation' = fault_starvation,
      fault_underflow' = fault_underflow,
      fault_leak' = fault_leak,
    }
  }

  // --- Red-Team Adversarial Mutant Actions ---

  action badDropSeqCstLostWakeup = all {
    readers == 1,
    mx_held_by_writer,
    writer_registered,
    writers_waiting > 0,
    readers' = 0,
    mx_held_by_writer' = false,
    writer_sleeping' = true,
    fault_lost_wakeup' = true,
    writer_active' = writer_active,
    writers_waiting' = writers_waiting,
    writer_registered' = writer_registered,
    reader_sleeping' = reader_sleeping,
    fault_mutex' = fault_mutex,
    fault_starvation' = fault_starvation,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
    peer_writer_waiting' = peer_writer_waiting,
    writer_held_box' = writer_held_box,
  }

  action badReaderBypassWaitingWriter = all {
    not(writer_active),
    writers_waiting > 0,
    readers' = readers + 1,
    fault_starvation' = true,
    writer_active' = writer_active,
    writers_waiting' = writers_waiting,
    writer_registered' = writer_registered,
    writer_sleeping' = writer_sleeping,
    reader_sleeping' = reader_sleeping,
    mx_held_by_writer' = mx_held_by_writer,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
    peer_writer_waiting' = peer_writer_waiting,
    writer_held_box' = writer_held_box,
  }

  action badBlindFetchSubUnderflow = all {
    readers == 0,
    writer_active' = true,
    fault_underflow' = true,
    readers' = readers,
    writers_waiting' = writers_waiting,
    writer_registered' = writer_registered,
    writer_sleeping' = writer_sleeping,
    reader_sleeping' = reader_sleeping,
    mx_held_by_writer' = mx_held_by_writer,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_starvation' = fault_starvation,
    fault_leak' = fault_leak,
    peer_writer_waiting' = peer_writer_waiting,
    writer_held_box' = writer_held_box,
  }

  action badCancelWriterSkipsRcvWake = all {
    writer_registered,
    writers_waiting == 1,
    not(writer_active),
    reader_sleeping,
    mx_held_by_writer' = false,
    writer_registered' = false,
    writer_sleeping' = false,
    writers_waiting' = 0,
    fault_starvation' = true,
    readers' = readers,
    writer_active' = writer_active,
    reader_sleeping' = reader_sleeping,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
    peer_writer_waiting' = peer_writer_waiting,
    writer_held_box' = writer_held_box,
  }

  action badIntrBetweenRegAndFlag = all {
    not(writer_registered),
    writers_waiting == 0,
    writers_waiting' = 1,
    fault_leak' = true,
    readers' = readers,
    writer_active' = writer_active,
    writer_registered' = writer_registered,
    writer_sleeping' = writer_sleeping,
    reader_sleeping' = reader_sleeping,
    mx_held_by_writer' = mx_held_by_writer,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_starvation' = fault_starvation,
    fault_underflow' = fault_underflow,
    peer_writer_waiting' = peer_writer_waiting,
    writer_held_box' = writer_held_box,
  }

  // Reproduces real CI failure: w1 committed WRITER_ACTIVE while peer w2 waited
  // on wcv, then took an async interrupt before do-with-rwlock installed its
  // exception handler, leaking writer_active=true permanently and starving w2.
  action badAsyncInterruptAfterCommitLeaksWriter = all {
    writer_active,
    peer_writer_waiting,
    writer_held_box' = false,
    fault_leak' = true,
    fault_starvation' = true,
    readers' = readers,
    writer_active' = writer_active,
    writers_waiting' = writers_waiting,
    writer_registered' = writer_registered,
    writer_sleeping' = writer_sleeping,
    reader_sleeping' = reader_sleeping,
    mx_held_by_writer' = mx_held_by_writer,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_underflow' = fault_underflow,
    peer_writer_waiting' = peer_writer_waiting,
  }

  action step = any {
    readerFastAcquire,
    readerFastRelease,
    readerSlowSleep,
    readerSlowWakeAcquire,
    writerRegister,
    peerWriterQueue,
    peerWriterPromote,
    writerCheckAndSleep,
    writerAcquire,
    writerCancelUnwind,
    writerPostCommitInterruptHandled,
    writerRelease,
  }

  // Negative mutant step dispatchers for fail-closed simulation gates
  action stepNegLostWakeup = any { step, badDropSeqCstLostWakeup }
  action stepNegBypassWriter = any { step, badReaderBypassWaitingWriter }
  action stepNegUnderflow = any { step, badBlindFetchSubUnderflow }
  action stepNegCancelStarve = any { step, badCancelWriterSkipsRcvWake }
  action stepNegIntrLeak = any { step, badIntrBetweenRegAndFlag }
  action stepNegPostCommitIntrLeak = any { step, badAsyncInterruptAfterCommitLeaksWriter }

  val inv_mutual_exclusion = not(readers > 0 and writer_active)
  val inv_no_lost_wakeup = not(fault_lost_wakeup) and not(writer_sleeping and readers == 0 and not(writer_active) and not(mx_held_by_writer))
  val inv_no_starvation = not(fault_starvation)
  val inv_no_underflow = not(fault_underflow) and readers >= 0
  val inv_no_leak = not(fault_leak) and (not(writer_active) or writer_held_box) and (writers_waiting == 0 or writer_registered or peer_writer_waiting)

  val inv_hardened_all = all {
    inv_mutual_exclusion,
    inv_no_lost_wakeup,
    inv_no_starvation,
    inv_no_underflow,
    inv_no_leak,
  }

  // --- Witness Tests (Hardened + 5 Red-Team Attacks) ---

  run hardenedWritePreferenceAndCancelTest = {
    init
      .then(readerFastAcquire)
      .then(writerRegister)
      .then(writerCheckAndSleep)
      .then(readerSlowSleep)
      .then(readerFastRelease)
      .then(writerAcquire)
      .then(writerRelease)
      .then(readerFastAcquire)
      .then(readerFastRelease)
      .expect(inv_hardened_all)
  }

  run attack1LostWakeupWitnessTest = {
    init
      .then(readerFastAcquire)
      .then(writerRegister)
      .then(badDropSeqCstLostWakeup)
      .expect(not(inv_no_lost_wakeup))
  }

  run attack2BypassWriterWitnessTest = {
    init
      .then(writerRegister)
      .then(badReaderBypassWaitingWriter)
      .expect(not(inv_no_starvation))
  }

  run attack3UnderflowWitnessTest = {
    init
      .then(badBlindFetchSubUnderflow)
      .expect(not(inv_no_underflow))
  }

  run attack4CancelStarveWitnessTest = {
    init
      .then(readerFastAcquire)
      .then(writerRegister)
      .then(writerCheckAndSleep)
      .then(readerSlowSleep)
      .then(badCancelWriterSkipsRcvWake)
      .expect(not(inv_no_starvation))
  }

  run attack5IntrLeakWitnessTest = {
    init
      .then(badIntrBetweenRegAndFlag)
      .expect(not(inv_no_leak))
  }

  run attack6PostCommitIntrLeakWitnessTest = {
    init
      .then(readerFastAcquire)
      .then(writerRegister)
      .then(peerWriterQueue)
      .then(writerCheckAndSleep)
      .then(readerFastRelease)
      .then(writerAcquire)
      .then(badAsyncInterruptAfterCommitLeaksWriter)
      .expect(not(inv_no_leak) and not(inv_no_starvation))
  }
}
