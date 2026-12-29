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
    readers' = readers,
    writer_sleeping' = writer_sleeping,
    reader_sleeping' = reader_sleeping,
    fault_mutex' = fault_mutex,
    fault_lost_wakeup' = fault_lost_wakeup,
    fault_starvation' = fault_starvation,
    fault_underflow' = fault_underflow,
    fault_leak' = fault_leak,
  }

  action writerCancelUnwind = all {
    writer_registered,
    writers_waiting > 0,
    val w_next = writers_waiting - 1
    val wake_r = not(writer_active) and w_next == 0
    all {
      mx_held_by_writer' = false,
      writer_registered' = false,
      writer_sleeping' = false,
      writers_waiting' = w_next,
      reader_sleeping' = if (wake_r) false else reader_sleeping,
      readers' = readers,
      writer_active' = writer_active,
      fault_mutex' = fault_mutex,
      fault_lost_wakeup' = fault_lost_wakeup,
      fault_starvation' = fault_starvation,
      fault_underflow' = fault_underflow,
      fault_leak' = fault_leak,
    }
  }

  action writerRelease = all {
    writer_active,
    val has_w = writers_waiting > 0
    all {
      writer_active' = false,
      writer_sleeping' = if (has_w) false else writer_sleeping,
      reader_sleeping' = if (not(has_w)) false else reader_sleeping,
      readers' = readers,
      writers_waiting' = writers_waiting,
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
  }

  action step = any {
    readerFastAcquire,
    readerFastRelease,
    readerSlowSleep,
    readerSlowWakeAcquire,
    writerRegister,
    writerCheckAndSleep,
    writerAcquire,
    writerCancelUnwind,
    writerRelease,
  }

  // Negative mutant step dispatchers for fail-closed simulation gates
  action stepNegLostWakeup = any { step, badDropSeqCstLostWakeup }
  action stepNegBypassWriter = any { step, badReaderBypassWaitingWriter }
  action stepNegUnderflow = any { step, badBlindFetchSubUnderflow }
  action stepNegCancelStarve = any { step, badCancelWriterSkipsRcvWake }
  action stepNegIntrLeak = any { step, badIntrBetweenRegAndFlag }

  val inv_mutual_exclusion = not(readers > 0 and writer_active)
  val inv_no_lost_wakeup = not(fault_lost_wakeup) and not(writer_sleeping and readers == 0 and not(writer_active) and not(mx_held_by_writer))
  val inv_no_starvation = not(fault_starvation)
  val inv_no_underflow = not(fault_underflow) and readers >= 0
  val inv_no_leak = not(fault_leak) and (writers_waiting == 0 or writer_registered)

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
}
