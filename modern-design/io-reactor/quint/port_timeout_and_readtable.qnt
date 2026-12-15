// -*- mode: quint -*-
// Deep Mechanism-Level Specification (Port Timeout Snapshot & Readtable Copy):
// Formalizes the 2 real upstream Gambit SMP data races caught live by GCC TSan:
//   1. Port timeout unlock-before-read (`lib/_io/{tcp-server,directory-and-evqueue,
//      udp,device-close-and-buffers,vector-string-ports-macro}.scm`):
//      readers MUST snapshot (condvar, timeout, timeout-thunk) while holding
//      `macro-port-mutex` BEFORE releasing it, pairing with `set-rtimeout` /
//      `set-wtimeout` which mutates both fields under `macro-port-mutex`.
//   2. `##readtable-copy` (`lib/_io/predefined-ports-and-console.scm`):
//      MUST mutate only the newly allocated `copy`, NEVER the source `rt`
//      (preventing both functional aliasing corruption and concurrent SMP races
//      with `##readtable-copy-shallow` on `##main-readtable`).

module port_timeout_and_readtable {
  // Port mutex owner: 0=FREE, 1=READER, 2=SETTER
  var portLock: int
  var portTimeoutVal: int
  var portThunkGen: int
  var readerSnapVal: int
  var readerSnapGen: int
  var readerWaiting: bool
  var setterInProgress: bool

  // Readtable source (`##main-readtable`) vs copy chartable generation
  var srcRtChartableGen: int
  var copyRtChartableGen: int

  // Fault witness latches
  var portTimeoutRaceFault: bool
  var portTimeoutTornReadFault: bool
  var readtableSourceMutatedFault: bool

  action init = all {
    portLock' = 0,
    portTimeoutVal' = 1,
    portThunkGen' = 1,
    readerSnapVal' = 0,
    readerSnapGen' = 0,
    readerWaiting' = false,
    setterInProgress' = false,
    srcRtChartableGen' = 1,
    copyRtChartableGen' = 0,
    portTimeoutRaceFault' = false,
    portTimeoutTornReadFault' = false,
    readtableSourceMutatedFault' = false,
  }

  // Hardened reader: acquires portLock, snapshots (timeout, thunk) atomically
  // under portLock, then unlocks before blocking in ##wait-for-io!.
  action readerLockAndSnapshotSafe = all {
    portLock == 0,
    not(readerWaiting),
    readerSnapVal' = portTimeoutVal,
    readerSnapGen' = portThunkGen,
    readerWaiting' = true,
    portTimeoutTornReadFault' = (portTimeoutTornReadFault or (portTimeoutVal != portThunkGen)),
    portLock' = 0,
    portTimeoutVal' = portTimeoutVal,
    portThunkGen' = portThunkGen,
    setterInProgress' = setterInProgress,
    srcRtChartableGen' = srcRtChartableGen,
    copyRtChartableGen' = copyRtChartableGen,
    portTimeoutRaceFault' = portTimeoutRaceFault,
    readtableSourceMutatedFault' = readtableSourceMutatedFault,
  }

  action readerFinishWait = all {
    readerWaiting,
    readerWaiting' = false,
    portLock' = portLock,
    portTimeoutVal' = portTimeoutVal,
    portThunkGen' = portThunkGen,
    readerSnapVal' = readerSnapVal,
    readerSnapGen' = readerSnapGen,
    setterInProgress' = setterInProgress,
    srcRtChartableGen' = srcRtChartableGen,
    copyRtChartableGen' = copyRtChartableGen,
    portTimeoutRaceFault' = portTimeoutRaceFault,
    portTimeoutTornReadFault' = portTimeoutTornReadFault,
    readtableSourceMutatedFault' = readtableSourceMutatedFault,
  }

  // Setter locks portLock, writes timeoutVal first (mid-update state), then thunkGen, then unlocks
  action setterBeginUpdate = all {
    portLock == 0,
    not(setterInProgress),
    portTimeoutVal < 4,
    portLock' = 2,
    setterInProgress' = true,
    portTimeoutVal' = portTimeoutVal + 1,
    portThunkGen' = portThunkGen,
    readerSnapVal' = readerSnapVal,
    readerSnapGen' = readerSnapGen,
    readerWaiting' = readerWaiting,
    srcRtChartableGen' = srcRtChartableGen,
    copyRtChartableGen' = copyRtChartableGen,
    portTimeoutRaceFault' = portTimeoutRaceFault,
    portTimeoutTornReadFault' = portTimeoutTornReadFault,
    readtableSourceMutatedFault' = readtableSourceMutatedFault,
  }

  action setterCommitAndUnlock = all {
    portLock == 2,
    setterInProgress,
    portThunkGen' = portTimeoutVal,
    portLock' = 0,
    setterInProgress' = false,
    portTimeoutVal' = portTimeoutVal,
    readerSnapVal' = readerSnapVal,
    readerSnapGen' = readerSnapGen,
    readerWaiting' = readerWaiting,
    srcRtChartableGen' = srcRtChartableGen,
    copyRtChartableGen' = copyRtChartableGen,
    portTimeoutRaceFault' = portTimeoutRaceFault,
    portTimeoutTornReadFault' = portTimeoutTornReadFault,
    readtableSourceMutatedFault' = readtableSourceMutatedFault,
  }

  // Hardened ##readtable-copy: mutates ONLY copy, NEVER source rt!
  action readtableCopySafe = all {
    copyRtChartableGen < 4,
    copyRtChartableGen' = copyRtChartableGen + 1,
    srcRtChartableGen' = srcRtChartableGen,
    portLock' = portLock,
    portTimeoutVal' = portTimeoutVal,
    portThunkGen' = portThunkGen,
    readerSnapVal' = readerSnapVal,
    readerSnapGen' = readerSnapGen,
    readerWaiting' = readerWaiting,
    setterInProgress' = setterInProgress,
    portTimeoutRaceFault' = portTimeoutRaceFault,
    portTimeoutTornReadFault' = portTimeoutTornReadFault,
    readtableSourceMutatedFault' = readtableSourceMutatedFault,
  }

  // --- Negative Mutants (exact legacy Gambit bugs caught by TSan!) ---

  // Mutant 1: reader unlocks portLock BEFORE reading timeout/thunk -> races setter!
  action badReaderUnlockBeforeRead = all {
    not(readerWaiting),
    portTimeoutRaceFault' = (portTimeoutRaceFault or setterInProgress),
    portTimeoutTornReadFault' = (portTimeoutTornReadFault or (portTimeoutVal != portThunkGen)),
    readerSnapVal' = portTimeoutVal,
    readerSnapGen' = portThunkGen,
    readerWaiting' = true,
    portLock' = portLock,
    portTimeoutVal' = portTimeoutVal,
    portThunkGen' = portThunkGen,
    setterInProgress' = setterInProgress,
    srcRtChartableGen' = srcRtChartableGen,
    copyRtChartableGen' = copyRtChartableGen,
    readtableSourceMutatedFault' = readtableSourceMutatedFault,
  }

  // Mutant 2: legacy ##readtable-copy mutates source `rt` instead of `copy`!
  action badReadtableCopyMutatesSource = all {
    srcRtChartableGen' = srcRtChartableGen + 1,
    readtableSourceMutatedFault' = true,
    copyRtChartableGen' = copyRtChartableGen,
    portLock' = portLock,
    portTimeoutVal' = portTimeoutVal,
    portThunkGen' = portThunkGen,
    readerSnapVal' = readerSnapVal,
    readerSnapGen' = readerSnapGen,
    readerWaiting' = readerWaiting,
    setterInProgress' = setterInProgress,
    portTimeoutRaceFault' = portTimeoutRaceFault,
    portTimeoutTornReadFault' = portTimeoutTornReadFault,
  }

  action step = any {
    readerLockAndSnapshotSafe,
    readerFinishWait,
    setterBeginUpdate,
    setterCommitAndUnlock,
    readtableCopySafe,
  }

  val inv_no_port_timeout_race: bool =
    not(portTimeoutRaceFault) and not(portTimeoutTornReadFault) and
    (readerWaiting implies (readerSnapVal == readerSnapGen))

  val inv_readtable_source_immutable: bool =
    not(readtableSourceMutatedFault) and (srcRtChartableGen == 1)

  val invAll: bool = inv_no_port_timeout_race and inv_readtable_source_immutable

  run positiveSafePortAndReadtableTest =
    init
      .then(setterBeginUpdate)
      .then(setterCommitAndUnlock)
      .then(readerLockAndSnapshotSafe)
      .then(readtableCopySafe)
      .then(readerFinishWait)
      .expect(invAll)

  run mutantUnlockBeforeReadRefutesTest =
    init
      .then(setterBeginUpdate)
      .then(badReaderUnlockBeforeRead)
      .expect(not(inv_no_port_timeout_race))

  run mutantReadtableMutatesSourceRefutesTest =
    init
      .then(badReadtableCopyMutatesSource)
      .expect(not(inv_readtable_source_immutable))
}
