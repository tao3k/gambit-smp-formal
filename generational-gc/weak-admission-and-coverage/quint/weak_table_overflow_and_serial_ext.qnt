// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSrfi226AndWeakExtensions.lean)

module weak_table_overflow_and_serial_ext {
  import weak_table_overflow_and_serial_smp.* from "./weak_table_overflow_and_serial"

  action stepNeg_false_overwrite_serial = any { step, buggy_false_overwrite_serial }

  action buggy_false_overwrite_serial: bool = all {
    not(st.falseOverwritten),
    st' = { ...st, falseOverwritten: true },
  }

  run nominalOverflowGcAndSerialLifecycleTest =
    init
      .then(gcStartMinorOverflow)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcEnterCleanup)
      .then(gcCleanupStep)
      .then(gcCleanupStep)
      .then(gcCleanupStep)
      .then(gcCleanupStep)
      .then(gcCleanupStep)
      .then(gcCleanupStep)
      .then(serialStart(1, 2))
      .then(serialAcquireLock(1))
      .then(serialCheckAndDraft(1))
      .then(serialCheckAndDraft(1))
      .then(serialWriteFirstTable(1))
      .then(serialStwGcSync(1))
      .then(serialWriteSecondTableOk(1))
      .expect(invAll)

  run redTeamOverflowResetsCursorKilledTest =
    init
      .then(initBug_OverflowResetsLastScannedEnd)
      .then(gcStartMinorOverflow)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .expect(not(invAll))

  run redTeamClippedVectorCursorKilledTest =
    init
      .then(initBug_ClippedVectorSetsLastScannedEnd)
      .then(gcStartMinorOverflow)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcScanNextTableInCard)
      .then(gcFinishCard)
      .then(gcEnterCleanup)
      .expect(not(invAll))

  run redTeamSerialFalseOccupancyKilledTest =
    init
      .then(initBug_SerialFalseOccupancy)
      .then(serialStart(1, 2))
      .then(serialAcquireLock(1))
      .then(serialCheckAndDraft(1))
      .then(serialWriteFirstTable(1))
      .expect(not(invAll))

  run redTeamSerialOomLeaksLockKilledTest =
    init
      .then(initBug_SerialOomLeaksLock)
      .then(serialStart(1, 2))
      .then(serialAcquireLock(1))
      .then(serialCheckAndDraft(1))
      .then(serialCheckAndDraft(1))
      .then(serialWriteFirstTable(1))
      .then(serialStwGcSync(1))
      .then(serialWriteSecondTableOom(1))
      .expect(not(invAll))

  run redTeamSerialSpinBlocksStwGcKilledTest =
    init
      .then(initBug_SerialSpinBlocksStwGc)
      .then(serialStart(1, 2))
      .then(serialAcquireLock(1))
      .then(serialStart(2, 3))
      .then(serialCheckAndDraft(1))
      .then(serialCheckAndDraft(1))
      .then(serialWriteFirstTable(1))
      .then(serialStwGcSync(1))
      .expect(not(invAll))

  run redTeamUnsynchronizedSerialAssignKilledTest =
    init
      .then(initBug_UnsynchronizedSerialAssign)
      .then(serialStart(1, 2))
      .then(serialStart(2, 2))
      .then(serialCheckAndDraft(1))
      .then(serialCheckAndDraft(1))
      .then(serialCheckAndDraft(2))
      .then(serialWriteFirstTable(1))
      .then(serialStwGcSync(1))
      .then(serialWriteSecondTableOk(1))
      .then(serialWriteFirstTable(2))
      .then(serialStwGcSync(2))
      .then(serialWriteSecondTableOk(2))
      .expect(not(invAll))

  run redTeamFalseOverwriteKilledTest =
    init
      .then(buggy_false_overwrite_serial)
      .expect(not(invAll))
}
