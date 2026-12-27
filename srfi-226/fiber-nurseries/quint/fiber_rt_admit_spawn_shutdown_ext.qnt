// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSystemsExtensions.lean)

module fiber_rt_admit_spawn_shutdown_ext {
  import fiber_rt_admit_spawn_shutdown_smp.* from "./fiber_rt_admit_spawn_shutdown_smp"

  action stepNeg_stop_with_orphan_task = any { step, buggy_stop_with_orphan_task }
  action stepNeg_admit_after_shutdown_drain = any { step, buggy_admit_after_shutdown_drain }

  action buggy_stop_with_orphan_task: bool = all {
    (extSpawned > completed),
    shutdownPhase' = 3,
    rtClosed' = rtClosed, inFlightAdmits' = inFlightAdmits, extSpawned' = extSpawned, completed' = completed, taskA' = taskA, taskB' = taskB,
    callerAReturned' = callerAReturned, chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed, chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  action buggy_admit_after_shutdown_drain: bool = all {
    (shutdownPhase >= 2),
    inFlightAdmits' = (inFlightAdmits + 1),
    rtClosed' = rtClosed, extSpawned' = extSpawned, completed' = completed, shutdownPhase' = shutdownPhase, taskA' = taskA, taskB' = taskB,
    callerAReturned' = callerAReturned, chunk0Installed' = chunk0Installed, chunk5Installed' = chunk5Installed, chunk0SlotCount' = chunk0SlotCount, chunk5SlotCount' = chunk5SlotCount,
  }

  run safeSpawnCompleteDrainShutdownTest =
    init
      .then(taskAAdmit)
      .then(taskAEnqueueAndReleaseAdmit)
      .then(shutdownCloseAdmission)
      .then(shutdownWaitAdmitsDrained)
      .then(taskAComplete)
      .then(shutdownDrainTasksAndStop)
      .expect((allInv and (shutdownPhase == 3)))

  run redTeamStopWithOrphanTaskKilledTest =
    init
      .then(taskAAdmit)
      .then(taskAEnqueueAndReleaseAdmit)
      .then(buggy_stop_with_orphan_task)
      .expect(not(allInv))

  run redTeamAdmitAfterDrainKilledTest =
    init
      .then(shutdownCloseAdmission)
      .then(shutdownWaitAdmitsDrained)
      .then(buggy_admit_after_shutdown_drain)
      .expect(not(allInv))
}
