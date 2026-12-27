// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintMemoryExtensions.lean)

module asymmetric_handshake_safepoint_ext {
  import asymmetric_handshake_safepoint.* from "./asymmetric_handshake_safepoint"

  action stepNeg_ack_future_epoch = any { step, buggy_ack_future_epoch }
  action stepNeg_mutator_resume_during_coord_scan = any { step, buggy_mutator_resume_during_coord_scan }

  action buggy_ack_future_epoch: bool = all {
    ackEpoch' = ackEpoch.set(1, (reqEpoch + 1)),
    pState' = pState, reqEpoch' = reqEpoch, coordScanning' = coordScanning,
  }

  action buggy_mutator_resume_during_coord_scan: bool = all {
    coordScanning.get(1),
    pState' = pState.set(1, "RUNNING"),
    reqEpoch' = reqEpoch, ackEpoch' = ackEpoch, coordScanning' = coordScanning,
  }

  run safeFfiCoordScanAndExitTest =
    init
      .then(startEpoch)
      .then(enterFFI(1))
      .then(coordBeginFFIScan(1))
      .then(coordEndFFIScan(1))
      .then(exitFFI(1))
      .expect(inv_all)

  run redTeamAckFutureEpochKilledTest =
    init
      .then(buggy_ack_future_epoch)
      .expect(not(inv_all))

  run redTeamResumeDuringCoordScanKilledTest =
    init
      .then(startEpoch)
      .then(enterFFI(1))
      .then(coordBeginFFIScan(1))
      .then(buggy_mutator_resume_during_coord_scan)
      .expect(not(inv_all))
}
