// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSystemsExtensions.lean)

module frontier_continuation_smp_ext {
  import frontier_continuation_smp.* from "./frontier_continuation_smp"

  action stepNeg_disarm_watermark_without_shading = any { step, buggy_disarm_watermark_without_shading }
  action stepNeg_double_oneshot_claim = any { step, buggy_double_oneshot_claim }

  action buggy_disarm_watermark_without_shading: bool = all {
    (gcPhase == 1),
    watermarkArmed.get(0),
    not(frameShaded.get(0)),
    watermarkArmed' = watermarkArmed.set(0, false),
    contState' = contState, oneShotClaims' = oneShotClaims, cowResumes' = cowResumes, frameShaded' = frameShaded, gcPhase' = gcPhase, promptActive' = promptActive,
    barrierBetween' = barrierBetween, abortViolations' = abortViolations, satbMissedRoots' = satbMissedRoots,
  }

  action buggy_double_oneshot_claim: bool = all {
    (contState.get(0) == 1),
    oneShotClaims' = oneShotClaims.set(0, (oneShotClaims.get(0) + 1)),
    contState' = contState, cowResumes' = cowResumes, frameShaded' = frameShaded, watermarkArmed' = watermarkArmed, gcPhase' = gcPhase, promptActive' = promptActive,
    barrierBetween' = barrierBetween, abortViolations' = abortViolations, satbMissedRoots' = satbMissedRoots,
  }

  run safeSatbShadeAndOneShotClaimTest =
    init
      .then(startSatbMajor)
      .then(gcShadeContinuation(0))
      .then(gcShadeContinuation(1))
      .then(claimOneShot(0, 0))
      .then(finishSatbMajor)
      .expect((allInvariants and (oneShotClaims.get(0) == 1)))

  run redTeamUnshadedWatermarkDisarmKilledTest =
    init
      .then(startSatbMajor)
      .then(buggy_disarm_watermark_without_shading)
      .expect(not(allInvariants))

  run redTeamDoubleOneShotClaimKilledTest =
    init
      .then(claimOneShot(0, 0))
      .then(buggy_double_oneshot_claim)
      .expect(not(allInvariants))
}
