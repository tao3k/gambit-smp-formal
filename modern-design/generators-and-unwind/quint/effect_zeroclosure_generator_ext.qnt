// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintConcurrencyExtensions.lean)

module effect_zeroclosure_generator_ext {
  import effect_zeroclosure_generator.* from "./effect_zeroclosure_generator"

  action stepNeg_mutate_frozen_pframe = any { step, buggy_mutate_frozen_pframe }
  action stepNeg_double_linear_ec_resume = any { step, buggy_double_linear_ec_resume }

  action buggy_mutate_frozen_pframe: bool = all {
    pframeFrozen,
    pframeMutatedWhileFrozenFault' = true,
    ecState' = ecState, ecResumedCount' = ecResumedCount, ecEscapedRetained' = ecEscapedRetained, ecCorruptReuseFault' = ecCorruptReuseFault, genState' = genState, genActiveThreads' = genActiveThreads,
    genDoubleResumeFault' = genDoubleResumeFault, pframeFrozen' = pframeFrozen, curDenv' = curDenv, targetDenv' = targetDenv, dynamicWindSkippedFault' = dynamicWindSkippedFault, satbActive' = satbActive,
    satbUnshadedResumeFault' = satbUnshadedResumeFault,
  }

  action buggy_double_linear_ec_resume: bool = all {
    (ecState == 1),
    ecResumedCount' = (ecResumedCount + 1),
    ecState' = ecState, ecEscapedRetained' = ecEscapedRetained, ecCorruptReuseFault' = ecCorruptReuseFault, genState' = genState, genActiveThreads' = genActiveThreads, genDoubleResumeFault' = genDoubleResumeFault,
    pframeFrozen' = pframeFrozen, pframeMutatedWhileFrozenFault' = pframeMutatedWhileFrozenFault, curDenv' = curDenv, targetDenv' = targetDenv, dynamicWindSkippedFault' = dynamicWindSkippedFault, satbActive' = satbActive,
    satbUnshadedResumeFault' = satbUnshadedResumeFault,
  }

  run linearEcAndGeneratorCycleTest =
    init
      .then(ecLinearResume(0))
      .then(ecConsumedReject(1))
      .then(genStart(0))
      .then(genYield)
      .then(genResume(1))
      .then(genFinish)
      .expect((allInvariants and ((ecResumedCount == 1) and (genState == 3))))

  run redTeamMutateFrozenPframeKilledTest =
    init
      .then(ecPromoteMultishot(0))
      .then(buggy_mutate_frozen_pframe)
      .expect(not(allInvariants))

  run redTeamDoubleLinearResumeKilledTest =
    init
      .then(ecLinearResume(0))
      .then(buggy_double_linear_ec_resume)
      .expect(not(allInvariants))
}
