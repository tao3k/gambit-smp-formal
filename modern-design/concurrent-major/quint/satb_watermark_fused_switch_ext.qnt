// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintMemoryExtensions.lean)

module satb_watermark_fused_switch_ext {
  import satb_watermark_fused_direct_switch_smp.* from "./satb_watermark_fused_direct_switch_smp"

  action stepNeg_push_young_stack_into_satb = any { step, buggy_push_young_stack_into_satb }
  action stepNeg_remark_drop_unshaded_mature = any { step, buggy_remark_drop_unshaded_mature }

  action buggy_push_young_stack_into_satb: bool = all {
    satbActive,
    faultYoungDeref' = true,
    satbActive' = satbActive, satbBufYoung' = satbBufYoung, satbBufMature' = satbBufMature, shadedMature' = shadedMature, liveAtInitMark' = liveAtInitMark, conts' = conts,
    fks' = fks, rxFastFk' = rxFastFk, ctxLifoFk' = ctxLifoFk, dqFks' = dqFks, faultDanglingFk' = faultDanglingFk, faultLostWakeup' = faultLostWakeup,
    faultLostMature' = faultLostMature,
  }

  action buggy_remark_drop_unshaded_mature: bool = all {
    satbActive,
    satbActive' = false,
    faultLostMature' = true,
    satbBufYoung' = satbBufYoung, satbBufMature' = satbBufMature, shadedMature' = shadedMature, liveAtInitMark' = liveAtInitMark, conts' = conts, fks' = fks,
    rxFastFk' = rxFastFk, ctxLifoFk' = ctxLifoFk, dqFks' = dqFks, faultDanglingFk' = faultDanglingFk, faultLostWakeup' = faultLostWakeup, faultYoungDeref' = faultYoungDeref,
  }

  run safeSatbCycleDrainAndRemarkTest =
    init
      .then(startSatbMajor)
      .then(concurrentSatbDrain)
      .then(stwRemarkFinish)
      .expect((invAll and not(satbActive)))

  run redTeamYoungStackInSatbKilledTest =
    init
      .then(startSatbMajor)
      .then(buggy_push_young_stack_into_satb)
      .expect(not(invAll))

  run redTeamDropUnshadedMatureKilledTest =
    init
      .then(startSatbMajor)
      .then(buggy_remark_drop_unshaded_mature)
      .expect(not(invAll))
}
