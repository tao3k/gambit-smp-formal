// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSystemsExtensions.lean)

module fiber_io_split_refcount_ext {
  import fiber_io_split_refcount.* from "./fiber_io_split_refcount"

  action stepNeg_double_os_close = any { step, buggy_double_os_close }
  action stepNeg_premature_os_close = any { step, buggy_premature_os_close_on_half_drop }

  action buggy_double_os_close: bool = all {
    (osCloseCount == 1),
    osCloseCount' = (osCloseCount + 1),
    refs' = refs, rdClosed' = rdClosed, wrClosed' = wrClosed, rdPhase' = rdPhase, wrPhase' = wrPhase, fdClosed' = fdClosed,
    osFdOwner' = osFdOwner, osShutMask' = osShutMask, staleOpHit' = staleOpHit,
  }

  action buggy_premature_os_close_on_half_drop: bool = all {
    (rdClosed == 1),
    (wrClosed == 0),
    fdClosed' = 1,
    osCloseCount' = (osCloseCount + 1),
    refs' = refs, rdClosed' = rdClosed, wrClosed' = wrClosed, rdPhase' = rdPhase, wrPhase' = wrPhase, osFdOwner' = osFdOwner,
    osShutMask' = osShutMask, staleOpHit' = staleOpHit,
  }

  run safeSplitHalfCloseThenOsCloseTest =
    init
      .then(rdCloseCas)
      .then(rdShutdown)
      .then(rdDropRef)
      .then(wrCloseCas)
      .then(wrShutdown)
      .then(wrDropRef)
      .expect((allInv and (osCloseCount == 1)))

  run redTeamDoubleOsCloseKilledTest =
    init
      .then(rdCloseCas)
      .then(rdShutdown)
      .then(rdDropRef)
      .then(wrCloseCas)
      .then(wrShutdown)
      .then(wrDropRef)
      .then(buggy_double_os_close)
      .expect(not(allInv))

  run redTeamPrematureOsCloseKilledTest =
    init
      .then(rdCloseCas)
      .then(buggy_premature_os_close_on_half_drop)
      .expect(not(allInv))
}
