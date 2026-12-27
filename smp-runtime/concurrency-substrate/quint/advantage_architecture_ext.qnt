// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSystemsExtensions.lean)

module advantage_architecture_ext {
  import advantage_architecture.* from "./advantage_architecture"

  action stepNeg_resume_before_gc_epoch_reload = any { step, buggy_resume_before_gc_epoch_reload }
  action stepNeg_unremembered_mature_to_young_store = any { step, buggy_unremembered_mature_to_young_store }

  action buggy_resume_before_gc_epoch_reload: bool = all {
    s.roots,
    not(s.gc),
    s' = { ...s, epoch: (s.epoch + 1), running: true },
  }

  action buggy_unremembered_mature_to_young_store: bool = all {
    s.mature,
    not(s.remembered),
    not(s.reserved),
    s' = { ...s, edge: true },
  }

  run safeRememberedWriteCollectReloadResumeTest =
    init
      .then(materializeRoots)
      .then(capture)
      .then(matureFrame)
      .then(reserveBarrier)
      .then(storeYoung)
      .then(closeMembership)
      .then(freeze(0))
      .then(freeze(1))
      .then(beginMinor)
      .then(scan)
      .then(scan)
      .then(finishMinor)
      .then(reload)
      .then(resume)
      .expect((invSafe and s.running))

  run redTeamResumeBeforeReloadKilledTest =
    init
      .then(materializeRoots)
      .then(capture)
      .then(buggy_resume_before_gc_epoch_reload)
      .expect(not(invSafe))

  run redTeamUnrememberedStoreKilledTest =
    init
      .then(materializeRoots)
      .then(capture)
      .then(matureFrame)
      .then(buggy_unremembered_mature_to_young_store)
      .expect(not(invSafe))
}
