// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintMemoryExtensions.lean)

module pin_roster_lifecycle_ext {
  import pin_roster_lifecycle.* from "./pin_roster_lifecycle"

  action stepNeg_clear_pin_during_access = any { step, buggy_clear_pin_during_access }
  action stepNeg_retire_while_pinned = any { step, buggy_retire_while_pinned }

  action buggy_clear_pin_during_access: bool = all {
    s.access,
    s' = { ...s, pin: false },
  }

  action buggy_retire_while_pinned: bool = all {
    s.pin,
    s' = { ...s, retired: true },
  }

  run safeRegisterPinAccessRetireTest =
    init
      .then(register)
      .then(loadHandle)
      .then(publishPin)
      .then(beginAccess)
      .then(finishAccess)
      .then(clearPin)
      .then(close)
      .then(requestExit)
      .then(confirmStop)
      .then(joinSuccess)
      .then(withdraw)
      .then(retire)
      .expect((invSafe and s.retired))

  run redTeamClearPinDuringAccessKilledTest =
    init
      .then(register)
      .then(loadHandle)
      .then(publishPin)
      .then(beginAccess)
      .then(buggy_clear_pin_during_access)
      .expect(not(invSafe))

  run redTeamRetireWhilePinnedKilledTest =
    init
      .then(register)
      .then(loadHandle)
      .then(publishPin)
      .then(buggy_retire_while_pinned)
      .expect(not(invSafe))
}
