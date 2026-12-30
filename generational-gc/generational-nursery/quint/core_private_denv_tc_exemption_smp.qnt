// -*- mode: Bluespec; -*-
// Adversarial Red-Team Quint Specification for Arch Opt #4:
// Core-Private ___CURRENTTHREAD denv/cache1..3 + Pinned SRFI-226 control-state
// (local_private_tc_, win_slots, mark_slots) Zero-STW Local Nursery Exemption,
// Thread-Switch Safety, Detach/Recycle Guard, and Async IM_SYNC1 Major Mark Safety.

module core_private_denv_tc_exemption_smp {
  var localYoungEscaped: bool
  var privDirty: bool
  var privCardDirty: bool
  var tcPinned: int          // 0 = none, 1 = tc1, 2 = tc2
  var curTc: int             // 0 = #f/detached, 1 = tc1, 2 = tc2
  var curThreadSwitched: bool
  var majorMarkActive: bool
  var privDenvInOld: bool
  var privTcInOld: bool
  var flipCount: int

  // Bug latches
  var majorRaceBug: bool
  var detachedTcRaceBug: bool
  var danglingPrivRootBug: bool
  var missingCardDirtyBug: bool
  var steps: int

  action init = all {
    localYoungEscaped' = false,
    privDirty' = false,
    privCardDirty' = false,
    tcPinned' = 0,
    curTc' = 1,
    curThreadSwitched' = false,
    majorMarkActive' = false,
    privDenvInOld' = false,
    privTcInOld' = false,
    flipCount' = 0,
    majorRaceBug' = false,
    detachedTcRaceBug' = false,
    danglingPrivRootBug' = false,
    missingCardDirtyBug' = false,
    steps' = 0,
  }

  // SAFE: Store local-young pointer into cur->denv / cache1..3.
  action safeWritePrivDenv = all {
    steps < 16,
    if (not(majorMarkActive)) {
      all {
        privDirty' = true,
        privCardDirty' = true,
        privDenvInOld' = true,
        localYoungEscaped' = localYoungEscaped,
      }
    } else {
      all {
        privDirty' = privDirty,
        privCardDirty' = true,
        privDenvInOld' = true,
        localYoungEscaped' = true,
      }
    },
    tcPinned' = tcPinned, curTc' = curTc, curThreadSwitched' = curThreadSwitched,
    majorMarkActive' = majorMarkActive, privTcInOld' = privTcInOld, flipCount' = flipCount,
    majorRaceBug' = majorRaceBug, detachedTcRaceBug' = detachedTcRaceBug,
    danglingPrivRootBug' = danglingPrivRootBug, missingCardDirtyBug' = missingCardDirtyBug,
    steps' = steps + 1,
  }

  // SAFE: Store local-young pointer into cur->control_state / win_slots / mark_slots.
  action safeWritePrivTc = all {
    steps < 16,
    curTc > 0,
    if (not(majorMarkActive) and (tcPinned == 0 or tcPinned == curTc)) {
      all {
        tcPinned' = curTc,
        privDirty' = true,
        privCardDirty' = true,
        privTcInOld' = true,
        localYoungEscaped' = localYoungEscaped,
      }
    } else {
      all {
        tcPinned' = tcPinned,
        privDirty' = privDirty,
        privCardDirty' = true,
        privTcInOld' = true,
        localYoungEscaped' = true,
      }
    },
    curTc' = curTc, curThreadSwitched' = curThreadSwitched, majorMarkActive' = majorMarkActive,
    privDenvInOld' = privDenvInOld, flipCount' = flipCount,
    majorRaceBug' = majorRaceBug, detachedTcRaceBug' = detachedTcRaceBug,
    danglingPrivRootBug' = danglingPrivRootBug, missingCardDirtyBug' = missingCardDirtyBug,
    steps' = steps + 1,
  }

  // Swap cur->control_state (call-in-initial-continuation) or clear to 0 (detach/terminate).
  action swapOrDetachTc(nextTc: int): bool = all {
    steps < 16,
    curTc' = nextTc,
    localYoungEscaped' = localYoungEscaped, privDirty' = privDirty, privCardDirty' = privCardDirty,
    tcPinned' = tcPinned, curThreadSwitched' = curThreadSwitched, majorMarkActive' = majorMarkActive,
    privDenvInOld' = privDenvInOld, privTcInOld' = privTcInOld, flipCount' = flipCount,
    majorRaceBug' = majorRaceBug, detachedTcRaceBug' = detachedTcRaceBug,
    danglingPrivRootBug' = danglingPrivRootBug, missingCardDirtyBug' = missingCardDirtyBug,
    steps' = steps + 1,
  }

  // SAFE: Thread switch (___THREAD_SAVE / ___CURRENTTHREADSET) forces localYoungEscaped = true.
  action safeThreadSwitch = all {
    steps < 16,
    curThreadSwitched' = true,
    localYoungEscaped' = true,
    privDirty' = privDirty, privCardDirty' = privCardDirty, tcPinned' = tcPinned, curTc' = curTc,
    majorMarkActive' = majorMarkActive, privDenvInOld' = privDenvInOld, privTcInOld' = privTcInOld,
    flipCount' = flipCount, majorRaceBug' = majorRaceBug, detachedTcRaceBug' = detachedTcRaceBug,
    danglingPrivRootBug' = danglingPrivRootBug, missingCardDirtyBug' = missingCardDirtyBug,
    steps' = steps + 1,
  }

  // SAFE: Async IM_SYNC1 arms Major Mark and escapes if privDirty.
  action safeImSync1ArmMajor = all {
    steps < 16,
    not(majorMarkActive),
    majorMarkActive' = true,
    localYoungEscaped' = (localYoungEscaped or privDirty),
    privDirty' = privDirty, privCardDirty' = privCardDirty, tcPinned' = tcPinned, curTc' = curTc,
    curThreadSwitched' = curThreadSwitched, privDenvInOld' = privDenvInOld,
    privTcInOld' = privTcInOld, flipCount' = flipCount,
    majorRaceBug' = majorRaceBug, detachedTcRaceBug' = detachedTcRaceBug,
    danglingPrivRootBug' = danglingPrivRootBug, missingCardDirtyBug' = missingCardDirtyBug,
    steps' = steps + 1,
  }

  // SAFE: Zero-STW local nursery flip checks majorMarkActive and tcPinned == curTc,
  // and scans cur->denv + pinned tc/win_slots/mark_slots.
  action safeLocalFlip = all {
    steps < 16,
    not(localYoungEscaped),
    not(privDirty and majorMarkActive),
    (tcPinned == 0 or tcPinned == curTc),
    flipCount' = flipCount + 1,
    privDenvInOld' = false,
    privTcInOld' = false,
    majorRaceBug' = (majorRaceBug or (privDirty and majorMarkActive)),
    detachedTcRaceBug' = (detachedTcRaceBug or (tcPinned != 0 and tcPinned != curTc)),
    localYoungEscaped' = localYoungEscaped, privDirty' = privDirty, privCardDirty' = privCardDirty,
    tcPinned' = tcPinned, curTc' = curTc, curThreadSwitched' = curThreadSwitched,
    majorMarkActive' = majorMarkActive, danglingPrivRootBug' = danglingPrivRootBug,
    missingCardDirtyBug' = missingCardDirtyBug, steps' = steps + 1,
  }

  action stepSafe = any {
    safeWritePrivDenv,
    safeWritePrivTc,
    nondet nextTc = oneOf(Set(0, 1, 2))
    swapOrDetachTc(nextTc),
    safeThreadSwitch,
    safeImSync1ArmMajor,
    safeLocalFlip,
  }

  // === ADVERSARIAL MUTANTS ===

  // MUTANT 1: IM_SYNC1 fails to escape privDirty AND flip skips majorMarkActive check.
  action mutImSync1NoEscape = all {
    steps < 16,
    not(majorMarkActive),
    majorMarkActive' = true,
    localYoungEscaped' = localYoungEscaped, // BUG!
    privDirty' = privDirty, privCardDirty' = privCardDirty, tcPinned' = tcPinned, curTc' = curTc,
    curThreadSwitched' = curThreadSwitched, privDenvInOld' = privDenvInOld,
    privTcInOld' = privTcInOld, flipCount' = flipCount,
    majorRaceBug' = (majorRaceBug or (privDirty and not(localYoungEscaped))),
    detachedTcRaceBug' = detachedTcRaceBug, danglingPrivRootBug' = danglingPrivRootBug,
    missingCardDirtyBug' = missingCardDirtyBug, steps' = steps + 1,
  }

  // MUTANT 2: Flip touches tcPinned even after curTc was detached/swapped.
  action mutFlipSkipTcDetachCheck = all {
    steps < 16,
    not(localYoungEscaped),
    tcPinned != 0,
    tcPinned != curTc,
    detachedTcRaceBug' = true,
    flipCount' = flipCount + 1,
    localYoungEscaped' = localYoungEscaped, privDirty' = privDirty, privCardDirty' = privCardDirty,
    tcPinned' = tcPinned, curTc' = curTc, curThreadSwitched' = curThreadSwitched,
    majorMarkActive' = majorMarkActive, privDenvInOld' = privDenvInOld, privTcInOld' = privTcInOld,
    majorRaceBug' = majorRaceBug, danglingPrivRootBug' = danglingPrivRootBug,
    missingCardDirtyBug' = missingCardDirtyBug, steps' = steps + 1,
  }

  // MUTANT 3: Flip forgets to scan cur->denv / tc roots -> dangling pointer in old half!
  action mutFlipSkipPrivRootScan = all {
    steps < 16,
    not(localYoungEscaped),
    (privDenvInOld or privTcInOld),
    danglingPrivRootBug' = true,
    flipCount' = flipCount + 1,
    localYoungEscaped' = localYoungEscaped, privDirty' = privDirty, privCardDirty' = privCardDirty,
    tcPinned' = tcPinned, curTc' = curTc, curThreadSwitched' = curThreadSwitched,
    majorMarkActive' = majorMarkActive, privDenvInOld' = privDenvInOld, privTcInOld' = privTcInOld,
    majorRaceBug' = majorRaceBug, detachedTcRaceBug' = detachedTcRaceBug,
    missingCardDirtyBug' = missingCardDirtyBug, steps' = steps + 1,
  }

  // MUTANT 4: Exempted private write skips dirtying mature card!
  action mutWritePrivSkipCardDirty = all {
    steps < 16,
    not(majorMarkActive),
    privDirty' = true,
    privCardDirty' = privCardDirty, // BUG!
    privDenvInOld' = true,
    missingCardDirtyBug' = (missingCardDirtyBug or not(privCardDirty)),
    localYoungEscaped' = localYoungEscaped, tcPinned' = tcPinned, curTc' = curTc,
    curThreadSwitched' = curThreadSwitched, majorMarkActive' = majorMarkActive,
    privTcInOld' = privTcInOld, flipCount' = flipCount, majorRaceBug' = majorRaceBug,
    detachedTcRaceBug' = detachedTcRaceBug, danglingPrivRootBug' = danglingPrivRootBug,
    steps' = steps + 1,
  }

  action stepMutImSync1 = any { mutImSync1NoEscape, stepSafe }
  action stepMutTcDetach = any { mutFlipSkipTcDetachCheck, stepSafe }
  action stepMutRootScan = any { mutFlipSkipPrivRootScan, stepSafe }
  action stepMutCardDirty = any { mutWritePrivSkipCardDirty, stepSafe }

  val invAllSafe = and {
    not(majorRaceBug),
    not(detachedTcRaceBug),
    not(danglingPrivRootBug),
    not(missingCardDirtyBug),
    curThreadSwitched implies localYoungEscaped,
    privDirty implies privCardDirty,
    (privDirty and majorMarkActive) implies localYoungEscaped,
  }
}
