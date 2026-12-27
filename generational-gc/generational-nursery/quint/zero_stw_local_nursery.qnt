module zero_stw_local_nursery {
  // Paper-Backed Formal Model for NO-GLOBAL-STW Per-Core Local Nursery Collection:
  //   Grounded in DLG (POPL '93) & Marlow-Peyton Jones (ISMM '11) & Feeley (FPCA '93).
  //
  // Verifies:
  //   1. Escape-on-publish soundness: local nursery collection NEVER runs after any
  //      off-nursery write barrier, global write (___SET_GLO), continuation capture,
  //      still/rc allocation, or section spill -> zero cross-core/mature dangling refs.
  //   2. True NO-GLOBAL-STW execution on pure thread-local young allocation churn.
  //   3. Adaptive promotion on high survival (>25%) avoids repeated local copying.
  //   4. Allocation-paced SATB anti-starvation: local recycled words feed
  //      minorYoungSinceMajor so dropped mature bursts are STILL reclaimed!

  pure val HALF_WORDS = 64
  pure val ADAPTIVE_ESC_WORDS = 16 // 25% of local half
  pure val PACING_THRESH = 128     // mature burst pacing budget (2 local cycles)

  type State = {
    localYoungEscaped: bool,
    hasExternalRefToLocal: bool,
    hasUncopiedStackBelowBreak: bool,
    prevMsections: int,
    youngStills: int,
    localUsed: int,
    localGcCount: int,
    globalStwCount: int,
    deadBurstPending: bool,
    minorYoungSinceMajor: int,
    majorTriggered: bool,
    danglingRefBug: bool,
    procDataRaceBug: bool,
    unnecessaryGlobalStwBug: bool,
    steps: int
  }

  var s: State

  action init = {
    s' = {
      localYoungEscaped: false,
      hasExternalRefToLocal: false,
      hasUncopiedStackBelowBreak: false,
      prevMsections: 0,
      youngStills: 0,
      localUsed: 0,
      localGcCount: 0,
      globalStwCount: 0,
      deadBurstPending: true,
      minorYoungSinceMajor: 0,
      majorTriggered: false,
      danglingRefBug: false,
      procDataRaceBug: false,
      unnecessaryGlobalStwBug: false,
      steps: 0
    }
  }

  // Allocate short-lived young objects into private local nursery
  action allocLocal(w: int): bool = all {
    Set(16, 32).contains(w),
    s.localUsed < HALF_WORDS,
    s.steps < 18,
    s' = {
      ...s,
      localUsed: if (s.localUsed + w > HALF_WORDS) HALF_WORDS else s.localUsed + w,
      steps: s.steps + 1
    }
  }

  // Publish a local young object outside local_sec (off-nursery WB, ___SET_GLO,
  // ___GLOBALVARSET, ___CURRENTTHREADSET, cont capture, still/rc allocation)
  action publishEscape = all {
    s.localUsed > 0,
    not(s.hasExternalRefToLocal),
    s.steps < 18,
    s' = {
      ...s,
      localYoungEscaped: true,
      hasExternalRefToLocal: true,
      steps: s.steps + 1
    }
  }

  // Push a break frame leaving uncopied raw stack frames below stack_break (___THREAD_SAVE)
  action pushRawStackBreak = all {
    s.localUsed > 0,
    not(s.hasUncopiedStackBelowBreak),
    s.steps < 18,
    s' = {
      ...s,
      localYoungEscaped: true,
      hasUncopiedStackBelowBreak: true,
      steps: s.steps + 1
    }
  }

  action escapeEvent = any {
    publishEscape,
    pushRawStackBreak
  }

  // Safe NO-GLOBAL-STW local nursery collection (inside ___garbage_collect BEFORE on_all_processors!)
  action safeLocalNurseryCollect(surv: int): bool = {
    val reclaimed = if (s.localUsed > surv) s.localUsed - surv else 0
    val nextPacing = s.minorYoungSinceMajor + reclaimed
    val highSurv = surv > ADAPTIVE_ESC_WORDS
    all {
      s.localUsed >= HALF_WORDS,
      not(s.localYoungEscaped),
      not(s.hasUncopiedStackBelowBreak),
      s.prevMsections == 0,
      s.youngStills == 0,
      not(s.deadBurstPending and not(s.majorTriggered) and s.minorYoungSinceMajor >= PACING_THRESH),
      Set(0, 4, 24).contains(surv),
      s.steps < 18,
      s' = {
        ...s,
        localUsed: surv,
        localYoungEscaped: highSurv, // adaptive >25% survival -> promote next cycle
        localGcCount: s.localGcCount + 1,
        minorYoungSinceMajor: nextPacing,
        danglingRefBug: s.danglingRefBug or s.hasExternalRefToLocal or s.hasUncopiedStackBelowBreak,
        steps: s.steps + 1
      }
    }
  }

  // Global STW Minor GC fallback (when escaped, spilled, still allocated, or Major pacing due!)
  action safeGlobalMinorGc = {
    val pacingDue = s.deadBurstPending and not(s.majorTriggered) and s.minorYoungSinceMajor >= PACING_THRESH
    all {
      s.localYoungEscaped or s.hasUncopiedStackBelowBreak or s.prevMsections > 0 or s.youngStills > 0 or pacingDue,
      s.steps < 18,
      s' = {
        ...s,
        localYoungEscaped: false, // reset on fresh empty young section!
        hasExternalRefToLocal: false,
        hasUncopiedStackBelowBreak: false,
        prevMsections: 0,
        youngStills: 0,
        localUsed: 0,
        globalStwCount: s.globalStwCount + 1,
        majorTriggered: s.majorTriggered or pacingDue,
        minorYoungSinceMajor: if (pacingDue) 0 else s.minorYoungSinceMajor,
        steps: s.steps + 1
      }
    }
  }

  action stepSafe = any {
    nondet w = oneOf(Set(16, 32))
    allocLocal(w),
    escapeEvent,
    nondet surv = oneOf(Set(0, 4, 24))
    safeLocalNurseryCollect(surv),
    safeGlobalMinorGc
  }

  // === MUTANT 1: Runs local GC even after write-barrier/global escape ===
  action mutLocalGcAfterEscape = all {
    s.hasExternalRefToLocal,
    s.steps < 18,
    s' = {
      ...s,
      localUsed: 0,
      danglingRefBug: true, // BUG: moved local object without updating external mature/global pointer!
      steps: s.steps + 1
    }
  }
  action stepMutLocalGcAfterEscape = any { mutLocalGcAfterEscape, stepSafe }

  // === MUTANT 2: Local GC never feeds minorYoungSinceMajor -> starves dead burst Major GC! ===
  action mutLocalGcStarvesPacing = all {
    s.localUsed >= HALF_WORDS,
    not(s.localYoungEscaped),
    s.deadBurstPending,
    not(s.majorTriggered),
    s.steps < 18,
    s' = {
      ...s,
      localUsed: 0,
      localGcCount: s.localGcCount + 1,
      // BUG: advances pacing counter past 2 * PACING_THRESH without yielding to global Major cut!
      minorYoungSinceMajor: s.minorYoungSinceMajor + HALF_WORDS,
      steps: s.steps + 1
    }
  }
  action stepMutLocalGcStarvesPacing = any { mutLocalGcStarvesPacing, stepSafe }

  // === MUTANT 3: Always forces global STW on unescaped local churn ===
  action mutGlobalStwOnLocalChurn = all {
    s.localUsed >= HALF_WORDS,
    not(s.localYoungEscaped),
    s.prevMsections == 0,
    s.youngStills == 0,
    s.minorYoungSinceMajor < PACING_THRESH,
    s.steps < 18,
    s' = {
      ...s,
      localUsed: 0,
      globalStwCount: s.globalStwCount + 1,
      unnecessaryGlobalStwBug: true,
      steps: s.steps + 1
    }
  }
  action stepMutGlobalStwOnLocalChurn = any { mutGlobalStwOnLocalChurn, stepSafe }

  // === MUTANT 4: ___GLOBALVARSET / ___CURRENTTHREADSET forgets to set localYoungEscaped ===
  action mutGlobalVarSetSkipsEscape = all {
    s.localUsed > 0,
    not(s.localYoungEscaped),
    s.steps < 18,
    s' = {
      ...s,
      hasExternalRefToLocal: true,
      steps: s.steps + 1
    }
  }
  action stepMutGlobalVarSetSkipsEscape = any { mutGlobalVarSetSkipsEscape, stepSafe }

  // === MUTANT 5: Local GC ignores uncopied raw stack-pointer break frame below stack_break ===
  action mutLocalGcSkipsRawStackBreak = all {
    s.localUsed >= HALF_WORDS,
    s.hasUncopiedStackBelowBreak,
    s.steps < 18,
    s' = {
      ...s,
      localUsed: 0,
      danglingRefBug: true,
      steps: s.steps + 1
    }
  }
  action stepMutLocalGcSkipsRawStackBreak = any { mutLocalGcSkipsRawStackBreak, stepSafe }

  // === MUTANT 6: Local GC scans ___PROCESSOR_SCMOBJ without STW/lock while sibling mutates ===
  action mutLocalGcRacesProcessorScmobj = all {
    s.localUsed >= HALF_WORDS,
    not(s.localYoungEscaped),
    s.steps < 18,
    s' = {
      ...s,
      localUsed: 0,
      procDataRaceBug: true,
      steps: s.steps + 1
    }
  }
  action stepMutLocalGcRacesProcessorScmobj = any { mutLocalGcRacesProcessorScmobj, stepSafe }

  // === INVARIANTS ===
  val invLocalGcZeroCrossCoreDangling: bool =
    not(s.danglingRefBug) and
    (s.hasExternalRefToLocal implies s.localYoungEscaped) and
    (s.hasUncopiedStackBelowBreak implies s.localYoungEscaped)

  val invLocalGcZeroProcessorDataRace: bool =
    not(s.procDataRaceBug)

  val invLocalRecycleDoesNotStarveMajorPacing: bool =
    not(s.deadBurstPending and not(s.majorTriggered) and
        s.minorYoungSinceMajor >= PACING_THRESH + HALF_WORDS)

  val invZeroGlobalStwOnUnescapedChurn: bool =
    not(s.unnecessaryGlobalStwBug)

  val invAll: bool = and {
    invLocalGcZeroCrossCoreDangling,
    invLocalGcZeroProcessorDataRace,
    invLocalRecycleDoesNotStarveMajorPacing,
    invZeroGlobalStwOnUnescapedChurn
  }

  action step = stepSafe
}
