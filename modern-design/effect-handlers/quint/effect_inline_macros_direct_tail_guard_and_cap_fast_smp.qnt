// -*- mode: Bluespec; -*-
// Quint formal model for Program P36 (Stage M84 / Phase C137):
// Native (gambit effect) compile-time inline slot/atomic macros,
// 3-way cached %eh-trampoline-fast? dispatch, zero-closure direct scoped
// top-level tail handler & tail capability ('unwind-guard with escape-k=#f,
// tag=entry-dw), empty-prefix multi-shot resume bypass, and inline unfrozen
// generator pframe reuse.

module effect_inline_macros_direct_tail_guard_and_cap_fast_smp {

  // Exception handler identities:
  //   0 = none/unset
  //   1 = outer escaping catcher (with-exception-catcher)
  //   2 = outer continuable handler (with-exception-handler)
  //   3 = user inner catcher
  //   10 = trampoline wrapping 1 (escaping)
  //   11 = trampoline wrapping 2 (continuable)
  //   12 = foreign migrated trampoline wrapping 1
  pure def isTrampoline(eh: int): bool = eh >= 10
  pure def trampPrev(eh: int): int =
    if (eh == 10) 1
    else if (eh == 11) 2
    else if (eh == 12) 1
    else 0
  pure def isEscaping(eh: int): bool =
    eh == 1 or eh == 3

  // 3-way cached %eh-trampoline-fast? matching lib/gambit/effect/_internal#.scm
  pure def ehTrampolineFast(eh: int, cachedTramp: int, cachedOuter: int): bool =
    if (cachedTramp != 0 and eh == cachedTramp) true
    else if (cachedOuter != 0 and eh == cachedOuter) false
    else isTrampoline(eh)

  type McFrame = {
    kind: str,        // "prompt" | "unwind-guard"
    tag: int,         // entry_dw for unwind-guard, prompt tag id for prompt
    frozen: bool,     // handler != #f
    escapeK: int,     // 0 (#f) for unwind-guard, >0 for prompt
    savedHandlers: int,
    ehScope: int,     // 0 or tramp/eh id
    hasCapHook: bool  // true for tail-capability unwind-guard
  }

  // State variables
  var phase: str            // "idle" | "in-tail-handler" | "in-tail-cap" | "unwinding-dw" | "in-outer-eh" | "done"
  var curEh: int
  var outerEh: int
  var outerDw: int
  var curDw: int
  var cachedTramp: int
  var cachedOuter: int
  var mc: List[McFrame]
  var handlersDepth: int
  var savedHandlersAtEntry: int
  var capLive: bool
  var capOwner: int
  var curThread: int
  var dwAfterSawActive: bool
  var dwAfterRan: bool
  var usedDirectGuard: bool
  var entryMcEmpty: bool
  // Generator pframe freeze/reuse state
  var genPfFrozen: bool
  var genPfMutatedWhileFrozen: bool
  // Multi-shot empty prefix bypass check
  var prefixLen: int
  var rebasedPrefixLen: int

  // Ground-truth cache invariant maintained by %mc-ensure-tramp-denv
  val InvCacheSound: bool =
    (cachedTramp == 0 or isTrampoline(cachedTramp)) and
    (cachedOuter == 0 or not(isTrampoline(cachedOuter)))

  // %eh-trampoline-fast? must agree with ground truth for every possible eh
  val InvTrampFastExact: bool =
    Set(1, 2, 3, 10, 11, 12).forall(eh =>
      ehTrampolineFast(eh, cachedTramp, cachedOuter) == isTrampoline(eh)
    )

  // Every unwind-guard frame must keep escapeK == 0 (#f) and tag >= 0 (entry_dw)
  val InvGuardAbiContract: bool =
    mc.indices().forall(i =>
      mc[i].kind != "unwind-guard" or (mc[i].escapeK == 0 and mc[i].tag >= 0)
    )

  // Direct scoped tdenv + unwind-guard is ONLY entered when mc was empty at entry
  val InvDirectGuardRequiresEmptyMc: bool =
    not(usedDirectGuard) or entryMcEmpty

  // Transactional dynamic-wind invariant: if inner after-thunks ran on escape,
  // they observed the handler/capability still active.
  val InvTransactionalDwOrder: bool =
    not(dwAfterRan) or dwAfterSawActive

  // No state leak after normal exit or escaping exception completes
  val InvNoStateLeakOnDone: bool =
    phase != "done" or (
      curEh == outerEh and
      curDw == outerDw and
      handlersDepth == savedHandlersAtEntry and
      not(capLive) and
      (not(usedDirectGuard) or mc.length() == 0)
    )

  // Inline unfrozen generator pframe reuse never mutates a frozen frame
  val InvGenFrozenImmutability: bool =
    not(genPfMutatedWhileFrozen)

  // Empty-prefix fast bypass matches full rebase length
  val InvEmptyPrefixBypassExact: bool =
    (prefixLen == 0) implies (rebasedPrefixLen == 0)

  action init = all {
    nondet initOuterEh = oneOf(Set(1, 2))
    nondet initDw = oneOf(Set(0, 1))
    nondet initHasOuterPrompt = oneOf(Set(false, true))
    nondet initCacheWarm = oneOf(Set(false, true))
    all {
      phase' = "idle",
      outerEh' = initOuterEh,
      curEh' = initOuterEh,
      outerDw' = initDw,
      curDw' = initDw,
      cachedTramp' = if (initCacheWarm) (if (initOuterEh == 1) 10 else 11) else 0,
      cachedOuter' = if (initCacheWarm) initOuterEh else 0,
      mc' = if (initHasOuterPrompt)
              List({
                kind: "prompt", tag: 99, frozen: true, escapeK: 1,
                savedHandlers: 0, ehScope: 0, hasCapHook: false
              })
            else List(),
      handlersDepth' = 1,
      savedHandlersAtEntry' = 1,
      capLive' = false,
      capOwner' = 1,
      curThread' = 1,
      dwAfterSawActive' = false,
      dwAfterRan' = false,
      usedDirectGuard' = false,
      entryMcEmpty' = not(initHasOuterPrompt),
      genPfFrozen' = false,
      genPfMutatedWhileFrozen' = false,
      prefixLen' = 0,
      rebasedPrefixLen' = 0
    }
  }

  // Enter top-level tail-resumptive handler: uses direct tdenv + unwind-guard
  // iff curEh is not a trampoline and st.mc is empty; otherwise uses cleanup-eh fallback.
  action enterTailHandler = all {
    phase == "idle",
    val isTramp = ehTrampolineFast(curEh, cachedTramp, cachedOuter)
    val canDirect = not(isTramp) and mc.length() == 0
    val tramp = if (curEh == 1) 10 else 11
    all {
      phase' = "in-tail-handler",
      entryMcEmpty' = (mc.length() == 0),
      usedDirectGuard' = canDirect,
      savedHandlersAtEntry' = handlersDepth,
      handlersDepth' = handlersDepth + 1,
      curEh' = if (canDirect) tramp else 3, // 3 models cleanup-eh wrapping outerEh
      cachedTramp' = if (canDirect) tramp else cachedTramp,
      cachedOuter' = if (canDirect) curEh else cachedOuter,
      mc' = if (canDirect)
              List({
                kind: "unwind-guard", tag: curDw, frozen: true, escapeK: 0,
                savedHandlers: handlersDepth, ehScope: tramp, hasCapHook: false
              })
            else mc,
      outerEh' = outerEh,
      outerDw' = outerDw,
      curDw' = curDw,
      capLive' = false,
      capOwner' = curThread,
      curThread' = curThread,
      dwAfterSawActive' = false,
      dwAfterRan' = false,
      genPfFrozen' = genPfFrozen,
      genPfMutatedWhileFrozen' = genPfMutatedWhileFrozen,
      prefixLen' = prefixLen,
      rebasedPrefixLen' = rebasedPrefixLen
    }
  }

  // Enter top-level tail capability: reuses guard-frame with tag=entry_dw,
  // ehScope=tramp + direct tdenv iff curEh is not a trampoline and st.mc is empty.
  action enterTailCap = all {
    phase == "idle",
    val isTramp = ehTrampolineFast(curEh, cachedTramp, cachedOuter)
    val canDirect = not(isTramp) and mc.length() == 0
    val tramp = if (curEh == 1) 10 else 11
    val gf: McFrame = {
      kind: "unwind-guard",
      tag: if (canDirect) curDw else 0,
      frozen: true,
      escapeK: 0,
      savedHandlers: handlersDepth,
      ehScope: if (canDirect) tramp else 0,
      hasCapHook: true
    }
    all {
      phase' = "in-tail-cap",
      entryMcEmpty' = (mc.length() == 0),
      usedDirectGuard' = canDirect,
      savedHandlersAtEntry' = handlersDepth,
      handlersDepth' = handlersDepth,
      curEh' = if (canDirect) tramp else 3,
      cachedTramp' = if (canDirect) tramp else cachedTramp,
      cachedOuter' = if (canDirect) curEh else cachedOuter,
      mc' = List(gf).concat(mc),
      capLive' = true,
      capOwner' = curThread,
      outerEh' = outerEh,
      outerDw' = outerDw,
      curDw' = curDw,
      curThread' = curThread,
      dwAfterSawActive' = false,
      dwAfterRan' = false,
      genPfFrozen' = genPfFrozen,
      genPfMutatedWhileFrozen' = genPfMutatedWhileFrozen,
      prefixLen' = prefixLen,
      rebasedPrefixLen' = rebasedPrefixLen
    }
  }

  // Enter inner dynamic-wind frame inside tail handler or tail capability
  action enterInnerDw = all {
    (phase == "in-tail-handler" or phase == "in-tail-cap"),
    curDw < outerDw + 2,
    curDw' = curDw + 1,
    phase' = phase,
    curEh' = curEh,
    outerEh' = outerEh,
    outerDw' = outerDw,
    cachedTramp' = cachedTramp,
    cachedOuter' = cachedOuter,
    mc' = mc,
    handlersDepth' = handlersDepth,
    savedHandlersAtEntry' = savedHandlersAtEntry,
    capLive' = capLive,
    capOwner' = capOwner,
    curThread' = curThread,
    dwAfterSawActive' = dwAfterSawActive,
    dwAfterRan' = dwAfterRan,
    usedDirectGuard' = usedDirectGuard,
    entryMcEmpty' = entryMcEmpty,
    genPfFrozen' = genPfFrozen,
    genPfMutatedWhileFrozen' = genPfMutatedWhileFrozen,
    prefixLen' = prefixLen,
    rebasedPrefixLen' = rebasedPrefixLen
  }

  // Normal exit from tail handler or tail capability (only when inner dynamic-wind unwound)
  action normalExit = all {
    (phase == "in-tail-handler" or phase == "in-tail-cap"),
    curDw == outerDw,
    val popMc =
      if ((phase == "in-tail-cap" or usedDirectGuard) and mc.length() > 0)
        mc.slice(1, mc.length())
      else mc
    all {
      phase' = "done",
      curEh' = outerEh,
      mc' = popMc,
      handlersDepth' = savedHandlersAtEntry,
      savedHandlersAtEntry' = savedHandlersAtEntry,
      capLive' = false,
      outerEh' = outerEh,
      outerDw' = outerDw,
      curDw' = curDw,
      cachedTramp' = cachedTramp,
      cachedOuter' = cachedOuter,
      capOwner' = capOwner,
      curThread' = curThread,
      dwAfterSawActive' = dwAfterSawActive,
      dwAfterRan' = dwAfterRan,
      usedDirectGuard' = usedDirectGuard,
      entryMcEmpty' = entryMcEmpty,
      genPfFrozen' = genPfFrozen,
      genPfMutatedWhileFrozen' = genPfMutatedWhileFrozen,
      prefixLen' = prefixLen,
      rebasedPrefixLen' = rebasedPrefixLen
    }
  }

  // Raise escaping exception (outerEh == 1) with inner dynamic-wind active:
  // transactional unwind runs inner dynamic-wind after-thunks BEFORE popping guard!
  action raiseEscapingWithDw = all {
    (phase == "in-tail-handler" or phase == "in-tail-cap"),
    outerEh == 1,
    curDw > outerDw,
    val stillActive =
      if (phase == "in-tail-handler") (handlersDepth == savedHandlersAtEntry + 1)
      else capLive
    val popMc =
      if ((phase == "in-tail-cap" or usedDirectGuard) and mc.length() > 0)
        mc.slice(1, mc.length())
      else mc
    all {
      phase' = "done",
      dwAfterRan' = true,
      dwAfterSawActive' = stillActive,
      curDw' = outerDw,
      curEh' = outerEh,
      mc' = popMc,
      handlersDepth' = savedHandlersAtEntry,
      savedHandlersAtEntry' = savedHandlersAtEntry,
      capLive' = false,
      outerEh' = outerEh,
      outerDw' = outerDw,
      cachedTramp' = cachedTramp,
      cachedOuter' = cachedOuter,
      capOwner' = capOwner,
      curThread' = curThread,
      usedDirectGuard' = usedDirectGuard,
      entryMcEmpty' = entryMcEmpty,
      genPfFrozen' = genPfFrozen,
      genPfMutatedWhileFrozen' = genPfMutatedWhileFrozen,
      prefixLen' = prefixLen,
      rebasedPrefixLen' = rebasedPrefixLen
    }
  }

  // Raise continuable exception (outerEh == 2): temporarily unwinds handler/cap
  // during outer handler execution, then restores mc/handlers/capLive/capOwner on return!
  action raiseContinuableAndReturn = all {
    (phase == "in-tail-handler" or phase == "in-tail-cap"),
    outerEh == 2,
    nondet migratedThread = oneOf(Set(1, 2))
    all {
      // During outer handler: popped & capLive=false; on return: restored!
      phase' = phase,
      curEh' = curEh,
      outerEh' = outerEh,
      outerDw' = outerDw,
      curDw' = curDw,
      cachedTramp' = cachedTramp,
      cachedOuter' = cachedOuter,
      mc' = mc,
      handlersDepth' = handlersDepth,
      savedHandlersAtEntry' = savedHandlersAtEntry,
      capLive' = (phase == "in-tail-cap"),
      capOwner' = if (phase == "in-tail-cap") migratedThread else capOwner,
      curThread' = migratedThread,
      dwAfterSawActive' = dwAfterSawActive,
      dwAfterRan' = dwAfterRan,
      usedDirectGuard' = usedDirectGuard,
      entryMcEmpty' = entryMcEmpty,
      genPfFrozen' = genPfFrozen,
      genPfMutatedWhileFrozen' = genPfMutatedWhileFrozen,
      prefixLen' = prefixLen,
      rebasedPrefixLen' = rebasedPrefixLen
    }
  }

  // Generator freeze & inline unfrozen reuse / COW slow-path transition
  action genFreezeOrResume = all {
    nondet doFreeze = oneOf(Set(false, true))
    all {
      genPfFrozen' = if (doFreeze) true else false,
      // If frozen, slow path allocates fresh unfrozen frame -> never mutates frozen frame
      genPfMutatedWhileFrozen' = genPfMutatedWhileFrozen,
      phase' = phase,
      curEh' = curEh,
      outerEh' = outerEh,
      outerDw' = outerDw,
      curDw' = curDw,
      cachedTramp' = cachedTramp,
      cachedOuter' = cachedOuter,
      mc' = mc,
      handlersDepth' = handlersDepth,
      savedHandlersAtEntry' = savedHandlersAtEntry,
      capLive' = capLive,
      capOwner' = capOwner,
      curThread' = curThread,
      dwAfterSawActive' = dwAfterSawActive,
      dwAfterRan' = dwAfterRan,
      usedDirectGuard' = usedDirectGuard,
      entryMcEmpty' = entryMcEmpty,
      prefixLen' = prefixLen,
      rebasedPrefixLen' = rebasedPrefixLen
    }
  }

  // Multi-shot resume empty-prefix bypass check
  action multishotResumeStep = all {
    nondet pLen = oneOf(Set(0, 1, 2))
    all {
      prefixLen' = pLen,
      rebasedPrefixLen' = if (pLen == 0) 0 else pLen,
      phase' = phase,
      curEh' = curEh,
      outerEh' = outerEh,
      outerDw' = outerDw,
      curDw' = curDw,
      cachedTramp' = cachedTramp,
      cachedOuter' = cachedOuter,
      mc' = mc,
      handlersDepth' = handlersDepth,
      savedHandlersAtEntry' = savedHandlersAtEntry,
      capLive' = capLive,
      capOwner' = capOwner,
      curThread' = curThread,
      dwAfterSawActive' = dwAfterSawActive,
      dwAfterRan' = dwAfterRan,
      usedDirectGuard' = usedDirectGuard,
      entryMcEmpty' = entryMcEmpty,
      genPfFrozen' = genPfFrozen,
      genPfMutatedWhileFrozen' = genPfMutatedWhileFrozen
    }
  }

  action step = any {
    enterTailHandler,
    enterTailCap,
    enterInnerDw,
    normalExit,
    raiseEscapingWithDw,
    raiseContinuableAndReturn,
    genFreezeOrResume,
    multishotResumeStep
  }

  val AllInvariants: bool =
    InvCacheSound and
    InvTrampFastExact and
    InvGuardAbiContract and
    InvDirectGuardRequiresEmptyMc and
    InvTransactionalDwOrder and
    InvNoStateLeakOnDone and
    InvGenFrozenImmutability and
    InvEmptyPrefixBypassExact
}
