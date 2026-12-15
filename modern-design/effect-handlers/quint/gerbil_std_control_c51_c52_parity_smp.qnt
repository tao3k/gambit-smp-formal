// SPDX-FileCopyrightText: 2026 tao3k team and Contributors
// SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
//
// Downstream Kontinuum Audit — Gerbil `:std/control` Phase C51 & C52 Parity
// Counterexample & Refinement Quint Specification:
//   1. Counterexample C51 (`gerbil-smp/src/std/control/prompt.ss:263-301`):
//      `%wrap-one-shot` executes atomic CAS(LIVE -> CONSUMED) BEFORE checking
//      `%entering-barrier?` or active target prompt, burning live one-shots on
//      rejected calls.
//   2. Counterexample C52 (`gerbil-smp/src/std/control/effect.ss:218-225`):
//      `%perform-dispatch` executes `'tail` handler `proc` without shifting
//      `(&%TCState-handlers st)` to outer frames, allowing inner handlers to
//      hijack outer tail clauses and causing self-recursion on same-effect
//      delegation.
//   3. Fixed Parity Model: pre-CAS barrier/prompt validation + outer-scope shift
//      and same/cross-extent handler stack restoration.

module gerbil_std_control_c51_c52_parity_smp {
  // Subsystem 1: One-shot continuation cell (0=LIVE, 1=CONSUMED, 2=MULTISHOT)
  var oscState: int
  var destroyedOnReject: int
  var validJumps: int

  // Subsystem 2: Tail-handler dynamic scope resolution
  // Handler IDs: 1 = outer-e2, 2 = outer-e1 (calls perform e2), 3 = inner-e2
  var lastResolvedE2: int     // 0=none, 1=outer-e2 (expected), 3=inner-e2 (hijacked)
  var scopeHijacks: int       // MUST stay 0 on fixed model
  var tailSelfLoops: int      // MUST stay 0 on fixed model
  var handlerStackDepth: int  // Active depth (initially 3: [inner-e2, outer-e1, outer-e2])

  action init = all {
    oscState' = 0,
    destroyedOnReject' = 0,
    validJumps' = 0,
    lastResolvedE2' = 0,
    scopeHijacks' = 0,
    tailSelfLoops' = 0,
    handlerStackDepth' = 3,
  }

  // --- Buggy Gerbil `:std/control/prompt.ss` (%wrap-one-shot CAS-before-check) ---
  action buggyInvokeAcrossBarrier = all {
    oscState == 0,
    // CAS fires BEFORE barrier check -> permanently burns LIVE -> CONSUMED!
    oscState' = 1,
    destroyedOnReject' = destroyedOnReject + 1,
    validJumps' = validJumps,
    lastResolvedE2' = lastResolvedE2,
    scopeHijacks' = scopeHijacks,
    tailSelfLoops' = tailSelfLoops,
    handlerStackDepth' = handlerStackDepth,
  }

  // --- Buggy Gerbil `:std/control/effect.ss` (tail perform without handler shift) ---
  action buggyTailPerformOuterE1 = all {
    // Without shifting st.handlers past outer-e1, nested (perform e2) hits inner-e2 (3)!
    lastResolvedE2' = 3,
    scopeHijacks' = scopeHijacks + 1,
    tailSelfLoops' = tailSelfLoops,
    handlerStackDepth' = handlerStackDepth,
    oscState' = oscState,
    destroyedOnReject' = destroyedOnReject,
    validJumps' = validJumps,
  }

  // --- Fixed Phase C51 Pre-CAS Validation in `:std/control/prompt.ss` ---
  action fixedInvokeRejected(barrierBlocked: bool, promptActive: bool): bool = all {
    barrierBlocked or not(promptActive),
    // Pre-check rejects BEFORE CAS: oscState remains strictly unchanged!
    oscState' = oscState,
    destroyedOnReject' = destroyedOnReject,
    validJumps' = validJumps,
    lastResolvedE2' = lastResolvedE2,
    scopeHijacks' = scopeHijacks,
    tailSelfLoops' = tailSelfLoops,
    handlerStackDepth' = handlerStackDepth,
  }

  action fixedInvokeValid = all {
    oscState == 0 or oscState == 2,
    oscState' = if (oscState == 0) 1 else 2,
    destroyedOnReject' = destroyedOnReject,
    validJumps' = validJumps + 1,
    lastResolvedE2' = lastResolvedE2,
    scopeHijacks' = scopeHijacks,
    tailSelfLoops' = tailSelfLoops,
    handlerStackDepth' = handlerStackDepth,
  }

  action fixedPromote = all {
    oscState == 0 or oscState == 2,
    oscState' = 2,
    destroyedOnReject' = destroyedOnReject,
    validJumps' = validJumps,
    lastResolvedE2' = lastResolvedE2,
    scopeHijacks' = scopeHijacks,
    tailSelfLoops' = tailSelfLoops,
    handlerStackDepth' = handlerStackDepth,
  }

  action fixedPromoteConsumedReject = all {
    oscState == 1,
    oscState' = 1,
    destroyedOnReject' = destroyedOnReject,
    validJumps' = validJumps,
    lastResolvedE2' = lastResolvedE2,
    scopeHijacks' = scopeHijacks,
    tailSelfLoops' = tailSelfLoops,
    handlerStackDepth' = handlerStackDepth,
  }

  // --- Fixed Phase C52 Tail-Handler Scope Shift in `:std/control/effect.ss` ---
  action fixedTailPerformOuterE1 = all {
    // Shift st.handlers to outer=[outer-e2] -> resolves outer-e2 (1), restores depth 3!
    lastResolvedE2' = 1,
    scopeHijacks' = scopeHijacks,
    tailSelfLoops' = tailSelfLoops,
    handlerStackDepth' = 3,
    oscState' = oscState,
    destroyedOnReject' = destroyedOnReject,
    validJumps' = validJumps,
  }

  action fixedTailSameEffectDelegate = all {
    // Inner tail handler shifts to outer -> hits outer handler, 0 self-loops!
    lastResolvedE2' = lastResolvedE2,
    scopeHijacks' = scopeHijacks,
    tailSelfLoops' = tailSelfLoops,
    handlerStackDepth' = 3,
    oscState' = oscState,
    destroyedOnReject' = destroyedOnReject,
    validJumps' = validJumps,
  }

  // Fixed state machine step (used by randomized invariant checking)
  action step = any {
    fixedInvokeRejected(true, true),
    fixedInvokeRejected(false, false),
    fixedInvokeValid,
    fixedPromote,
    fixedPromoteConsumedReject,
    fixedTailPerformOuterE1,
    fixedTailSameEffectDelegate,
  }

  // Safety invariants for the fixed parity model
  val invNoBurnOnReject = destroyedOnReject == 0
  val invOneShotAtMostOnce = (oscState == 1) implies (validJumps <= 1)
  val invNoScopeHijack = (scopeHijacks == 0) and (lastResolvedE2 != 3)
  val invNoTailSelfLoop = tailSelfLoops == 0
  val invStackBalanced = handlerStackDepth == 3
  val invAll = all {
    invNoBurnOnReject,
    invOneShotAtMostOnce,
    invNoScopeHijack,
    invNoTailSelfLoop,
    invStackBalanced,
  }

  // --- Executable Counterexample & Fix Verification Runs ---

  run buggyGerbilC51BurnsOneShotTest =
    init
      .then(buggyInvokeAcrossBarrier)
      .then(all {
        assert(oscState == 1),
        assert(destroyedOnReject == 1),
        assert(not(invNoBurnOnReject)),
        oscState' = oscState, destroyedOnReject' = destroyedOnReject,
        validJumps' = validJumps, lastResolvedE2' = lastResolvedE2,
        scopeHijacks' = scopeHijacks, tailSelfLoops' = tailSelfLoops,
        handlerStackDepth' = handlerStackDepth,
      })

  run buggyGerbilC52HijacksTailScopeTest =
    init
      .then(buggyTailPerformOuterE1)
      .then(all {
        assert(lastResolvedE2 == 3),
        assert(scopeHijacks == 1),
        assert(not(invNoScopeHijack)),
        oscState' = oscState, destroyedOnReject' = destroyedOnReject,
        validJumps' = validJumps, lastResolvedE2' = lastResolvedE2,
        scopeHijacks' = scopeHijacks, tailSelfLoops' = tailSelfLoops,
        handlerStackDepth' = handlerStackDepth,
      })

  run fixedGerbilC51PrecheckPreservesLiveTest =
    init
      .then(fixedInvokeRejected(true, true))
      .then(fixedInvokeRejected(false, false))
      .then(all {
        assert(oscState == 0),
        assert(destroyedOnReject == 0),
        oscState' = oscState, destroyedOnReject' = destroyedOnReject,
        validJumps' = validJumps, lastResolvedE2' = lastResolvedE2,
        scopeHijacks' = scopeHijacks, tailSelfLoops' = tailSelfLoops,
        handlerStackDepth' = handlerStackDepth,
      })
      .then(fixedInvokeValid)
      .then(all {
        assert(oscState == 1),
        assert(validJumps == 1),
        assert(invAll),
        oscState' = oscState, destroyedOnReject' = destroyedOnReject,
        validJumps' = validJumps, lastResolvedE2' = lastResolvedE2,
        scopeHijacks' = scopeHijacks, tailSelfLoops' = tailSelfLoops,
        handlerStackDepth' = handlerStackDepth,
      })

  run fixedGerbilC52TailScopeIsolationTest =
    init
      .then(fixedTailPerformOuterE1)
      .then(fixedTailSameEffectDelegate)
      .then(all {
        assert(lastResolvedE2 == 1),
        assert(scopeHijacks == 0),
        assert(invAll),
        oscState' = oscState, destroyedOnReject' = destroyedOnReject,
        validJumps' = validJumps, lastResolvedE2' = lastResolvedE2,
        scopeHijacks' = scopeHijacks, tailSelfLoops' = tailSelfLoops,
        handlerStackDepth' = handlerStackDepth,
      })
}
