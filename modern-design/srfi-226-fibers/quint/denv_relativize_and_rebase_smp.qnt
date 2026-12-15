// SPDX-FileCopyrightText: 2026 Guangtao / Gambit/Gerbil Contributors
// SPDX-License-Identifier: MIT

/// Formal SMP Protocol Model for Delimited Dynamic-Environment (Parameterization)
/// Relativization, Rebasing, and Space-Safe Delta Clearing on One-Shot Consumption.
///
/// Models SRFI 226 parameterization delimiting combined with atomic one-shot
/// lifecycle transitions (`LIVE` -> `CONSUMED` | `PROMOTED`):
///   1. Capture computes `delta = relativize(cap_denv, prompt_denv)`, excluding
///      parameters bound outside the delimiting prompt while retaining bindings
///      installed inside the prompt.
///   2. Invocation rebases `delta` onto the invoking thread's current dynamic
///      environment (`call_denv`), so outer parameters at capture time NEVER
///      leak into replay and outer parameters at invocation time ARE observed.
///   3. Winning `LIVE -> CONSUMED` clears `delta_retained` immediately (space
///      safety), while `PROMOTED` preserves immutable `delta` for concurrent
///      replays across distinct dynamic extents without cross-talk.
module denv_relativize_and_rebase_smp {
  pure val LIVE: int = 0
  pure val CONSUMED: int = 1
  pure val PROMOTED: int = 2

  // Symbolic parameter values
  pure val V_INIT: int = 0
  pure val V_CAP_OUTER: int = 1
  pure val V_CAP_INNER: int = 2
  pure val V_INV_EXT1: int = 3
  pure val V_INV_EXT2: int = 4

  // Keys: 0 = outer parameter `p`, 1 = inner parameter `q`
  pure val KEYS: Set[int] = Set(0, 1)

  pure def relativize(promptEnv: int -> int, capEnv: int -> int): int -> int =
    // -1 represents ABSENT (inherit from invocation environment)
    KEYS.mapBy(k => if (capEnv.get(k) == promptEnv.get(k)) -1 else capEnv.get(k))

  pure def rebase(callEnv: int -> int, delta: int -> int): int -> int =
    KEYS.mapBy(k => if (delta.get(k) == -1) callEnv.get(k) else delta.get(k))

  var cellState: int
  var deltaRetained: bool
  var savedDelta: int -> int
  var outerLeakFault: bool
  var innerLossFault: bool
  var crossTalkFault: bool
  var replaysCompleted: int

  action init = {
    val promptEnv = Map(0 -> V_CAP_OUTER, 1 -> V_INIT)
    val capEnv    = Map(0 -> V_CAP_OUTER, 1 -> V_CAP_INNER)
    all {
      cellState' = LIVE,
      deltaRetained' = true,
      savedDelta' = relativize(promptEnv, capEnv),
      outerLeakFault' = false,
      innerLossFault' = false,
      crossTalkFault' = false,
      replaysCompleted' = 0,
    }
  }

  action invokeInExtent(outerVal: int): bool = all {
    Set(V_INV_EXT1, V_INV_EXT2).contains(outerVal),
    if (cellState == CONSUMED) all {
      cellState' = CONSUMED,
      deltaRetained' = deltaRetained,
      savedDelta' = savedDelta,
      outerLeakFault' = outerLeakFault,
      innerLossFault' = innerLossFault,
      crossTalkFault' = crossTalkFault,
      replaysCompleted' = replaysCompleted,
    } else {
      val callEnv = Map(0 -> outerVal, 1 -> V_INIT)
      val effEnv  = rebase(callEnv, savedDelta)
      val leaked  = (effEnv.get(0) == V_CAP_OUTER) or (effEnv.get(0) != outerVal)
      val lost    = (effEnv.get(1) != V_CAP_INNER)
      all {
        cellState' = if (cellState == LIVE) CONSUMED else PROMOTED,
        deltaRetained' = if (cellState == LIVE) false else true,
        savedDelta' = savedDelta,
        outerLeakFault' = (outerLeakFault or leaked),
        innerLossFault' = (innerLossFault or lost),
        crossTalkFault' = (crossTalkFault or (effEnv.get(0) != outerVal)),
        replaysCompleted' = replaysCompleted + 1,
      }
    }
  }

  action promote: bool = all {
    if (cellState == CONSUMED) all {
      cellState' = CONSUMED,
      deltaRetained' = deltaRetained,
    } else all {
      cellState' = PROMOTED,
      deltaRetained' = true,
    },
    savedDelta' = savedDelta,
    outerLeakFault' = outerLeakFault,
    innerLossFault' = innerLossFault,
    crossTalkFault' = crossTalkFault,
    replaysCompleted' = replaysCompleted,
  }

  action step = {
    nondet ext = oneOf(Set(V_INV_EXT1, V_INV_EXT2))
    any {
      invokeInExtent(ext),
      promote,
    }
  }

  val invNoOuterLeak: bool = not(outerLeakFault)
  val invInnerPreserved: bool = not(innerLossFault)
  val invNoCrossTalk: bool = not(crossTalkFault)
  val invDeltaClearedIffConsumed: bool = (cellState == CONSUMED) == (not(deltaRetained))
  val invUnpromotedAtMostOnce: bool = (cellState != PROMOTED) implies (replaysCompleted <= 1)

  val allInvs: bool = all {
    invNoOuterLeak,
    invInnerPreserved,
    invNoCrossTalk,
    invDeltaClearedIffConsumed,
    invUnpromotedAtMostOnce,
  }

  run oneshotRebaseAndClearTest = {
    init
    .then(invokeInExtent(V_INV_EXT1))
    .expect(cellState == CONSUMED and not(deltaRetained) and replaysCompleted == 1 and allInvs)
  }

  run promotedMultiExtentIndependenceTest = {
    init
    .then(promote)
    .then(invokeInExtent(V_INV_EXT1))
    .then(invokeInExtent(V_INV_EXT2))
    .then(invokeInExtent(V_INV_EXT1))
    .expect(cellState == PROMOTED and deltaRetained and replaysCompleted == 3 and allInvs)
  }

  // LeanPoo.Quint.Loader master invariant alias (full conjunction)
  val invAll = allInvs
}
