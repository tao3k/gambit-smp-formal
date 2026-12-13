// -*- mode: Bluespec; -*-
// Modern Design Formal Contract:
//   Zero-Closure Inline-CAS Algebraic Effects & 4-State Atomic Direct-Style
//   Generator Protocol with Multi-Shot Freeze CoW & Two-Phase Winding Guard.

module generators_and_unwind_contracts {
  pure val EC_LIVE: int      = 0
  pure val EC_CONSUMED: int  = 1
  pure val EC_MULTISHOT: int = 2

  pure val GEN_INIT: int      = 0
  pure val GEN_RUNNING: int   = 1
  pure val GEN_SUSPENDED: int = 2
  pure val GEN_DONE: int      = 3

  pure val THREADS: Set[int] = Set(0, 1)

  var ecState: int
  var ecResumedCount: int
  var genState: int
  var genActiveThreads: int
  var pframeFrozen: bool
  var pframeMutatedWhileFrozen: bool
  var mcLeakedFrames: int

  action init = all {
    ecState' = EC_LIVE,
    ecResumedCount' = 0,
    genState' = GEN_INIT,
    genActiveThreads' = 0,
    pframeFrozen' = false,
    pframeMutatedWhileFrozen' = false,
    mcLeakedFrames' = 0,
  }

  action ecLinearResume(t: int): bool = {
    val enforce_oneshot_cas = true
    all {
      t.in(THREADS),
      if (enforce_oneshot_cas) (ecState == EC_LIVE) else (ecState != EC_MULTISHOT),
      ecState' = EC_CONSUMED,
      ecResumedCount' = ecResumedCount + 1,
      genState' = genState,
      genActiveThreads' = genActiveThreads,
      pframeFrozen' = pframeFrozen,
      pframeMutatedWhileFrozen' = pframeMutatedWhileFrozen,
      mcLeakedFrames' = mcLeakedFrames,
    }
  }

  action ecPromoteMultishot(t: int): bool = all {
    t.in(THREADS),
    (ecState == EC_LIVE or ecState == EC_MULTISHOT),
    ecState' = EC_MULTISHOT,
    pframeFrozen' = true,
    ecResumedCount' = ecResumedCount,
    genState' = genState,
    genActiveThreads' = genActiveThreads,
    pframeMutatedWhileFrozen' = pframeMutatedWhileFrozen,
    mcLeakedFrames' = mcLeakedFrames,
  }

  action genStart(t: int): bool = all {
    t.in(THREADS),
    genState == GEN_INIT,
    genState' = GEN_RUNNING,
    genActiveThreads' = genActiveThreads + 1,
    ecState' = ecState,
    ecResumedCount' = ecResumedCount,
    pframeFrozen' = pframeFrozen,
    pframeMutatedWhileFrozen' = pframeMutatedWhileFrozen,
    mcLeakedFrames' = mcLeakedFrames,
  }

  action genYield: bool = {
    val cow_frozen_pframe = true
    all {
      genState == GEN_RUNNING,
      genState' = GEN_SUSPENDED,
      genActiveThreads' = genActiveThreads - 1,
      pframeMutatedWhileFrozen' = (pframeMutatedWhileFrozen or (pframeFrozen and not(cow_frozen_pframe))),
      pframeFrozen' = if (cow_frozen_pframe) false else pframeFrozen,
      ecState' = ecState,
      ecResumedCount' = ecResumedCount,
      mcLeakedFrames' = mcLeakedFrames,
    }
  }

  action genResume(t: int): bool = {
    val cow_frozen_pframe = true
    all {
      t.in(THREADS),
      genState == GEN_SUSPENDED,
      genState' = GEN_RUNNING,
      genActiveThreads' = genActiveThreads + 1,
      pframeMutatedWhileFrozen' = (pframeMutatedWhileFrozen or (pframeFrozen and not(cow_frozen_pframe))),
      pframeFrozen' = if (cow_frozen_pframe) false else pframeFrozen,
      ecState' = ecState,
      ecResumedCount' = ecResumedCount,
      mcLeakedFrames' = mcLeakedFrames,
    }
  }

  action genUnwindFault: bool = {
    val split_two_phase_guard = true
    all {
      genState == GEN_RUNNING,
      genState' = GEN_DONE,
      genActiveThreads' = genActiveThreads - 1,
      mcLeakedFrames' = if (split_two_phase_guard) mcLeakedFrames else mcLeakedFrames + 1,
      ecState' = ecState,
      ecResumedCount' = ecResumedCount,
      pframeFrozen' = pframeFrozen,
      pframeMutatedWhileFrozen' = pframeMutatedWhileFrozen,
    }
  }

  action genFinish: bool = all {
    genState == GEN_RUNNING,
    genState' = GEN_DONE,
    genActiveThreads' = genActiveThreads - 1,
    ecState' = ecState,
    ecResumedCount' = ecResumedCount,
    pframeFrozen' = pframeFrozen,
    pframeMutatedWhileFrozen' = pframeMutatedWhileFrozen,
    mcLeakedFrames' = mcLeakedFrames,
  }

  action step = {
    nondet t = THREADS.oneOf()
    any {
      ecLinearResume(t),
      ecPromoteMultishot(t),
      genStart(t),
      genYield,
      genResume(t),
      genUnwindFault,
      genFinish,
      all {
        ecState' = ecState,
        ecResumedCount' = ecResumedCount,
        genState' = genState,
        genActiveThreads' = genActiveThreads,
        pframeFrozen' = pframeFrozen,
        pframeMutatedWhileFrozen' = pframeMutatedWhileFrozen,
        mcLeakedFrames' = mcLeakedFrames,
      },
    }
  }

  val inv_oneshot =
    (ecState == EC_CONSUMED implies ecResumedCount == 1) and
    (ecState == EC_LIVE implies ecResumedCount == 0)

  val inv_gen_mutex =
    genActiveThreads >= 0 and genActiveThreads <= 1 and
    (genState == GEN_RUNNING implies genActiveThreads == 1) and
    (genState != GEN_RUNNING implies genActiveThreads == 0)

  val inv_all =
    inv_oneshot and
    inv_gen_mutex and
    not(pframeMutatedWhileFrozen) and
    (mcLeakedFrames == 0)
}
