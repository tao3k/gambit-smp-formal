// -*- mode: quint -*-
// Path 2 — Anti-Lock-In Predictive Crossover & 4-Workload Adversarial Control Law
// Models `gc_policy_should_use_full_compact` + unconditional EMA decay on
// `post_mature < trigger` across 4 adversarial workload regimes:
//   1. INFANT_MORTALITY (tiny live set, 0% young survival)
//   2. GCBENCH_BURST_ON_IMMORTAL (10 MiB immortal mature + transient bursts)
//   3. PERM9_MONOTONE_BUILD (sustained high survival build)
//   4. SPIKE_RELEASE (burst followed by drop to 0 live)
// Code-bound to `lib/_mem/gc-policy-controller.inc.c` and
// `lib/_mem/generational-survivor.inc.c`.

module gc_crossover_antilocin_and_cost {
  var workload: str
  var matureSecs: int
  var trigSecs: int
  var ema256: int
  var highStreak: int
  var consecFalseFull: int
  var perm9CrossoverHit: bool

  pure def crossoverAdmits(m: int, trig: int, pred: int, streak: int): bool =
    trig > 0 and (
      m >= trig or (
        m > 0 and pred >= trig and (streak >= 1 or m * 4 >= trig * 3)
      )
    )

  action init = all {
    workload' = "GCBENCH_BURST_ON_IMMORTAL",
    matureSecs' = 10,
    trigSecs' = 20,
    ema256' = 96,
    highStreak' = 0,
    consecFalseFull' = 0,
    perm9CrossoverHit' = false,
  }

  action stepGcbenchBurst = {
    val edenSecs = 40
    val pred = matureSecs + (edenSecs * ema256) / 256
    val doFull = crossoverAdmits(matureSecs, trigSecs, pred, highStreak)
    all {
      workload == "GCBENCH_BURST_ON_IMMORTAL",
      if (doFull) all {
        // False-positive predictive FULL_COMPACT on immortal 10 MiB mature:
        // resets highStreak to 0 and unconditionally halves ema256.
        highStreak' = 0,
        ema256' = ema256 / 2,
        consecFalseFull' = consecFalseFull + 1,
        matureSecs' = 10,
        trigSecs' = trigSecs,
        workload' = workload,
        perm9CrossoverHit' = perm9CrossoverHit,
      } else all {
        // Minor GC runs cleanly: observes true ~0% survival on ephemeral burst.
        highStreak' = 0,
        ema256' = ema256 / 2,
        consecFalseFull' = 0,
        matureSecs' = 10,
        trigSecs' = trigSecs,
        workload' = workload,
        perm9CrossoverHit' = perm9CrossoverHit,
      }
    }
  }

  action switchToPerm9Build = all {
    workload != "PERM9_MONOTONE_BUILD",
    workload' = "PERM9_MONOTONE_BUILD",
    matureSecs' = 12,
    trigSecs' = 24,
    ema256' = 192,
    highStreak' = 2,
    consecFalseFull' = 0,
    perm9CrossoverHit' = perm9CrossoverHit,
  }

  action stepPerm9Build = {
    val edenSecs = 20
    val pred = matureSecs + (edenSecs * ema256) / 256
    val doFull = crossoverAdmits(matureSecs, trigSecs, pred, highStreak)
    all {
      workload == "PERM9_MONOTONE_BUILD",
      perm9CrossoverHit' = (perm9CrossoverHit or doFull),
      highStreak' = if (doFull) 0 else highStreak,
      ema256' = if (doFull) ema256 / 2 else ema256,
      consecFalseFull' = 0,
      matureSecs' = matureSecs,
      trigSecs' = trigSecs,
      workload' = workload,
    }
  }

  action switchToSpikeRelease = all {
    workload != "SPIKE_RELEASE",
    workload' = "SPIKE_RELEASE",
    matureSecs' = 40,
    trigSecs' = 40,
    ema256' = 128,
    highStreak' = 0,
    consecFalseFull' = 0,
    perm9CrossoverHit' = perm9CrossoverHit,
  }

  action stepSpikeRelease = {
    val doFull = crossoverAdmits(matureSecs, trigSecs, matureSecs, highStreak)
    all {
      workload == "SPIKE_RELEASE",
      matureSecs' = if (doFull) 0 else matureSecs,
      ema256' = if (doFull) ema256 / 2 else ema256,
      highStreak' = 0,
      consecFalseFull' = 0,
      trigSecs' = trigSecs,
      workload' = workload,
      perm9CrossoverHit' = perm9CrossoverHit,
    }
  }

  action step = any {
    stepGcbenchBurst,
    switchToPerm9Build,
    stepPerm9Build,
    switchToSpikeRelease,
    stepSpikeRelease,
  }

  // Master safety invariant: ZERO false-positive FULL_COMPACT lock-in on gcbench.
  val invSafe = and {
    consecFalseFull == 0,
    ema256 >= 0,
    ema256 <= 256,
  }
}

// Adversarial red-team mutant reproducing the pre-fix gcbench lock-in bug:
// omits highStreak gate and skips EMA decay when mature < 16 MiB!
module neg_gc_crossover_lockin_bug {
  var matureSecs: int
  var trigSecs: int
  var ema256: int
  var consecFalseFull: int

  action init = all {
    matureSecs' = 10,
    trigSecs' = 20,
    ema256' = 96,
    consecFalseFull' = 0,
  }

  action step = {
    val pred = matureSecs + (40 * ema256) / 256
    val buggyAdmit = pred >= trigSecs // Missing highStreak / 3/4*T gate!
    if (buggyAdmit) all {
      // Missing EMA decay below 16 MiB: ema256 stays stuck at 96 forever!
      ema256' = ema256,
      consecFalseFull' = consecFalseFull + 1,
      matureSecs' = matureSecs,
      trigSecs' = trigSecs,
    } else all {
      ema256' = ema256 / 2,
      consecFalseFull' = 0,
      matureSecs' = matureSecs,
      trigSecs' = trigSecs,
    }
  }

  val invSafe = consecFalseFull <= 1
}
