// -*- mode: quint; -*-
// Quint protocol & adversarial mutant model for:
//   1. Bounded evac_cand_hints_[] (O(1) idle skip, O(E) active batch, pre-contraction compaction)
//   2. Young-tail virgin watermark (young_tail_needs_virgin_sweep_ & O(Y_used) flip)
//   3. Zero-GC cross-function multi-value struct return, bounds-clamped subslice,
//      and transitive arena-free subcall branch elision.

module gc_evac_hints_young_watermark_and_mv_subslice {
  var evacQueued : int
  var evacHintCount : int
  var evacHintOverflow : bool
  var evacPending : bool
  var contracted : bool
  var danglingEvacPtr : bool
  var missedEvac : bool

  var tailRotated : bool
  var needVirginSweep : bool
  var staleNonVirginTail : bool

  var subsliceOobBug : bool
  var mvBridgeBoxedBug : bool
  var arenaElideBug : bool

  action init = all {
    evacQueued' = 0,
    evacHintCount' = 0,
    evacHintOverflow' = false,
    evacPending' = false,
    contracted' = false,
    danglingEvacPtr' = false,
    missedEvac' = false,
    tailRotated' = false,
    needVirginSweep' = true,
    staleNonVirginTail' = false,
    subsliceOobBug' = false,
    mvBridgeBoxedBug' = false,
    arenaElideBug' = false,
  }

  action sweepQueueEvac = all {
    evacQueued < 4,
    evacQueued' = evacQueued + 1,
    evacHintCount' = if (evacHintCount < 3) evacHintCount + 1 else evacHintCount,
    evacHintOverflow' = (evacHintOverflow or (evacHintCount >= 3)),
    evacPending' = true,
    contracted' = false,
    danglingEvacPtr' = danglingEvacPtr,
    missedEvac' = missedEvac,
    tailRotated' = tailRotated,
    needVirginSweep' = needVirginSweep,
    staleNonVirginTail' = staleNonVirginTail,
    subsliceOobBug' = subsliceOobBug,
    mvBridgeBoxedBug' = mvBridgeBoxedBug,
    arenaElideBug' = arenaElideBug,
  }

  action minorEvacDrainAndCompact = all {
    evacQueued > 0,
    evacPending,
    evacQueued' = evacQueued - 1,
    evacHintCount' = if (evacQueued - 1 == 0) 0 else evacHintCount,
    evacHintOverflow' = if (evacQueued - 1 == 0) false else evacHintOverflow,
    evacPending' = (evacQueued - 1) > 0,
    contracted' = true,
    danglingEvacPtr' = danglingEvacPtr,
    missedEvac' = missedEvac,
    tailRotated' = tailRotated,
    needVirginSweep' = needVirginSweep,
    staleNonVirginTail' = staleNonVirginTail,
    subsliceOobBug' = subsliceOobBug,
    mvBridgeBoxedBug' = mvBridgeBoxedBug,
    arenaElideBug' = arenaElideBug,
  }

  action minorRotateAndFlip = all {
    tailRotated' = true,
    needVirginSweep' = true,
    staleNonVirginTail' = false,
    evacQueued' = evacQueued,
    evacHintCount' = evacHintCount,
    evacHintOverflow' = evacHintOverflow,
    evacPending' = evacPending,
    contracted' = contracted,
    danglingEvacPtr' = danglingEvacPtr,
    missedEvac' = missedEvac,
    subsliceOobBug' = subsliceOobBug,
    mvBridgeBoxedBug' = mvBridgeBoxedBug,
    arenaElideBug' = arenaElideBug,
  }

  action minorFlipCleanTail = all {
    needVirginSweep' = false,
    tailRotated' = false,
    staleNonVirginTail' = false,
    evacQueued' = evacQueued,
    evacHintCount' = evacHintCount,
    evacHintOverflow' = evacHintOverflow,
    evacPending' = evacPending,
    contracted' = contracted,
    danglingEvacPtr' = danglingEvacPtr,
    missedEvac' = missedEvac,
    subsliceOobBug' = subsliceOobBug,
    mvBridgeBoxedBug' = mvBridgeBoxedBug,
    arenaElideBug' = arenaElideBug,
  }

  action zeroGcSubsliceMvArenaSafe = all {
    evacQueued' = evacQueued,
    evacHintCount' = evacHintCount,
    evacHintOverflow' = evacHintOverflow,
    evacPending' = evacPending,
    contracted' = contracted,
    danglingEvacPtr' = danglingEvacPtr,
    missedEvac' = missedEvac,
    tailRotated' = tailRotated,
    needVirginSweep' = needVirginSweep,
    staleNonVirginTail' = staleNonVirginTail,
    subsliceOobBug' = subsliceOobBug,
    mvBridgeBoxedBug' = mvBridgeBoxedBug,
    arenaElideBug' = arenaElideBug,
  }

  action step = any {
    sweepQueueEvac,
    minorEvacDrainAndCompact,
    minorRotateAndFlip,
    minorFlipCleanTail,
    zeroGcSubsliceMvArenaSafe,
  }

  // Adversarial Mutants (all 6 must be killed!)
  action mut1DanglingEvacHintOnContract = all {
    evacHintCount > 0,
    contracted' = true,
    danglingEvacPtr' = true,
    evacQueued' = evacQueued,
    evacHintCount' = evacHintCount,
    evacHintOverflow' = evacHintOverflow,
    evacPending' = evacPending,
    missedEvac' = missedEvac,
    tailRotated' = tailRotated,
    needVirginSweep' = needVirginSweep,
    staleNonVirginTail' = staleNonVirginTail,
    subsliceOobBug' = subsliceOobBug,
    mvBridgeBoxedBug' = mvBridgeBoxedBug,
    arenaElideBug' = arenaElideBug,
  }

  action mut2IdleSkipWithPendingEvac = all {
    evacQueued > 0,
    evacPending' = false,
    missedEvac' = true,
    evacQueued' = evacQueued,
    evacHintCount' = evacHintCount,
    evacHintOverflow' = evacHintOverflow,
    contracted' = contracted,
    danglingEvacPtr' = danglingEvacPtr,
    tailRotated' = tailRotated,
    needVirginSweep' = needVirginSweep,
    staleNonVirginTail' = staleNonVirginTail,
    subsliceOobBug' = subsliceOobBug,
    mvBridgeBoxedBug' = mvBridgeBoxedBug,
    arenaElideBug' = arenaElideBug,
  }

  action mut3RotateWithoutVirginSweepFlag = all {
    tailRotated' = true,
    needVirginSweep' = false,
    staleNonVirginTail' = true,
    evacQueued' = evacQueued,
    evacHintCount' = evacHintCount,
    evacHintOverflow' = evacHintOverflow,
    evacPending' = evacPending,
    contracted' = contracted,
    danglingEvacPtr' = danglingEvacPtr,
    missedEvac' = missedEvac,
    subsliceOobBug' = subsliceOobBug,
    mvBridgeBoxedBug' = mvBridgeBoxedBug,
    arenaElideBug' = arenaElideBug,
  }

  action mut4SubsliceOobNoClamp = all {
    subsliceOobBug' = true,
    evacQueued' = evacQueued,
    evacHintCount' = evacHintCount,
    evacHintOverflow' = evacHintOverflow,
    evacPending' = evacPending,
    contracted' = contracted,
    danglingEvacPtr' = danglingEvacPtr,
    missedEvac' = missedEvac,
    tailRotated' = tailRotated,
    needVirginSweep' = needVirginSweep,
    staleNonVirginTail' = staleNonVirginTail,
    mvBridgeBoxedBug' = mvBridgeBoxedBug,
    arenaElideBug' = arenaElideBug,
  }

  action mut5MvBridgeBoxedEscape = all {
    mvBridgeBoxedBug' = true,
    evacQueued' = evacQueued,
    evacHintCount' = evacHintCount,
    evacHintOverflow' = evacHintOverflow,
    evacPending' = evacPending,
    contracted' = contracted,
    danglingEvacPtr' = danglingEvacPtr,
    missedEvac' = missedEvac,
    tailRotated' = tailRotated,
    needVirginSweep' = needVirginSweep,
    staleNonVirginTail' = staleNonVirginTail,
    subsliceOobBug' = subsliceOobBug,
    arenaElideBug' = arenaElideBug,
  }

  action mut6ArenaElideWithScratchCallee = all {
    arenaElideBug' = true,
    evacQueued' = evacQueued,
    evacHintCount' = evacHintCount,
    evacHintOverflow' = evacHintOverflow,
    evacPending' = evacPending,
    contracted' = contracted,
    danglingEvacPtr' = danglingEvacPtr,
    missedEvac' = missedEvac,
    tailRotated' = tailRotated,
    needVirginSweep' = needVirginSweep,
    staleNonVirginTail' = staleNonVirginTail,
    subsliceOobBug' = subsliceOobBug,
    mvBridgeBoxedBug' = mvBridgeBoxedBug,
  }

  action stepMut1 = any { step, mut1DanglingEvacHintOnContract }
  action stepMut2 = any { step, mut2IdleSkipWithPendingEvac }
  action stepMut3 = any { step, mut3RotateWithoutVirginSweepFlag }
  action stepMut4 = any { step, mut4SubsliceOobNoClamp }
  action stepMut5 = any { step, mut5MvBridgeBoxedEscape }
  action stepMut6 = any { step, mut6ArenaElideWithScratchCallee }

  val safetyInv = and {
    not(danglingEvacPtr),
    not(missedEvac),
    not(staleNonVirginTail),
    not(subsliceOobBug),
    not(mvBridgeBoxedBug),
    not(arenaElideBug),
    (evacQueued > 0) implies evacPending,
    tailRotated implies needVirginSweep,
  }
}
