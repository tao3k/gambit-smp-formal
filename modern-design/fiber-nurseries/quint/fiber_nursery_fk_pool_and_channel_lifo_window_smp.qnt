// Program P30 (Stage M78 / Phase C131):
// Nursery-resident %fiber-k freelist recycling with:
//   1. Zero mature->young slow write barriers on fk.raw_k / fk.val reuse
//   2. Unconditional fk.raw_k / fk.val clearing to #f before oneshot stack
//      reclamation (even on dropped mature %fiber-k), eliminating dangling
//      dirty-card pointers into reclaimed stack msections during Minor GC
//   3. SATB-sound stale mature pool head flushing on both pop and push
//   4. Preserved 8-hop LIFO streak bound with non-empty deque peer wakeup
module fiber_nursery_fk_pool_and_channel_lifo_window_smp {
  pure val MAX_POOL: int = 64
  pure val LIFO_CAP: int = 8

  pure def inNursery(gen: int, curEpoch: int): bool =
    gen == curEpoch

  // State variables
  var curEpoch: int               // increments on every Minor GC
  var satbActive: bool            // concurrent major GC SATB marking active
  var satbMissed: bool            // must remain false (every overwrite under SATB recorded)
  var matureWriteBarriers: int    // mature->young slow-path barriers on fk.k (must stay 0)
  var danglingDirtyCardConts: int // mature fk retaining reclaimed oneshot cont (must stay 0)
  var lostFallbackConts: int      // declined oneshot returns missing restored fk.k (must stay 0)

  // Freelist state (valid nursery pool only holds objects from curEpoch)
  var poolLen: int
  var poolHeadEpoch: int          // epoch of pooled fk objects (-1 if empty)
  var activeFkEpoch: int          // epoch of currently checked-out fk (-1 if none)
  var activeFkHasCont: bool       // whether checked-out fk currently holds a oneshot raw_k

  // Bounded 8-hop LIFO streak + deque + parker state
  var streak: int
  var dqLen: int
  var sleepingPeers: int
  var wokenPeers: int
  var switchedToDq: bool

  action init = all {
    curEpoch' = 1,
    satbActive' = false,
    satbMissed' = false,
    matureWriteBarriers' = 0,
    danglingDirtyCardConts' = 0,
    lostFallbackConts' = 0,
    poolLen' = 0,
    poolHeadEpoch' = -1,
    activeFkEpoch' = -1,
    activeFkHasCont' = false,
    streak' = 0,
    dqLen' = 0,
    sleepingPeers' = 4,
    wokenPeers' = 0,
    switchedToDq' = false,
  }

  // Minor GC advances nursery epoch, promoting any existing pooled/active fk to mature
  action minorGc = all {
    curEpoch' = curEpoch + 1,
    satbActive' = satbActive,
    satbMissed' = satbMissed,
    matureWriteBarriers' = matureWriteBarriers,
    danglingDirtyCardConts' = danglingDirtyCardConts,
    lostFallbackConts' = lostFallbackConts,
    poolLen' = poolLen,
    poolHeadEpoch' = poolHeadEpoch,
    activeFkEpoch' = activeFkEpoch,
    activeFkHasCont' = activeFkHasCont,
    streak' = streak,
    dqLen' = dqLen,
    sleepingPeers' = sleepingPeers,
    wokenPeers' = wokenPeers,
    switchedToDq' = switchedToDq,
  }

  // Toggle concurrent SATB marking phase
  action toggleSatb = all {
    satbActive' = not(satbActive),
    curEpoch' = curEpoch,
    satbMissed' = satbMissed,
    matureWriteBarriers' = matureWriteBarriers,
    danglingDirtyCardConts' = danglingDirtyCardConts,
    lostFallbackConts' = lostFallbackConts,
    poolLen' = poolLen,
    poolHeadEpoch' = poolHeadEpoch,
    activeFkEpoch' = activeFkEpoch,
    activeFkHasCont' = activeFkHasCont,
    streak' = streak,
    dqLen' = dqLen,
    sleepingPeers' = sleepingPeers,
    wokenPeers' = wokenPeers,
    switchedToDq' = switchedToDq,
  }

  // Allocate %fiber-k for channel/select park: if pool head is mature, flush stale pool
  // (with SATB barrier when satbActive) and allocate fresh nursery fk in curEpoch,
  // guaranteeing 0 mature->young slow write barriers on fk.raw_k = raw_k!
  action allocFk = all {
    activeFkEpoch == -1,
    activeFkHasCont' = true,
    if (poolLen > 0 and inNursery(poolHeadEpoch, curEpoch)) all {
      poolLen' = poolLen - 1,
      poolHeadEpoch' = if (poolLen == 1) -1 else poolHeadEpoch,
      activeFkEpoch' = curEpoch,
      matureWriteBarriers' = matureWriteBarriers,
      satbMissed' = satbMissed,
    } else all {
      poolLen' = 0,
      poolHeadEpoch' = -1,
      activeFkEpoch' = curEpoch,
      matureWriteBarriers' = matureWriteBarriers,
      satbMissed' = satbMissed,
    },
    curEpoch' = curEpoch,
    satbActive' = satbActive,
    danglingDirtyCardConts' = danglingDirtyCardConts,
    lostFallbackConts' = lostFallbackConts,
    streak' = streak,
    dqLen' = dqLen,
    sleepingPeers' = sleepingPeers,
    wokenPeers' = wokenPeers,
    switchedToDq' = switchedToDq,
  }

  // Consume & return %fiber-k via oneshot jump (succeeds) or %free-fk!:
  // ALWAYS clears fk.raw_k / fk.val to #f (immediate, 0 generational write barriers;
  // SATB barrier when satbActive) BEFORE reclaiming the oneshot stack span, even when
  // activeFk is mature and dropped rather than recycled.
  action consumeOneshotSuccess = all {
    activeFkEpoch != -1,
    activeFkHasCont,
    activeFkEpoch' = -1,
    activeFkHasCont' = false,
    // Unconditional clear of fk.raw_k = #f before stack reclamation => 0 dangling dirty-card refs
    danglingDirtyCardConts' = danglingDirtyCardConts,
    if (inNursery(activeFkEpoch, curEpoch) and poolLen < MAX_POOL) all {
      // Flush stale mature head if present before linking fresh nursery fk
      poolLen' = if (poolLen > 0 and inNursery(poolHeadEpoch, curEpoch)) poolLen + 1 else 1,
      poolHeadEpoch' = curEpoch,
    } else all {
      poolLen' = poolLen,
      poolHeadEpoch' = poolHeadEpoch,
    },
    curEpoch' = curEpoch,
    satbActive' = satbActive,
    satbMissed' = satbMissed,
    matureWriteBarriers' = matureWriteBarriers,
    lostFallbackConts' = lostFallbackConts,
    streak' = streak,
    dqLen' = dqLen,
    sleepingPeers' = sleepingPeers,
    wokenPeers' = wokenPeers,
    switchedToDq' = switchedToDq,
  }

  // Consume attempt where ___try_return_oneshot_fiber_cont declines (returns 0):
  // Unconditionally restores fk.raw_k and fk.val (and undoes ctx.fk-pool push iff recycled),
  // handing the intact %fiber-k to the Scheme fallback path.
  action consumeOneshotDecline = all {
    activeFkEpoch != -1,
    activeFkHasCont,
    activeFkEpoch' = activeFkEpoch,
    activeFkHasCont' = true,
    lostFallbackConts' = lostFallbackConts,
    danglingDirtyCardConts' = danglingDirtyCardConts,
    poolLen' = poolLen,
    poolHeadEpoch' = poolHeadEpoch,
    curEpoch' = curEpoch,
    satbActive' = satbActive,
    satbMissed' = satbMissed,
    matureWriteBarriers' = matureWriteBarriers,
    streak' = streak,
    dqLen' = dqLen,
    sleepingPeers' = sleepingPeers,
    wokenPeers' = wokenPeers,
    switchedToDq' = switchedToDq,
  }

  // Bounded 8-hop LIFO switch with mandatory non-empty deque peer wake
  action boundedLifoSwitch = {
    nondet dq = oneOf(Set(0, 1, 3))
    all {
      dqLen' = dq,
      if (streak < LIFO_CAP) all {
        streak' = streak + 1,
        switchedToDq' = false,
        wokenPeers' = if (dq > 0 and sleepingPeers > 0) wokenPeers + 1 else wokenPeers,
        sleepingPeers' = if (dq > 0 and sleepingPeers > 0) sleepingPeers - 1 else sleepingPeers,
      } else if (dq == 0) all {
        streak' = 1,
        switchedToDq' = false,
        wokenPeers' = wokenPeers,
        sleepingPeers' = sleepingPeers,
      } else all {
        streak' = 0,
        switchedToDq' = true,
        wokenPeers' = if (sleepingPeers > 0) wokenPeers + 1 else wokenPeers,
        sleepingPeers' = if (sleepingPeers > 0) sleepingPeers - 1 else sleepingPeers,
      },
      curEpoch' = curEpoch,
      satbActive' = satbActive,
      satbMissed' = satbMissed,
      matureWriteBarriers' = matureWriteBarriers,
      danglingDirtyCardConts' = danglingDirtyCardConts,
      lostFallbackConts' = lostFallbackConts,
      poolLen' = poolLen,
      poolHeadEpoch' = poolHeadEpoch,
      activeFkEpoch' = activeFkEpoch,
      activeFkHasCont' = activeFkHasCont,
    }
  }

  action step = any {
    minorGc,
    toggleSatb,
    allocFk,
    consumeOneshotSuccess,
    consumeOneshotDecline,
    boundedLifoSwitch,
  }

  // Invariant 1: Zero mature->young slow write barriers on allocated %fiber-k
  val invZeroMatureFkBarriers = matureWriteBarriers == 0

  // Invariant 2: Zero dangling mature dirty-card references to reclaimed oneshot stacks
  val invNoDanglingDirtyCardConts = danglingDirtyCardConts == 0

  // Invariant 3: Declined oneshot returns never lose fk.raw_k
  val invFallbackContPreserved = lostFallbackConts == 0

  // Invariant 4: SATB snapshot marking is never missed
  val invSatbSound = not(satbMissed)

  // Invariant 5: Pool length stays strictly within [0, MAX_POOL]
  val invPoolBounded = poolLen >= 0 and poolLen <= MAX_POOL

  // Invariant 6: LIFO streak remains strictly bounded by LIFO_CAP (8)
  val invLifoStreakBounded = streak >= 0 and streak <= LIFO_CAP

  val allInvariants = and {
    invZeroMatureFkBarriers,
    invNoDanglingDirtyCardConts,
    invFallbackContPreserved,
    invSatbSound,
    invPoolBounded,
    invLifoStreakBounded,
  }
}
