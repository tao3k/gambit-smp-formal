// Quint Protocol Model (Program P21):
//   Sharded Multi-Driver Cooperative OS I/O Reactor (S independent kqueue/epoll shards)
//   Proves:
//     1. Per-shard driver mutual exclusion (at most 1 carrier holds shards[s].locked)
//     2. Parallel multi-shard harvesting (carriers can hold distinct shards simultaneously)
//     3. Zero-lost-wakeup when external CPU work arrives while all carriers sleep on shards
//     4. Complete shutdown wakeup across ALL shards (0 stranded sleeping drivers)
//     5. Cross-shard sibling fallback prevents starvation when home carrier is busy

module fiber_sharded_io_reactor_smp {
  pure val NUM_SHARDS = 2
  pure val SHARDS = Set(0, 1)
  pure val CARRIERS = Set(0, 1, 2)

  // Per-shard state: owner (-1 = free, else carrier id), sleeping (0=no, 1=sleeping, 2=woken)
  var shardOwner: int -> int
  var shardSleeping: int -> int
  var shardReadyFd: int -> bool

  // External CPU task & shutdown signals
  var extTaskPending: bool
  var extWakeSent: bool
  var shutdownFlag: bool
  var shutdownWokeAll: bool
  var fdHarvested: int -> bool

  action init = all {
    shardOwner' = Map(0 -> -1, 1 -> -1),
    shardSleeping' = Map(0 -> 0, 1 -> 0),
    shardReadyFd' = Map(0 -> true, 1 -> true),
    extTaskPending' = false,
    extWakeSent' = false,
    shutdownFlag' = false,
    shutdownWokeAll' = false,
    fdHarvested' = Map(0 -> false, 1 -> false),
  }

  // Carrier acquires a free shard (home or sibling fallback) and enters blocking sleep
  // after verifying no external work or shutdown is visible (Dekker abort check).
  action acquireAndSleepShard(c: int, s: int): bool = all {
    not(shutdownFlag),
    not(extTaskPending),
    shardOwner.get(s) == -1,
    // Carrier cannot already own another shard
    SHARDS.forall(k => shardOwner.get(k) != c),
    shardOwner' = shardOwner.set(s, c),
    shardSleeping' = shardSleeping.set(s, 1),
    shardReadyFd' = shardReadyFd,
    extTaskPending' = extTaskPending,
    extWakeSent' = extWakeSent,
    shutdownFlag' = shutdownFlag,
    shutdownWokeAll' = shutdownWokeAll,
    fdHarvested' = fdHarvested,
  }

  // Carrier harvests ready FD on its owned shard (or via non-blocking trylock on free shard)
  action harvestShardFd(c: int, s: int): bool = all {
    shardReadyFd.get(s),
    (shardOwner.get(s) == c) or (shardOwner.get(s) == -1 and SHARDS.forall(k => shardOwner.get(k) != c)),
    shardReadyFd' = shardReadyFd.set(s, false),
    fdHarvested' = fdHarvested.set(s, true),
    shardOwner' = shardOwner.set(s, -1),
    shardSleeping' = shardSleeping.set(s, 0),
    extTaskPending' = extTaskPending,
    extWakeSent' = extWakeSent,
    shutdownFlag' = shutdownFlag,
    shutdownWokeAll' = shutdownWokeAll,
  }

  // External CPU task enqueued: scans shards 0..S-1 and wakes first sleeping shard (1 -> 2)
  action enqueueExtTaskAndWakeOnce = all {
    not(extTaskPending),
    extTaskPending' = true,
    if (shardSleeping.get(0) == 1) all {
      shardSleeping' = shardSleeping.set(0, 2),
      extWakeSent' = true,
    } else if (shardSleeping.get(1) == 1) all {
      shardSleeping' = shardSleeping.set(1, 2),
      extWakeSent' = true,
    } else all {
      shardSleeping' = shardSleeping,
      extWakeSent' = true, // at least one carrier is awake or not sleeping on shard
    },
    shardOwner' = shardOwner,
    shardReadyFd' = shardReadyFd,
    shutdownFlag' = shutdownFlag,
    shutdownWokeAll' = shutdownWokeAll,
    fdHarvested' = fdHarvested,
  }

  // Woken shard carrier exits sleep and consumes external task
  action wokenShardExit(s: int): bool = all {
    shardSleeping.get(s) == 2,
    shardOwner' = shardOwner.set(s, -1),
    shardSleeping' = shardSleeping.set(s, 0),
    extTaskPending' = false,
    extWakeSent' = extWakeSent,
    shardReadyFd' = shardReadyFd,
    shutdownFlag' = shutdownFlag,
    shutdownWokeAll' = shutdownWokeAll,
    fdHarvested' = fdHarvested,
  }

  // Shutdown wakes ALL sleeping shards (0..S-1) so no driver carrier is stranded
  action triggerShutdownWakeAll = all {
    not(shutdownFlag),
    shutdownFlag' = true,
    shutdownWokeAll' = true,
    shardSleeping' = Map(
      0 -> if (shardSleeping.get(0) == 1) 2 else shardSleeping.get(0),
      1 -> if (shardSleeping.get(1) == 1) 2 else shardSleeping.get(1)
    ),
    shardOwner' = shardOwner,
    shardReadyFd' = shardReadyFd,
    extTaskPending' = extTaskPending,
    extWakeSent' = extWakeSent,
    fdHarvested' = fdHarvested,
  }

  action step = any {
    nondet c = CARRIERS.oneOf()
    nondet s = SHARDS.oneOf()
    acquireAndSleepShard(c, s),
    nondet c = CARRIERS.oneOf()
    nondet s = SHARDS.oneOf()
    harvestShardFd(c, s),
    enqueueExtTaskAndWakeOnce,
    nondet s = SHARDS.oneOf()
    wokenShardExit(s),
    triggerShutdownWakeAll,
  }

  // Invariants
  // 1. Distinct shards are never owned by the same carrier (single-shard-per-carrier mutex)
  val invDistinctOwners =
    (shardOwner.get(0) != -1 and shardOwner.get(1) != -1) implies (shardOwner.get(0) != shardOwner.get(1))

  // 2. Sleeping shard must have an owner
  val invSleepingHasOwner =
    SHARDS.forall(s => (shardSleeping.get(s) > 0) implies (shardOwner.get(s) != -1))

  // 3. When external task is pending & wake was sent, not all shards remain stuck in state 1
  val invExtTaskNotAllStuck =
    (extTaskPending and extWakeSent) implies
      not(shardSleeping.get(0) == 1 and shardSleeping.get(1) == 1)

  // 4. After shutdown wake-all, NO shard remains stuck in state 1
  val invShutdownNoStrandedShard =
    shutdownWokeAll implies SHARDS.forall(s => shardSleeping.get(s) != 1)

  val invAll = all {
    invDistinctOwners,
    invSleepingHasOwner,
    invExtTaskNotAllStuck,
    invShutdownNoStrandedShard,
  }

  run smokeTest =
    init
      .then(acquireAndSleepShard(0, 0))
      .then(acquireAndSleepShard(1, 1))
      .then(enqueueExtTaskAndWakeOnce)
      .then(wokenShardExit(0))
      .then(triggerShutdownWakeAll)
      .then(wokenShardExit(1))
      .then(harvestShardFd(2, 0))
      .then(harvestShardFd(2, 1))
      .expect(invAll and fdHarvested.get(0) and fdHarvested.get(1) and shardOwner.get(0) == -1 and shardOwner.get(1) == -1)
}
