// Protocol / Protocol: POSIX `posix_spawn` + `waitid(WNOWAIT)` PID-Reuse ABA
// Immunity & Dual-Stack IPv4/IPv6 Single-Pointer Immutable UDP Peer Cache Model
module fiber_io_process_waitid_and_ipv6_cache {

  // OS-level lifecycle of the spawned PID slot:
  //   0 = ALIVE, 1 = ZOMBIE (exited, unreaped -> OS CANNOT recycle PID!),
  //   2 = REAPED (waitpid completed), 3 = RECYCLED (OS reassigned PID to unrelated process!)
  var osPidState: int
  var procState: int      // 0 = RUNNING, 1 = REAPED (guarded by procLock)
  var procLock: int       // 0 = unlocked, 1 = locked by reaper, 2 = locked by killer
  var waitidDone: bool    // true after blocking waitid(P_PID, pid, WEXITED|WNOWAIT) returns
  var reapCount: int      // number of waitpid(WNOHANG) reaps performed
  var staleKillCount: int // kills delivered to RECYCLED unrelated process (MUST stay 0!)
  var promiseDone: bool
  var promiseCode: int
  var exitCode: int

  // Dual-stack IPv4/IPv6 immutable single-pointer peer cache:
  // Tuple (af, key, strTag) where invariant is: af == key && key == strTag (no family/addr tear!)
  var cacheAf: int
  var cacheKey: int
  var cacheStr: int
  var tornReadCount: int

  action init = all {
    osPidState' = 0,
    procState' = 0,
    procLock' = 0,
    waitidDone' = false,
    reapCount' = 0,
    staleKillCount' = 0,
    promiseDone' = false,
    promiseCode' = -1,
    exitCode' = 42,
    cacheAf' = 4,
    cacheKey' = 4,
    cacheStr' = 4,
    tornReadCount' = 0,
  }

  // Child exits in kernel -> becomes ZOMBIE (PID still pinned by OS until waitpid!)
  action childExit = all {
    osPidState == 0,
    osPidState' = 1,
    procState' = procState, procLock' = procLock, waitidDone' = waitidDone,
    reapCount' = reapCount, staleKillCount' = staleKillCount,
    promiseDone' = promiseDone, promiseCode' = promiseCode, exitCode' = exitCode,
    cacheAf' = cacheAf, cacheKey' = cacheKey, cacheStr' = cacheStr, tornReadCount' = tornReadCount,
  }

  // OS may recycle PID ONLY AFTER it has been reaped (osPidState == 2)
  action osRecyclePid = all {
    osPidState == 2,
    osPidState' = 3,
    procState' = procState, procLock' = procLock, waitidDone' = waitidDone,
    reapCount' = reapCount, staleKillCount' = staleKillCount,
    promiseDone' = promiseDone, promiseCode' = promiseCode, exitCode' = exitCode,
    cacheAf' = cacheAf, cacheKey' = cacheKey, cacheStr' = cacheStr, tornReadCount' = tornReadCount,
  }

  // Background blocking reaper: waitid(P_PID, pid, &si, WEXITED | WNOWAIT) observes ZOMBIE without reaping
  action reaperWaitid = all {
    not(waitidDone),
    osPidState == 1,
    waitidDone' = true,
    osPidState' = osPidState, procState' = procState, procLock' = procLock,
    reapCount' = reapCount, staleKillCount' = staleKillCount,
    promiseDone' = promiseDone, promiseCode' = promiseCode, exitCode' = exitCode,
    cacheAf' = cacheAf, cacheKey' = cacheKey, cacheStr' = cacheStr, tornReadCount' = tornReadCount,
  }

  // Reaper acquires procLock after waitid(WNOWAIT)
  action reaperLock = all {
    waitidDone,
    procState == 0,
    procLock == 0,
    procLock' = 1,
    osPidState' = osPidState, procState' = procState, waitidDone' = waitidDone,
    reapCount' = reapCount, staleKillCount' = staleKillCount,
    promiseDone' = promiseDone, promiseCode' = promiseCode, exitCode' = exitCode,
    cacheAf' = cacheAf, cacheKey' = cacheKey, cacheStr' = cacheStr, tornReadCount' = tornReadCount,
  }

  // Reaper marks procState = REAPED, calls waitpid(WNOHANG) -> osPidState = 2, unlocks, delivers promise
  action reaperReapAndUnlock = all {
    procLock == 1,
    procState == 0,
    osPidState == 1,
    procState' = 1,
    osPidState' = 2,
    reapCount' = reapCount + 1,
    procLock' = 0,
    promiseDone' = true,
    promiseCode' = exitCode,
    waitidDone' = waitidDone, staleKillCount' = staleKillCount, exitCode' = exitCode,
    cacheAf' = cacheAf, cacheKey' = cacheKey, cacheStr' = cacheStr, tornReadCount' = tornReadCount,
  }

  // fiber-process-kill! acquires procLock
  action killerLock = all {
    procLock == 0,
    procLock' = 2,
    osPidState' = osPidState, procState' = procState, waitidDone' = waitidDone,
    reapCount' = reapCount, staleKillCount' = staleKillCount,
    promiseDone' = promiseDone, promiseCode' = promiseCode, exitCode' = exitCode,
    cacheAf' = cacheAf, cacheKey' = cacheKey, cacheStr' = cacheStr, tornReadCount' = tornReadCount,
  }

  // fiber-process-kill! checks procState == RUNNING under lock before calling kill(pid, sig)
  action killerExecAndUnlock = all {
    procLock == 2,
    procLock' = 0,
    staleKillCount' = if (procState == 0 and osPidState == 3) staleKillCount + 1 else staleKillCount,
    // If child was ALIVE and killed by SIGKILL, it transitions to ZOMBIE
    osPidState' = if (procState == 0 and osPidState == 0) 1 else osPidState,
    procState' = procState, waitidDone' = waitidDone, reapCount' = reapCount,
    promiseDone' = promiseDone, promiseCode' = promiseCode, exitCode' = exitCode,
    cacheAf' = cacheAf, cacheKey' = cacheKey, cacheStr' = cacheStr, tornReadCount' = tornReadCount,
  }

  // Atomic single-pointer immutable peer-cache publish (AF_INET=4 or AF_INET6=6)
  action publishPeerCacheV4 = all {
    cacheAf' = 4,
    cacheKey' = 4,
    cacheStr' = 4,
    osPidState' = osPidState, procState' = procState, procLock' = procLock,
    waitidDone' = waitidDone, reapCount' = reapCount, staleKillCount' = staleKillCount,
    promiseDone' = promiseDone, promiseCode' = promiseCode, exitCode' = exitCode,
    tornReadCount' = tornReadCount,
  }

  action publishPeerCacheV6 = all {
    cacheAf' = 6,
    cacheKey' = 6,
    cacheStr' = 6,
    osPidState' = osPidState, procState' = procState, procLock' = procLock,
    waitidDone' = waitidDone, reapCount' = reapCount, staleKillCount' = staleKillCount,
    promiseDone' = promiseDone, promiseCode' = promiseCode, exitCode' = exitCode,
    tornReadCount' = tornReadCount,
  }

  action readPeerCache = all {
    tornReadCount' = if (cacheAf != cacheKey or cacheKey != cacheStr) tornReadCount + 1 else tornReadCount,
    osPidState' = osPidState, procState' = procState, procLock' = procLock,
    waitidDone' = waitidDone, reapCount' = reapCount, staleKillCount' = staleKillCount,
    promiseDone' = promiseDone, promiseCode' = promiseCode, exitCode' = exitCode,
    cacheAf' = cacheAf, cacheKey' = cacheKey, cacheStr' = cacheStr,
  }

  action step = any {
    childExit,
    osRecyclePid,
    reaperWaitid,
    reaperLock,
    reaperReapAndUnlock,
    killerLock,
    killerExecAndUnlock,
    publishPeerCacheV4,
    publishPeerCacheV6,
    readPeerCache,
  }

  val noStalePidKillInv = staleKillCount == 0
  val singleReapInv = reapCount <= 1
  val reapedSyncInv = (osPidState >= 2) == (procState == 1)
  val promiseExactInv = promiseDone implies (procState == 1 and reapCount == 1 and promiseCode == exitCode)
  val ipv6CacheNoTearInv = (tornReadCount == 0) and (cacheAf == cacheKey) and (cacheKey == cacheStr)

  val allInv = noStalePidKillInv and singleReapInv and reapedSyncInv and promiseExactInv and ipv6CacheNoTearInv

  run killVsReapRecycleAbaImmuneTest = {
    init
      .then(childExit)
      .then(reaperWaitid)
      // Killer acquires lock AFTER child exited (ZOMBIE) and AFTER waitid(WNOWAIT), BEFORE reap:
      // OS still pins zombie PID -> safe!
      .then(killerLock)
      .then(killerExecAndUnlock)
      // Now reaper reaps under lock, OS immediately recycles PID to unrelated process
      .then(reaperLock)
      .then(reaperReapAndUnlock)
      .then(osRecyclePid)
      // Delayed killer arrives after OS recycled PID -> sees procState == REAPED -> skips kill(2)!
      .then(killerLock)
      .then(killerExecAndUnlock)
      .then(all {
        assert(allInv),
        assert(staleKillCount == 0),
        assert(reapCount == 1),
        assert(promiseDone and promiseCode == 42),
        init,
      })
  }

  run killAliveThenReapTest = {
    init
      .then(killerLock)
      .then(killerExecAndUnlock)
      .then(reaperWaitid)
      .then(reaperLock)
      .then(reaperReapAndUnlock)
      .then(all {
        assert(allInv),
        assert(osPidState == 2),
        assert(promiseDone),
        init,
      })
  }

  run dualStackIpv6PeerCacheTest = {
    init
      .then(publishPeerCacheV6)
      .then(readPeerCache)
      .then(publishPeerCacheV4)
      .then(readPeerCache)
      .then(all {
        assert(allInv),
        assert(tornReadCount == 0),
        init,
      })
  }
}
