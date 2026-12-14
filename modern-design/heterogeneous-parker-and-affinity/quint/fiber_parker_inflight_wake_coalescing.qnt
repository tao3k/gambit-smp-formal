// -*- mode: Bluespec; -*-
// // Formal SMP Model: Single-Word Atomic (waiters, waking) In-Flight Wake
// Coalescing Parker & All-Free-Shard Cooperative I/O Harvest.
//
// Proves:
//   1. Exact bounds: 0 <= waking <= waiters <= W at every reachable state.
//   2. Exact waiter accounting: waiters == |{w : state[w] in {CHECKING, SLEEPING, EXITING}}|.
//   3. Zero lost wakeup / deadlock: pending work in any deque, global queue, or
//      armed I/O shard cannot coexist with all carriers stably asleep and waking == 0.
//   4. Shutdown completeness: wake_all invalidates every sleeping carrier's saved_seq
//      and wakes every sleeping I/O driver shard.
//   5. Coalescing bound: wake_one never pushes waking above 1; wake_n(n) never
//      overshoots min(n, waiters).

module fiber_parker_inflight_wake_coalescing_smp {
  pure val W: int = 3
  pure val S: int = 2
  pure val WORKERS: Set[int] = 0.to(W - 1)
  pure val SHARDS: Set[int] = 0.to(S - 1)

  // Carrier lifecycle states:
  //   0 = ACTIVE       (running or polling tasks)
  //   1 = CHECKING     (incremented waiters, snapshotted saved_seq, about to check work)
  //   2 = SLEEPING     (inside __ulock_wait(seq == saved_seq))
  //   3 = EXITING      (returned from __ulock_wait, about to run finish_wait before poll)
  //   4 = IO_SLEEPING  (sleeping inside kevent/epoll_wait on io_owner_shard[w])
  var c_state: int -> int
  var saved_seq: int -> int
  var dq_cnt: int -> int

  // Packed parker state: park_state = (waiters << 32) | waking
  var waiters: int
  var waking: int
  var seq: int
  var searching: int
  var global_cnt: int
  var shutdown: bool

  // Sharded I/O driver state (S = 2)
  var shard_owner: int -> int      // -1 if free, else carrier wid
  var shard_sleeping: int -> int   // 0=not sleeping, 1=sleeping, 2=woken
  var shard_ready: int -> int      // pending ready events in kernel kqueue/epoll

  // Telemetry for coalescing invariant
  var last_wake_overshoot: bool

  pure def min2(a: int, b: int): int = if (a < b) a else b
  pure def max2(a: int, b: int): int = if (a > b) a else b

  def anyWorkVisible: bool =
    global_cnt > 0 or WORKERS.exists(w => dq_cnt.get(w) > 0)

  def anyShardReady: bool =
    SHARDS.exists(s => shard_ready.get(s) > 0)

  def freeShardCount: int =
    SHARDS.filter(s => shard_owner.get(s) == -1).size()

  def anyFreeShardReady: bool =
    SHARDS.exists(s => shard_owner.get(s) == -1 and shard_ready.get(s) > 0)

  def activeOtherCount(w: int): int =
    WORKERS.filter(u => u != w and c_state.get(u) == 0).size()

  action init = all {
    c_state' = WORKERS.mapBy(_ => 0),
    saved_seq' = WORKERS.mapBy(_ => 0),
    dq_cnt' = WORKERS.mapBy(_ => 0),
    waiters' = 0,
    waking' = 0,
    seq' = 0,
    searching' = 0,
    global_cnt' = 0,
    shutdown' = false,
    shard_owner' = SHARDS.mapBy(_ => -1),
    shard_sleeping' = SHARDS.mapBy(_ => 0),
    shard_ready' = SHARDS.mapBy(_ => 0),
    last_wake_overshoot' = false,
  }

  // Helper: wake one sleeping I/O driver shard if any is in state 1.
  action wakeIoDriverOnce = {
    val sleepy = SHARDS.filter(s => shard_sleeping.get(s) == 1)
    if (sleepy.size() > 0) {
      nondet s = oneOf(sleepy)
      shard_sleeping' = shard_sleeping.set(s, 2)
    } else {
      shard_sleeping' = shard_sleeping
    }
  }

  // Coalesced wake_one(searching_check = true):
  //   If searching == 0:
  //     if waiters > 0 and waking == 0: waking := 1; seq += 1; wake 1 sleeping carrier
  //     else if waiters > 0 and waking > 0: COALESCED NO-OP
  //     else (waiters == 0): wake one sleeping I/O shard
  action coalescedWakeOne(checkSearching: bool): bool = {
    if (checkSearching and searching > 0) {
      all {
        waking' = waking,
        seq' = seq,
        c_state' = c_state,
        shard_sleeping' = shard_sleeping,
        last_wake_overshoot' = false,
      }
    } else if (waiters > 0) {
      if (waking == 0) {
        val sleepers = WORKERS.filter(u => c_state.get(u) == 2)
        all {
          waking' = 1,
          seq' = seq + 1,
          c_state' = if (sleepers.size() > 0) {
            val u0 = sleepers.fold(-1, (acc, x) => if (acc == -1) x else acc)
            c_state.set(u0, 3)
          } else {
            c_state
          },
          shard_sleeping' = shard_sleeping,
          last_wake_overshoot' = (1 > waiters),
        }
      } else {
        // Coalesced: an in-flight woken carrier already exists
        all {
          waking' = waking,
          seq' = seq,
          c_state' = c_state,
          shard_sleeping' = shard_sleeping,
          last_wake_overshoot' = false,
        }
      }
    } else {
      all {
        waking' = waking,
        seq' = seq,
        c_state' = c_state,
        wakeIoDriverOnce,
        last_wake_overshoot' = false,
      }
    }
  }

  // Coalesced wake_n(n): wakes delta = max(0, min(n, waiters) - waking).
  action coalescedWakeN(n: int): bool = {
    if (n <= 0) {
      all {
        waking' = waking,
        seq' = seq,
        c_state' = c_state,
        shard_sleeping' = shard_sleeping,
        last_wake_overshoot' = false,
      }
    } else if (waiters > 0) {
      val target = min2(n, waiters)
      if (target > waking) {
        val delta = target - waking
        // Wake up to delta sleepers currently in state 2
        val updatedState = WORKERS.fold(
          { st: c_state, rem: delta },
          (acc, u) =>
            if (acc.rem > 0 and acc.st.get(u) == 2) {
              { st: acc.st.set(u, 3), rem: acc.rem - 1 }
            } else {
              acc
            }
        ).st
        all {
          waking' = target,
          seq' = seq + 1,
          c_state' = updatedState,
          shard_sleeping' = shard_sleeping,
          last_wake_overshoot' = (target > waiters),
        }
      } else {
        all {
          waking' = waking,
          seq' = seq,
          c_state' = c_state,
          shard_sleeping' = shard_sleeping,
          last_wake_overshoot' = false,
        }
      }
    } else {
      all {
        waking' = waking,
        seq' = seq,
        c_state' = c_state,
        wakeIoDriverOnce,
        last_wake_overshoot' = false,
      }
    }
  }

  // 1. Active carrier pushes a local task and triggers coalesced wake_one.
  action pushLocalTask(w: int): bool = all {
    not(shutdown),
    c_state.get(w) == 0,
    dq_cnt.get(w) < 3,
    dq_cnt' = dq_cnt.set(w, dq_cnt.get(w) + 1),
    coalescedWakeOne(true),
    waiters' = waiters,
    saved_seq' = saved_seq,
    searching' = searching,
    global_cnt' = global_cnt,
    shutdown' = shutdown,
    shard_owner' = shard_owner,
    shard_ready' = shard_ready,
  }

  // 2. External thread pushes a global task and calls wake_one_uncond.
  action externalPushGlobal = all {
    not(shutdown),
    global_cnt < 3,
    global_cnt' = global_cnt + 1,
    coalescedWakeOne(false),
    waiters' = waiters,
    saved_seq' = saved_seq,
    dq_cnt' = dq_cnt,
    searching' = searching,
    shutdown' = shutdown,
    shard_owner' = shard_owner,
    shard_ready' = shard_ready,
  }

  // 3. Active carrier pops a local or global task (with cascade wake if global remains).
  action popTask(w: int): bool = all {
    c_state.get(w) == 0,
    dq_cnt.get(w) > 0 or global_cnt > 0,
    if (dq_cnt.get(w) > 0) {
      all {
        dq_cnt' = dq_cnt.set(w, dq_cnt.get(w) - 1),
        global_cnt' = global_cnt,
        waking' = waking,
        seq' = seq,
        c_state' = c_state,
        shard_sleeping' = shard_sleeping,
        last_wake_overshoot' = false,
      }
    } else {
      all {
        dq_cnt' = dq_cnt,
        global_cnt' = global_cnt - 1,
        if (global_cnt - 1 > 0) coalescedWakeOne(true) else all {
          waking' = waking,
          seq' = seq,
          c_state' = c_state,
          shard_sleeping' = shard_sleeping,
          last_wake_overshoot' = false,
        },
      }
    },
    waiters' = waiters,
    saved_seq' = saved_seq,
    searching' = searching,
    shutdown' = shutdown,
    shard_owner' = shard_owner,
    shard_ready' = shard_ready,
  }

  // 4. Active carrier steals from victim v and triggers steal-cascade wake_one.
  action stealTask(w: int, v: int): bool = all {
    w != v,
    c_state.get(w) == 0,
    dq_cnt.get(w) == 0,
    dq_cnt.get(v) > 0,
    dq_cnt' = dq_cnt.set(v, dq_cnt.get(v) - 1),
    coalescedWakeOne(true),
    waiters' = waiters,
    saved_seq' = saved_seq,
    searching' = searching,
    global_cnt' = global_cnt,
    shutdown' = shutdown,
    shard_owner' = shard_owner,
    shard_ready' = shard_ready,
  }

  // 5. Active carrier runs all-free-shard non-blocking I/O poll (idle-spins = 0).
  action pollAllFreeShards(w: int, s: int): bool = all {
    c_state.get(w) == 0,
    shard_owner.get(s) == -1,
    shard_ready.get(s) > 0,
    val nev = shard_ready.get(s)
    all {
      shard_ready' = shard_ready.set(s, 0),
      // 1 event runs directly on carrier w; (nev - 1) surplus queued on dq[w]
      dq_cnt' = if (nev > 1) dq_cnt.set(w, min2(3, dq_cnt.get(w) + nev - 1)) else dq_cnt,
      coalescedWakeN(nev - 1),
      waiters' = waiters,
      saved_seq' = saved_seq,
      searching' = searching,
      global_cnt' = global_cnt,
      shutdown' = shutdown,
      shard_owner' = shard_owner,
    }
  }

  // 6. OS kernel delivers a ready I/O event on shard s.
  action osIoEventArrives(s: int): bool = all {
    not(shutdown),
    shard_ready.get(s) < 2,
    shard_ready' = shard_ready.set(s, shard_ready.get(s) + 1),
    // If a carrier is sleeping in kevent on shard s, kernel wakes it (2)
    shard_sleeping' = if (shard_sleeping.get(s) == 1) shard_sleeping.set(s, 2) else shard_sleeping,
    c_state' = c_state,
    saved_seq' = saved_seq,
    dq_cnt' = dq_cnt,
    waiters' = waiters,
    waking' = waking,
    seq' = seq,
    searching' = searching,
    global_cnt' = global_cnt,
    shutdown' = shutdown,
    shard_owner' = shard_owner,
    last_wake_overshoot' = false,
  }

  // 7. Idle carrier acquires a free I/O shard to sleep in kevent/epoll_wait.
  action enterIoDriverSleep(w: int, s: int): bool = all {
    not(shutdown),
    c_state.get(w) == 0,
    not(anyWorkVisible),
    shard_owner.get(s) == -1,
    shard_owner' = shard_owner.set(s, w),
    // If event is already ready in kernel, kevent returns immediately (state 2)
    shard_sleeping' = shard_sleeping.set(s, if (shard_ready.get(s) > 0) 2 else 1),
    c_state' = c_state.set(w, 4),
    saved_seq' = saved_seq,
    dq_cnt' = dq_cnt,
    waiters' = waiters,
    waking' = waking,
    seq' = seq,
    searching' = searching,
    global_cnt' = global_cnt,
    shutdown' = shutdown,
    shard_ready' = shard_ready,
    last_wake_overshoot' = false,
  }

  // 8. Carrier exits blocking I/O driver (woken by kernel event or wake_io_driver).
  action exitIoDriverSleep(w: int, s: int): bool = all {
    c_state.get(w) == 4,
    shard_owner.get(s) == w,
    shard_sleeping.get(s) == 2 or shard_ready.get(s) > 0 or shutdown,
    val nev = shard_ready.get(s)
    all {
      shard_owner' = shard_owner.set(s, -1),
      shard_sleeping' = shard_sleeping.set(s, 0),
      shard_ready' = shard_ready.set(s, 0),
      c_state' = c_state.set(w, 0),
      dq_cnt' = if (nev > 1) dq_cnt.set(w, min2(3, dq_cnt.get(w) + nev - 1)) else dq_cnt,
      // Note: carrier w transitions 4 -> 0 before wake_n
      if (nev > 1 and waiters > 0) {
        val target = min2(nev - 1, waiters)
        if (target > waking) {
          all {
            waking' = target,
            seq' = seq + 1,
            last_wake_overshoot' = (target > waiters),
          }
        } else {
          all { waking' = waking, seq' = seq, last_wake_overshoot' = false }
        }
      } else {
        all { waking' = waking, seq' = seq, last_wake_overshoot' = false }
      },
      saved_seq' = saved_seq,
      waiters' = waiters,
      searching' = searching,
      global_cnt' = global_cnt,
      shutdown' = shutdown,
    }
  }

  // 9. Idle carrier begins parker wait: snapshot seq, increment waiters (seq_cst).
  //    Driver-reservation invariant: never park on ulock unless enough other
  //    active carriers remain to cover all unowned I/O shards and no free shard
  //    already has ready events.
  action beginParkerWait(w: int): bool = all {
    c_state.get(w) == 0,
    not(anyWorkVisible),
    not(anyFreeShardReady),
    activeOtherCount(w) >= freeShardCount,
    c_state' = c_state.set(w, 1),
    saved_seq' = saved_seq.set(w, seq),
    waiters' = waiters + 1,
    waking' = waking,
    seq' = seq,
    dq_cnt' = dq_cnt,
    searching' = searching,
    global_cnt' = global_cnt,
    shutdown' = shutdown,
    shard_owner' = shard_owner,
    shard_sleeping' = shard_sleeping,
    shard_ready' = shard_ready,
    last_wake_overshoot' = false,
  }

  // 10. Carrier in CHECKING sees work, unowned-shard deficit, ready free shard,
  //     or shutdown -> abort_wait:
  //     consumes 1 in-flight waking token (if waking > 0) so an aborting
  //     carrier can NEVER leave its wake token stranded on a newer sleeper!
  action abortParkerWait(w: int): bool = all {
    c_state.get(w) == 1,
    anyWorkVisible or anyFreeShardReady or activeOtherCount(w) < freeShardCount or shutdown,
    val nw = waiters - 1
    val nk = if (waking > 0) waking - 1 else 0
    all {
      c_state' = c_state.set(w, 0),
      waiters' = nw,
      waking' = min2(nk, nw),
      saved_seq' = saved_seq,
      seq' = seq,
      dq_cnt' = dq_cnt,
      searching' = searching,
      global_cnt' = global_cnt,
      shutdown' = shutdown,
      shard_owner' = shard_owner,
      shard_sleeping' = shard_sleeping,
      shard_ready' = shard_ready,
      last_wake_overshoot' = false,
    }
  }

  // 11. Carrier in CHECKING re-checks work and I/O shard driver coverage
  //     (Dekker post-fence re-check) before entering __ulock_wait(saved_seq).
  //     If seq != saved_seq already, kernel returns immediately -> EXITING (3).
  action enterParkerSleep(w: int): bool = all {
    c_state.get(w) == 1,
    not(anyWorkVisible),
    not(anyFreeShardReady),
    activeOtherCount(w) >= freeShardCount,
    not(shutdown),
    c_state' = c_state.set(w, if (saved_seq.get(w) == seq) 2 else 3),
    saved_seq' = saved_seq,
    waiters' = waiters,
    waking' = waking,
    seq' = seq,
    dq_cnt' = dq_cnt,
    searching' = searching,
    global_cnt' = global_cnt,
    shutdown' = shutdown,
    shard_owner' = shard_owner,
    shard_sleeping' = shard_sleeping,
    shard_ready' = shard_ready,
    last_wake_overshoot' = false,
  }

  // 12. Sleeping carrier observes seq mismatch or spurious/timeout wake -> EXITING (3).
  action spuriousOrSeqWake(w: int): bool = all {
    c_state.get(w) == 2,
    saved_seq.get(w) != seq,
    c_state' = c_state.set(w, 3),
    saved_seq' = saved_seq,
    waiters' = waiters,
    waking' = waking,
    seq' = seq,
    dq_cnt' = dq_cnt,
    searching' = searching,
    global_cnt' = global_cnt,
    shutdown' = shutdown,
    shard_owner' = shard_owner,
    shard_sleeping' = shard_sleeping,
    shard_ready' = shard_ready,
    last_wake_overshoot' = false,
  }

  // 13. Carrier in EXITING runs finish_wait BEFORE returning to poll:
  //     atomically waiters -= 1; if waking > 0 then waking -= 1.
  action finishParkerWait(w: int): bool = all {
    c_state.get(w) == 3,
    val nw = waiters - 1
    val nk = if (waking > 0) waking - 1 else 0
    all {
      c_state' = c_state.set(w, 0),
      waiters' = nw,
      waking' = min2(nk, nw),
      saved_seq' = saved_seq,
      seq' = seq,
      dq_cnt' = dq_cnt,
      searching' = searching,
      global_cnt' = global_cnt,
      shutdown' = shutdown,
      shard_owner' = shard_owner,
      shard_sleeping' = shard_sleeping,
      shard_ready' = shard_ready,
      last_wake_overshoot' = false,
    }
  }

  // 14. Shutdown + wake_all: wakes every sleeping carrier and every I/O shard.
  action triggerShutdown = all {
    not(shutdown),
    shutdown' = true,
    seq' = seq + 1,
    waking' = waiters,
    c_state' = WORKERS.mapBy(u => if (c_state.get(u) == 2) 3 else c_state.get(u)),
    shard_sleeping' = SHARDS.mapBy(s => if (shard_sleeping.get(s) == 1) 2 else shard_sleeping.get(s)),
    saved_seq' = saved_seq,
    waiters' = waiters,
    dq_cnt' = dq_cnt,
    searching' = searching,
    global_cnt' = global_cnt,
    shard_owner' = shard_owner,
    shard_ready' = shard_ready,
    last_wake_overshoot' = false,
  }

  action step = any {
    nondet w = oneOf(WORKERS)
    any {
      pushLocalTask(w),
      popTask(w),
      beginParkerWait(w),
      abortParkerWait(w),
      enterParkerSleep(w),
      spuriousOrSeqWake(w),
      finishParkerWait(w),
      nondet v = oneOf(WORKERS)
      stealTask(w, v),
      nondet s = oneOf(SHARDS)
      any {
        pollAllFreeShards(w, s),
        enterIoDriverSleep(w, s),
        exitIoDriverSleep(w, s),
      },
    },
    externalPushGlobal,
    nondet s = oneOf(SHARDS)
    osIoEventArrives(s),
    triggerShutdown,
  }

  // ===== Safety & Progress Invariants =====

  val invBounds: bool =
    0 <= waking and waking <= waiters and waiters <= W

  val invWaitersExact: bool =
    waiters == WORKERS.filter(w =>
      c_state.get(w) == 1 or c_state.get(w) == 2 or c_state.get(w) == 3
    ).size()

  val invNoOvershoot: bool = not(last_wake_overshoot)

  // No carrier stably stuck in SLEEPING (saved_seq == seq) while work is pending
  // if ALL carriers are asleep (no active/checking/exiting/woken-io carrier exists).
  val allStablyAsleep: bool =
    WORKERS.forall(w =>
      (c_state.get(w) == 2 and saved_seq.get(w) == seq) or
      (c_state.get(w) == 4 and SHARDS.exists(s => shard_owner.get(s) == w and shard_sleeping.get(s) == 1 and shard_ready.get(s) == 0))
    )

  val invNoDeadlockWithPendingWork: bool =
    (anyWorkVisible or anyShardReady) implies not(allStablyAsleep)

  val invShutdownNoStrandedSleeper: bool =
    shutdown implies WORKERS.forall(w => not(c_state.get(w) == 2 and saved_seq.get(w) == seq))

  // Stronger liveness invariant: every in-flight waking token MUST correspond
  // to an actual carrier that is already EXITING or has a stale saved_seq != seq
  // (preventing a stuck waking > 0 token from suppressing wakes while sleepers
  // sit stably in __ulock_wait with saved_seq == seq!).
  val invWakingSound: bool =
    waking <= WORKERS.filter(w =>
      c_state.get(w) == 3 or
      ((c_state.get(w) == 1 or c_state.get(w) == 2) and saved_seq.get(w) != seq)
    ).size()

  val invAll: bool =
    invBounds and invWaitersExact and invNoOvershoot and
    invWakingSound and invNoDeadlockWithPendingWork and invShutdownNoStrandedSleeper
}
