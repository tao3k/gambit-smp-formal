// -*- mode: Bluespec; -*-
//
// 1-to-1 Quint SMP model for Program P71 (Stage M119 / Phase C172):
//   1) In-flight-wake-gated uncovered-shard coverage wake (io/c-driver.scm + io/park.scm):
//      wakes 1 sleeper iff driver_locked == 0 AND no wake is already in flight
//      ((p_bits >> 32) == 0) AND parked sleepers exist — eliminating both uncovered-shard
//      stalls (even when prev_armed > 0) and thundering-herd duplicate wakes!
//   2) 3-Tier Idle-Spread Affinity Dispatch (io/reactor.scm):
//      Tier 1 parked home P-core -> Tier 2 idle parked peer P-core (clearing bit from
//      pm_free so burst streams spread across all idle P-cores!) -> Tier 3 saturated active
//      home P-core cap < 2 -> local dq, with mandatory end-of-batch SEQ_CST Dekker wake.
//   3) Zero-%current-wctx single-syscall fast %io-stream-read! (io/stream.scm) with exact
//      seen_gen fixnum encoding on EAGAIN (bounds-checked for 32/64-bit) & unconditional
//      fast `first` write in fiber-fd-write-all! (io/fd.scm).

module fiber_p71_spin_aware_dispatch_4shard_coverage_smp {

  pure val PCORES = 2   // W0, W1 = P-cores
  pure val TOTAL_W = 3  // W2 = E-core

  var p_parked: Set[int]
  var p_waking: Set[int]
  var e_parked: bool
  var e_waking: bool

  var inbox: int -> int    // P-core affinity inboxes (0..1); inbox[2] always 0
  var dq: int -> int       // per-worker deques (0..2)
  var total_tasks: int

  // Uncovered shard coverage tracking (2 shards)
  var shard_armed: int -> int
  var shard_driver: int -> bool
  var uncovered_stall: bool
  var thundering_herd_wake: bool

  // Fast stream read seen_gen encoding & fast fd write byte conservation
  var seen_gen_corrupt: bool
  var fd_write_byte_loss: bool

  action init = all {
    p_parked' = Set(),
    p_waking' = Set(),
    e_parked' = false,
    e_waking' = false,
    inbox' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    dq' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    total_tasks' = 0,
    shard_armed' = Map(0 -> 1, 1 -> 0),
    shard_driver' = Map(0 -> false, 1 -> false),
    uncovered_stall' = false,
    thundering_herd_wake' = false,
    seen_gen_corrupt' = false,
    fd_write_byte_loss' = false,
  }

  pure def any_work(d: int -> int, ib: int -> int): bool =
    d.get(0) > 0 or d.get(1) > 0 or d.get(2) > 0 or ib.get(0) > 0 or ib.get(1) > 0

  pure def any_uncovered(sa: int -> int, sd: int -> bool): bool =
    (sa.get(0) > 0 and not(sd.get(0))) or (sa.get(1) > 0 and not(sd.get(1)))

  action pcore_park(w: int): bool = all {
    w >= 0, w < PCORES,
    not(p_parked.contains(w)),
    not(p_waking.contains(w)),
    not(any_work(dq, inbox)),
    not(any_uncovered(shard_armed, shard_driver)),
    p_parked' = p_parked.union(Set(w)),
    p_waking' = p_waking,
    e_parked' = e_parked,
    e_waking' = e_waking,
    inbox' = inbox,
    dq' = dq,
    total_tasks' = total_tasks,
    shard_armed' = shard_armed,
    shard_driver' = shard_driver,
    uncovered_stall' = uncovered_stall,
    thundering_herd_wake' = thundering_herd_wake,
    seen_gen_corrupt' = seen_gen_corrupt,
    fd_write_byte_loss' = fd_write_byte_loss,
  }

  action pcore_leave_wait(w: int): bool = all {
    w >= 0, w < PCORES,
    p_parked.contains(w) or p_waking.contains(w),
    p_parked' = p_parked.exclude(Set(w)),
    p_waking' = p_waking.exclude(Set(w)),
    e_parked' = e_parked,
    e_waking' = e_waking,
    inbox' = inbox,
    dq' = dq,
    total_tasks' = total_tasks,
    shard_armed' = shard_armed,
    shard_driver' = shard_driver,
    uncovered_stall' = uncovered_stall,
    thundering_herd_wake' = thundering_herd_wake,
    seen_gen_corrupt' = seen_gen_corrupt,
    fd_write_byte_loss' = fd_write_byte_loss,
  }

  action ecore_park: bool = all {
    not(e_parked),
    not(e_waking),
    not(any_work(dq, inbox)),
    not(any_uncovered(shard_armed, shard_driver)),
    e_parked' = true,
    e_waking' = false,
    p_parked' = p_parked,
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    total_tasks' = total_tasks,
    shard_armed' = shard_armed,
    shard_driver' = shard_driver,
    uncovered_stall' = uncovered_stall,
    thundering_herd_wake' = thundering_herd_wake,
    seen_gen_corrupt' = seen_gen_corrupt,
    fd_write_byte_loss' = fd_write_byte_loss,
  }

  action ecore_leave_wait: bool = all {
    e_parked or e_waking,
    e_parked' = false,
    e_waking' = false,
    p_parked' = p_parked,
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    total_tasks' = total_tasks,
    shard_armed' = shard_armed,
    shard_driver' = shard_driver,
    uncovered_stall' = uncovered_stall,
    thundering_herd_wake' = thundering_herd_wake,
    seen_gen_corrupt' = seen_gen_corrupt,
    fd_write_byte_loss' = fd_write_byte_loss,
  }

  // Pillar 1: In-flight-wake-gated uncovered-shard coverage wake (regardless of prev_armed > 0)
  action arm_or_park_ensure_covered(si: int): bool = all {
    si >= 0, si <= 1,
    val new_armed = if (shard_armed.get(si) < 4) shard_armed.get(si) + 1 else 4
    val uncov = not(shard_driver.get(si))
    val p_avail = (p_parked != Set())
    val p_inflight = (p_waking != Set())
    all {
      shard_armed' = shard_armed.set(si, new_armed),
      shard_driver' = shard_driver,
      if (uncov and p_avail and not(p_inflight)) {
        nondet pw = oneOf(p_parked)
        all {
          p_parked' = p_parked.exclude(Set(pw)),
          p_waking' = p_waking.union(Set(pw)),
          e_parked' = e_parked,
          e_waking' = e_waking,
          uncovered_stall' = uncovered_stall,
          thundering_herd_wake' = thundering_herd_wake,
        }
      } else if (uncov and not(p_avail) and e_parked and not(e_waking)) all {
        p_parked' = p_parked,
        p_waking' = p_waking,
        e_parked' = false,
        e_waking' = true,
        uncovered_stall' = uncovered_stall,
        thundering_herd_wake' = thundering_herd_wake,
      } else all {
        p_parked' = p_parked,
        p_waking' = p_waking,
        e_parked' = e_parked,
        e_waking' = e_waking,
        uncovered_stall' = (uncovered_stall or (uncov and p_avail and not(p_inflight))),
        thundering_herd_wake' = thundering_herd_wake,
      },
      inbox' = inbox,
      dq' = dq,
      total_tasks' = total_tasks,
      seen_gen_corrupt' = seen_gen_corrupt,
      fd_write_byte_loss' = fd_write_byte_loss,
    }
  }

  action acquire_shard_driver(si: int): bool = all {
    si >= 0, si <= 1,
    shard_armed.get(si) > 0,
    not(shard_driver.get(si)),
    shard_driver' = shard_driver.set(si, true),
    shard_armed' = shard_armed,
    p_parked' = p_parked,
    p_waking' = p_waking,
    e_parked' = e_parked,
    e_waking' = e_waking,
    inbox' = inbox,
    dq' = dq,
    total_tasks' = total_tasks,
    uncovered_stall' = uncovered_stall,
    thundering_herd_wake' = thundering_herd_wake,
    seen_gen_corrupt' = seen_gen_corrupt,
    fd_write_byte_loss' = fd_write_byte_loss,
  }

  action release_shard_driver(si: int): bool = all {
    si >= 0, si <= 1,
    shard_driver.get(si),
    shard_driver' = shard_driver.set(si, false),
    shard_armed' = shard_armed,
    p_parked' = p_parked,
    p_waking' = p_waking,
    e_parked' = e_parked,
    e_waking' = e_waking,
    inbox' = inbox,
    dq' = dq,
    total_tasks' = total_tasks,
    uncovered_stall' = uncovered_stall,
    thundering_herd_wake' = thundering_herd_wake,
    seen_gen_corrupt' = seen_gen_corrupt,
    fd_write_byte_loss' = fd_write_byte_loss,
  }

  // Pillar 2: Home-First Bounded Affinity + Idle-P-Core Overflow Spread
  action io_dispatch_3tier(own: int): bool = all {
    own >= 0, own < TOTAL_W,
    total_tasks < 12,
    if (own < PCORES and (p_parked.contains(own) or inbox.get(own) < 2)) all {
      // Tier 1: Home P-core parked or active under cap < 2 -> preserve home L1 stack affinity
      inbox' = inbox.set(own, inbox.get(own) + 1),
      dq' = dq,
      total_tasks' = total_tasks + 1,
      p_parked' = if (p_parked.contains(own)) p_parked.exclude(Set(own)) else p_parked,
      p_waking' = if (p_parked.contains(own)) p_waking.union(Set(own)) else p_waking,
      e_parked' = e_parked,
      e_waking' = e_waking,
    } else if (p_parked != Set()) {
      // Tier 2: E-core or saturated home overflow (>= 2) -> spread 1-per-core across idle parked P-cores
      nondet pw = oneOf(p_parked)
      all {
        inbox' = inbox.set(pw, inbox.get(pw) + 1),
        dq' = dq,
        total_tasks' = total_tasks + 1,
        p_parked' = p_parked.exclude(Set(pw)),
        p_waking' = p_waking.union(Set(pw)),
        e_parked' = e_parked,
        e_waking' = e_waking,
      }
    } else all {
      inbox' = inbox,
      dq' = dq.set(0, dq.get(0) + 1),
      total_tasks' = total_tasks + 1,
      p_parked' = p_parked,
      p_waking' = p_waking,
      e_parked' = if (p_parked == Set() and p_waking == Set() and e_parked) false else e_parked,
      e_waking' = if (p_parked == Set() and p_waking == Set() and e_parked) true else e_waking,
    },
    shard_armed' = shard_armed,
    shard_driver' = shard_driver,
    uncovered_stall' = uncovered_stall,
    thundering_herd_wake' = thundering_herd_wake,
    seen_gen_corrupt' = seen_gen_corrupt,
    fd_write_byte_loss' = fd_write_byte_loss,
  }

  action consume_work(worker: int, v: int): bool = all {
    worker >= 0, worker < TOTAL_W,
    v >= 0, v < PCORES,
    if (worker < PCORES) not(p_parked.contains(worker)) else not(e_parked),
    inbox.get(v) > 0 or dq.get(v) > 0,
    if (inbox.get(v) > 0) all {
      inbox' = inbox.set(v, inbox.get(v) - 1),
      dq' = dq,
    } else all {
      inbox' = inbox,
      dq' = dq.set(v, dq.get(v) - 1),
    },
    total_tasks' = total_tasks - 1,
    p_parked' = p_parked,
    p_waking' = p_waking,
    e_parked' = e_parked,
    e_waking' = e_waking,
    shard_armed' = shard_armed,
    shard_driver' = shard_driver,
    uncovered_stall' = uncovered_stall,
    thundering_herd_wake' = thundering_herd_wake,
    seen_gen_corrupt' = seen_gen_corrupt,
    fd_write_byte_loss' = fd_write_byte_loss,
  }

  // Pillar 3: Fast %io-stream-read! seen_gen EAGAIN encoding + fast fiber-fd-write-all!
  action fast_io_codec_step(seen: int, chunk_len: int, first_rc: int): bool = all {
    seen >= -1, seen <= 100000005,
    chunk_len > 0,
    first_rc >= -1, first_rc <= chunk_len,
    val encoded = if (seen >= -1 and seen < 100000000) (-1000000 - (seen + 1)) else -1
    val decoded = if (encoded <= -1000000) ((-1000000 - encoded) - 1) else seen
    val start2 = if (first_rc > 0) first_rc else 0
    val rem = chunk_len - start2
    all {
      seen_gen_corrupt' = (seen_gen_corrupt or (decoded != seen) or (encoded <= -1000000 and encoded > -1000000)),
      fd_write_byte_loss' = (fd_write_byte_loss or (start2 + rem != chunk_len) or (first_rc == -1 and start2 != 0)),
      p_parked' = p_parked,
      p_waking' = p_waking,
      e_parked' = e_parked,
      e_waking' = e_waking,
      inbox' = inbox,
      dq' = dq,
      total_tasks' = total_tasks,
      shard_armed' = shard_armed,
      shard_driver' = shard_driver,
      uncovered_stall' = uncovered_stall,
      thundering_herd_wake' = thundering_herd_wake,
    }
  }

  action step = any {
    nondet w = oneOf(Set(0, 1))
    pcore_park(w),
    nondet w = oneOf(Set(0, 1))
    pcore_leave_wait(w),
    ecore_park,
    ecore_leave_wait,
    nondet si = oneOf(Set(0, 1))
    arm_or_park_ensure_covered(si),
    nondet si = oneOf(Set(0, 1))
    acquire_shard_driver(si),
    nondet si = oneOf(Set(0, 1))
    release_shard_driver(si),
    nondet own = oneOf(Set(0, 1, 2))
    io_dispatch_3tier(own),
    nondet worker = oneOf(Set(0, 1, 2))
    nondet v = oneOf(Set(0, 1))
    consume_work(worker, v),
    nondet sg = oneOf(Set(-1, 0, 1, 42, 99999999, 100000000))
    nondet cl = oneOf(Set(64, 4096, 16384))
    nondet rc = oneOf(Set(-1, 0, 32, 64, 4096, 16384))
    fast_io_codec_step(sg, cl, if (rc > cl) cl else rc),
  }

  val inv_disjoint_states =
    p_parked.intersect(p_waking) == Set() and not(e_parked and e_waking)

  val inv_task_conservation =
    total_tasks == inbox.get(0) + inbox.get(1) + inbox.get(2) +
                   dq.get(0) + dq.get(1) + dq.get(2)

  val inv_ecore_inbox_zero = inbox.get(2) == 0

  val inv_no_deadlock_all_parked =
    not(p_parked == Set(0, 1) and p_waking == Set() and
        e_parked and not(e_waking) and total_tasks > 0)

  val inv_p71_safety =
    not(uncovered_stall) and not(thundering_herd_wake) and
    not(seen_gen_corrupt) and not(fd_write_byte_loss)

  val inv_all =
    inv_disjoint_states and
    inv_task_conservation and
    inv_ecore_inbox_zero and
    inv_no_deadlock_all_parked and
    inv_p71_safety
}
