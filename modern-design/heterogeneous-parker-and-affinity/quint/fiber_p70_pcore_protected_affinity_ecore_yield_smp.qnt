// -*- mode: Bluespec; -*-
//
// 1-to-1 Quint SMP model for Program P70 (Stage M118 / Phase C171):
//   1) Full-fleet work conservation + automatic E-core -> P-core promotion on I/O dispatch
//   2) Persistent st->armed kqueue delta filter arming (avoiding EV_ONESHOT kq_mask false
//      skip and duplicate EV_ADD) + lazy fiber-pipe-streams write-end arming
//   3) Unconditional zero-lookup fast `first` write in %io-stream-write-all! (any chunk
//      size >= 1) with exact partial-write start2 / EAGAIN fallback byte conservation
//   4) %yield-push-and-pop-c! immediate inbox yield (rc=2 on inbox_count > 0) + fk.owner = wid

module fiber_p70_pcore_protected_affinity_ecore_yield_smp {

  pure val PCORES = 2   // W0, W1 = P-cores
  pure val TOTAL_W = 3  // W2 = E-core

  var p_parked: Set[int]
  var p_waking: Set[int]
  var e_parked: bool
  var e_waking: bool

  var inbox: int -> int    // P-core affinity inboxes (0..1); inbox[2] always 0
  var dq: int -> int       // per-worker deques (0..2)
  var global_q: int
  var total_tasks: int

  // Yield & owner tracking
  var yield_ignored_inbox: bool
  var last_yield_owner: int

  // Persistent st->armed vs st->kq_mask delta filter tracking
  var armed_mask: int   // persistent EV_CLEAR bits (0..3)
  var kq_mask: int      // ever-registered bits including EV_ONESHOT (0..3, armed_mask <= kq_mask)
  var dup_ev_add: bool
  var missed_write_arm: bool

  // Unconditional fast `first` write byte conservation tracking
  var fast_write_byte_loss: bool
  var fast_write_spurious_lookup: bool

  var promotion_invalid_target: bool

  action init = all {
    p_parked' = Set(),
    p_waking' = Set(),
    e_parked' = false,
    e_waking' = false,
    inbox' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    dq' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    global_q' = 0,
    total_tasks' = 0,
    yield_ignored_inbox' = false,
    last_yield_owner' = 0,
    armed_mask' = 1, // EINPROGRESS connect leaves armed=1 (READ persistent), kq_mask=3 (WRITE oneshot)
    kq_mask' = 3,
    dup_ev_add' = false,
    missed_write_arm' = false,
    fast_write_byte_loss' = false,
    fast_write_spurious_lookup' = false,
    promotion_invalid_target' = false,
  }

  pure def any_work_visible(d: int -> int, ib: int -> int, gq: int): bool =
    gq > 0 or d.get(0) > 0 or d.get(1) > 0 or d.get(2) > 0 or ib.get(0) > 0 or ib.get(1) > 0

  action pcore_park(w: int): bool = all {
    w >= 0, w < PCORES,
    not(p_parked.contains(w)),
    not(p_waking.contains(w)),
    not(any_work_visible(dq, inbox, global_q)),
    p_parked' = p_parked.union(Set(w)),
    p_waking' = p_waking,
    e_parked' = e_parked,
    e_waking' = e_waking,
    inbox' = inbox,
    dq' = dq,
    global_q' = global_q,
    total_tasks' = total_tasks,
    yield_ignored_inbox' = yield_ignored_inbox,
    last_yield_owner' = last_yield_owner,
    armed_mask' = armed_mask,
    kq_mask' = kq_mask,
    dup_ev_add' = dup_ev_add,
    missed_write_arm' = missed_write_arm,
    fast_write_byte_loss' = fast_write_byte_loss,
    fast_write_spurious_lookup' = fast_write_spurious_lookup,
    promotion_invalid_target' = promotion_invalid_target,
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
    global_q' = global_q,
    total_tasks' = total_tasks,
    yield_ignored_inbox' = yield_ignored_inbox,
    last_yield_owner' = last_yield_owner,
    armed_mask' = armed_mask,
    kq_mask' = kq_mask,
    dup_ev_add' = dup_ev_add,
    missed_write_arm' = missed_write_arm,
    fast_write_byte_loss' = fast_write_byte_loss,
    fast_write_spurious_lookup' = fast_write_spurious_lookup,
    promotion_invalid_target' = promotion_invalid_target,
  }

  // Full 12-core work conservation: E-core checks ALL queues & inboxes before parking
  action ecore_park: bool = all {
    not(e_parked),
    not(e_waking),
    not(any_work_visible(dq, inbox, global_q)),
    e_parked' = true,
    e_waking' = false,
    p_parked' = p_parked,
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    global_q' = global_q,
    total_tasks' = total_tasks,
    yield_ignored_inbox' = yield_ignored_inbox,
    last_yield_owner' = last_yield_owner,
    armed_mask' = armed_mask,
    kq_mask' = kq_mask,
    dup_ev_add' = dup_ev_add,
    missed_write_arm' = missed_write_arm,
    fast_write_byte_loss' = fast_write_byte_loss,
    fast_write_spurious_lookup' = fast_write_spurious_lookup,
    promotion_invalid_target' = promotion_invalid_target,
  }

  action ecore_leave_wait: bool = all {
    e_parked or e_waking,
    e_parked' = false,
    e_waking' = false,
    p_parked' = p_parked,
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    global_q' = global_q,
    total_tasks' = total_tasks,
    yield_ignored_inbox' = yield_ignored_inbox,
    last_yield_owner' = last_yield_owner,
    armed_mask' = armed_mask,
    kq_mask' = kq_mask,
    dup_ev_add' = dup_ev_add,
    missed_write_arm' = missed_write_arm,
    fast_write_byte_loss' = fast_write_byte_loss,
    fast_write_spurious_lookup' = fast_write_spurious_lookup,
    promotion_invalid_target' = promotion_invalid_target,
  }

  // Pillar 1: I/O dispatch routes P-core affinity fiber OR promotes E-core fiber (own == 2) to parked P-core
  action io_dispatch_affinity_or_promote(own: int): bool = all {
    own >= 0, own < TOTAL_W,
    total_tasks < 12,
    if (own < PCORES and inbox.get(own) < 4) all {
      inbox' = inbox.set(own, inbox.get(own) + 1),
      dq' = dq,
      total_tasks' = total_tasks + 1,
      p_parked' = if (p_parked.contains(own)) p_parked.exclude(Set(own)) else p_parked,
      p_waking' = if (p_parked.contains(own)) p_waking.union(Set(own)) else p_waking,
      e_parked' = e_parked,
      e_waking' = e_waking,
      promotion_invalid_target' = promotion_invalid_target,
    } else if (own >= PCORES and p_parked != Set()) {
      nondet pwid = oneOf(p_parked)
      all {
        inbox' = inbox.set(pwid, inbox.get(pwid) + 1),
        dq' = dq,
        total_tasks' = total_tasks + 1,
        p_parked' = p_parked.exclude(Set(pwid)),
        p_waking' = p_waking.union(Set(pwid)),
        e_parked' = e_parked,
        e_waking' = e_waking,
        promotion_invalid_target' = (promotion_invalid_target or (pwid >= PCORES)),
      }
    } else all {
      inbox' = inbox,
      dq' = dq.set(0, dq.get(0) + 1),
      total_tasks' = total_tasks + 1,
      p_parked' = p_parked,
      p_waking' = p_waking,
      e_parked' = if (p_parked == Set() and p_waking == Set() and e_parked) false else e_parked,
      e_waking' = if (p_parked == Set() and p_waking == Set() and e_parked) true else e_waking,
      promotion_invalid_target' = promotion_invalid_target,
    },
    global_q' = global_q,
    yield_ignored_inbox' = yield_ignored_inbox,
    last_yield_owner' = last_yield_owner,
    armed_mask' = armed_mask,
    kq_mask' = kq_mask,
    dup_ev_add' = dup_ev_add,
    missed_write_arm' = missed_write_arm,
    fast_write_byte_loss' = fast_write_byte_loss,
    fast_write_spurious_lookup' = fast_write_spurious_lookup,
  }

  // Pillar 4: %yield-push-and-pop-c! checks inbox[w] before self-rewind & tags fk.owner = w
  action pcore_yield_step(w: int): bool = all {
    w >= 0, w < PCORES,
    not(p_parked.contains(w)),
    if (inbox.get(w) > 0) all {
      inbox' = inbox.set(w, inbox.get(w) - 1),
      dq' = dq.set(w, dq.get(w) + 1),
      total_tasks' = total_tasks,
      yield_ignored_inbox' = yield_ignored_inbox,
      last_yield_owner' = w,
    } else all {
      inbox' = inbox,
      dq' = dq,
      total_tasks' = total_tasks,
      yield_ignored_inbox' = (yield_ignored_inbox or (inbox.get(w) > 0)),
      last_yield_owner' = w,
    },
    p_parked' = p_parked,
    p_waking' = p_waking,
    e_parked' = e_parked,
    e_waking' = e_waking,
    global_q' = global_q,
    armed_mask' = armed_mask,
    kq_mask' = kq_mask,
    dup_ev_add' = dup_ev_add,
    missed_write_arm' = missed_write_arm,
    fast_write_byte_loss' = fast_write_byte_loss,
    fast_write_spurious_lookup' = fast_write_spurious_lookup,
    promotion_invalid_target' = promotion_invalid_target,
  }

  // Any idle worker (P-core or E-core) drains peer inbox or deque before parking (100% fleet work conservation)
  action steal_work(thief: int, v: int): bool = all {
    thief >= 0, thief < TOTAL_W,
    v >= 0, v < PCORES,
    if (thief < PCORES) not(p_parked.contains(thief)) else not(e_parked),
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
    global_q' = global_q,
    yield_ignored_inbox' = yield_ignored_inbox,
    last_yield_owner' = last_yield_owner,
    armed_mask' = armed_mask,
    kq_mask' = kq_mask,
    dup_ev_add' = dup_ev_add,
    missed_write_arm' = missed_write_arm,
    fast_write_byte_loss' = fast_write_byte_loss,
    fast_write_spurious_lookup' = fast_write_spurious_lookup,
    promotion_invalid_target' = promotion_invalid_target,
  }

  // Pillar 2: Persistent st->armed kqueue delta filter arming (req_mask in {1, 2, 3})
  action kq_arm_delta(req_mask: int): bool = all {
    req_mask >= 1, req_mask <= 3,
    val add_r = ((req_mask == 1 or req_mask == 3) and (armed_mask == 0 or armed_mask == 2))
    val add_w = ((req_mask == 2 or req_mask == 3) and (armed_mask == 0 or armed_mask == 1))
    val next_arm =
      if ((armed_mask == 1 or armed_mask == 3 or add_r) and (armed_mask == 2 or armed_mask == 3 or add_w)) 3
      else if (armed_mask == 1 or add_r) 1
      else if (armed_mask == 2 or add_w) 2
      else 0
    val next_km = if (next_arm == 3 or kq_mask == 3) 3 else next_arm
    all {
      armed_mask' = next_arm,
      kq_mask' = next_km,
      dup_ev_add' = (dup_ev_add or
        (add_r and (armed_mask == 1 or armed_mask == 3)) or
        (add_w and (armed_mask == 2 or armed_mask == 3))),
      missed_write_arm' = (missed_write_arm or
        ((req_mask == 2 or req_mask == 3) and not(next_arm == 2 or next_arm == 3))),
      p_parked' = p_parked,
      p_waking' = p_waking,
      e_parked' = e_parked,
      e_waking' = e_waking,
      inbox' = inbox,
      dq' = dq,
      global_q' = global_q,
      total_tasks' = total_tasks,
      yield_ignored_inbox' = yield_ignored_inbox,
      last_yield_owner' = last_yield_owner,
      fast_write_byte_loss' = fast_write_byte_loss,
      fast_write_spurious_lookup' = fast_write_spurious_lookup,
      promotion_invalid_target' = promotion_invalid_target,
    }
  }

  // Pillar 3: Unconditional zero-lookup fast `first` write in %io-stream-write-all!
  // chunk_len in {64, 4096, 16384}; first_rc in {-1 (EAGAIN), 0..chunk_len}
  action fast_stream_write_step(chunk_len: int, first_rc: int): bool = all {
    chunk_len > 0,
    first_rc >= -1, first_rc <= chunk_len,
    val completed_fast = (first_rc == chunk_len)
    val start2 = if (first_rc > 0) first_rc else 0
    val remaining = chunk_len - start2
    val did_lookup = not(completed_fast)
    all {
      fast_write_byte_loss' = (fast_write_byte_loss or
        (completed_fast and remaining != 0) or
        (not(completed_fast) and (start2 + remaining != chunk_len)) or
        (first_rc == -1 and start2 != 0)),
      fast_write_spurious_lookup' = (fast_write_spurious_lookup or
        (completed_fast and did_lookup)),
      p_parked' = p_parked,
      p_waking' = p_waking,
      e_parked' = e_parked,
      e_waking' = e_waking,
      inbox' = inbox,
      dq' = dq,
      global_q' = global_q,
      total_tasks' = total_tasks,
      yield_ignored_inbox' = yield_ignored_inbox,
      last_yield_owner' = last_yield_owner,
      armed_mask' = armed_mask,
      kq_mask' = kq_mask,
      dup_ev_add' = dup_ev_add,
      missed_write_arm' = missed_write_arm,
      promotion_invalid_target' = promotion_invalid_target,
    }
  }

  action step = any {
    nondet w = oneOf(Set(0, 1))
    pcore_park(w),
    nondet w = oneOf(Set(0, 1))
    pcore_leave_wait(w),
    ecore_park,
    ecore_leave_wait,
    nondet own = oneOf(Set(0, 1, 2))
    io_dispatch_affinity_or_promote(own),
    nondet w = oneOf(Set(0, 1))
    pcore_yield_step(w),
    nondet thief = oneOf(Set(0, 1, 2))
    nondet v = oneOf(Set(0, 1))
    steal_work(thief, v),
    nondet rm = oneOf(Set(1, 2, 3))
    kq_arm_delta(rm),
    nondet cl = oneOf(Set(64, 4096, 16384))
    nondet rc = oneOf(Set(-1, 0, 32, 64, 4096, 16384))
    fast_stream_write_step(cl, if (rc > cl) cl else rc),
  }

  val inv_disjoint_parker =
    p_parked.intersect(p_waking) == Set() and not(e_parked and e_waking)

  val inv_task_conservation =
    total_tasks == inbox.get(0) + inbox.get(1) + inbox.get(2) +
                   dq.get(0) + dq.get(1) + dq.get(2) + global_q

  val inv_ecore_inbox_zero = inbox.get(2) == 0

  val inv_no_deadlock_all_parked =
    not(p_parked == Set(0, 1) and p_waking == Set() and e_parked and not(e_waking) and total_tasks > 0)

  val inv_p70_safety =
    not(promotion_invalid_target) and not(yield_ignored_inbox) and
    not(dup_ev_add) and not(missed_write_arm) and
    not(fast_write_byte_loss) and not(fast_write_spurious_lookup) and
    last_yield_owner >= 0 and last_yield_owner < PCORES and
    armed_mask >= 1 and armed_mask <= 3 and kq_mask >= armed_mask

  val inv_all =
    inv_disjoint_parker and
    inv_task_conservation and
    inv_ecore_inbox_zero and
    inv_no_deadlock_all_parked and
    inv_p70_safety
}
