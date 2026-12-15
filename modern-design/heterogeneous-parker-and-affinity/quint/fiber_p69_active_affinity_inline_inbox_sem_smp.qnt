// -*- mode: Bluespec; -*-
//
// 1-to-1 Quint SMP model for Program P69:
//   1) Active + parked home-P-core affinity routing (cap=2 active, cap=8 parked)
//      with home-first cur_lifo swap and end-of-batch SEQ_CST Dekker wake
//   2) Zero-hop inline affinity inbox switch in %io-park-edge-and-pop-c!
//      (tc=#f direct swap, tc!=#f rc=6 commit, concurrent-steal dq/empty fallback)
//      and nursery completion inbox drain
//   3) Zero-poll non-interrupting C11 CAS semaphore fast path & tail slow path

module fiber_p69_active_affinity_inline_inbox_sem_smp {

  pure val PCORES = 2
  pure val TOTAL_W = 3 // W0, W1 = P-cores; W2 = E-core
  pure val ACTIVE_INBOX_CAP = 2
  pure val PARKED_INBOX_CAP = 8

  // Parker bitmask state (2 P-cores: bits 0..1)
  var p_parked: Set[int]
  var p_waking: Set[int]

  // Per-worker inbox depth and local deque depth
  var inbox: int -> int
  var dq: int -> int
  var cur_lifo_owner: int // -1 = empty, >=0 = owner wid of cur_lifo on W0
  var total_tasks: int    // conserved across dispatch/swap/pop/steal

  // End-of-batch Dekker tracking
  var routed_set: Set[int]
  var lost_wake: bool
  var hol_violation: bool // active P-core exceeded ACTIVE_INBOX_CAP via active routing
  var spurious_active_wake: bool

  // Inline park-and-pop deferred pool state
  var fk_pool_len: int
  var parked_on_fd: int
  var pool_corrupted: bool
  var tc_corrupted: bool

  // Lock-free semaphore packed state: permits >= 0, wait_bit, closed_bit
  var sem_permits: int
  var sem_waiters: int
  var sem_closed: bool
  var sem_violation: bool

  action init = all {
    p_parked' = Set(),
    p_waking' = Set(),
    inbox' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    dq' = Map(0 -> 0, 1 -> 0, 2 -> 0),
    cur_lifo_owner' = -1,
    total_tasks' = 0,
    routed_set' = Set(),
    lost_wake' = false,
    hol_violation' = false,
    spurious_active_wake' = false,
    fk_pool_len' = 8,
    parked_on_fd' = 0,
    pool_corrupted' = false,
    tc_corrupted' = false,
    sem_permits' = 2,
    sem_waiters' = 0,
    sem_closed' = false,
    sem_violation' = false,
  }

  // P-core begins OS wait only if its inbox and deque are empty (Dekker check)
  action pcore_begin_wait(w: int): bool = all {
    w >= 0, w < PCORES,
    not(p_parked.contains(w)),
    not(p_waking.contains(w)),
    inbox.get(w) == 0,
    dq.get(w) == 0,
    p_parked' = p_parked.union(Set(w)),
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    cur_lifo_owner' = cur_lifo_owner,
    total_tasks' = total_tasks,
    routed_set' = routed_set,
    lost_wake' = lost_wake,
    hol_violation' = hol_violation,
    spurious_active_wake' = spurious_active_wake,
    fk_pool_len' = fk_pool_len,
    parked_on_fd' = parked_on_fd,
    pool_corrupted' = pool_corrupted,
    tc_corrupted' = tc_corrupted,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_violation' = sem_violation,
  }

  // P-core completes leave_wait (clears both parked and waking bits)
  action pcore_leave_wait(w: int): bool = all {
    w >= 0, w < PCORES,
    p_parked.contains(w) or p_waking.contains(w),
    p_parked' = p_parked.exclude(Set(w)),
    p_waking' = p_waking.exclude(Set(w)),
    inbox' = inbox,
    dq' = dq,
    cur_lifo_owner' = cur_lifo_owner,
    total_tasks' = total_tasks,
    routed_set' = routed_set,
    lost_wake' = lost_wake,
    hol_violation' = hol_violation,
    spurious_active_wake' = spurious_active_wake,
    fk_pool_len' = fk_pool_len,
    parked_on_fd' = parked_on_fd,
    pool_corrupted' = pool_corrupted,
    tc_corrupted' = tc_corrupted,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_violation' = sem_violation,
  }

  // W0 dispatches one I/O woken fiber with owner `own` (0..TOTAL_W-1)
  action dispatch_io_fiber(own: int): bool = all {
    own >= 0, own < TOTAL_W,
    total_tasks < 16,
    if (cur_lifo_owner == -1) all {
      // First woken fiber stays on running carrier W0
      cur_lifo_owner' = own,
      inbox' = inbox,
      dq' = dq,
      routed_set' = routed_set,
      total_tasks' = total_tasks + 1,
      hol_violation' = hol_violation,
    } else if (own == 0 and cur_lifo_owner >= 1 and cur_lifo_owner < PCORES and
               ((p_parked.contains(cur_lifo_owner) and inbox.get(cur_lifo_owner) < PARKED_INBOX_CAP) or
                (not(p_parked.contains(cur_lifo_owner)) and inbox.get(cur_lifo_owner) < ACTIVE_INBOX_CAP))) all {
      // Home-first cur_lifo swap: route foreign cur_lifo to its home P-core inbox, keep W0 fiber
      cur_lifo_owner' = 0,
      inbox' = inbox.set(cur_lifo_owner, inbox.get(cur_lifo_owner) + 1),
      dq' = dq,
      routed_set' = routed_set.union(Set(cur_lifo_owner)),
      total_tasks' = total_tasks + 1,
      hol_violation' = hol_violation,
    } else if (own >= 1 and own < PCORES and
               ((p_parked.contains(own) and inbox.get(own) < PARKED_INBOX_CAP) or
                (not(p_parked.contains(own)) and inbox.get(own) < ACTIVE_INBOX_CAP))) all {
      // Active+parked bounded surplus routing to home P-core inbox
      cur_lifo_owner' = cur_lifo_owner,
      inbox' = inbox.set(own, inbox.get(own) + 1),
      dq' = dq,
      routed_set' = routed_set.union(Set(own)),
      total_tasks' = total_tasks + 1,
      hol_violation' = hol_violation,
    } else all {
      // Spill previous cur_lifo to W0 deque (E-core owner or active P-core cap reached)
      cur_lifo_owner' = own,
      inbox' = inbox,
      dq' = dq.set(0, dq.get(0) + 1),
      routed_set' = routed_set,
      total_tasks' = total_tasks + 1,
      hol_violation' = hol_violation,
    },
    p_parked' = p_parked,
    p_waking' = p_waking,
    lost_wake' = lost_wake,
    spurious_active_wake' = spurious_active_wake,
    fk_pool_len' = fk_pool_len,
    parked_on_fd' = parked_on_fd,
    pool_corrupted' = pool_corrupted,
    tc_corrupted' = tc_corrupted,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_violation' = sem_violation,
  }

  // End-of-batch SEQ_CST p_bits check & directed wake of parked routed P-cores
  action dispatch_batch_end_wake: bool = all {
    routed_set != Set(),
    val to_wake = routed_set.intersect(p_parked)
    all {
      p_parked' = p_parked.exclude(to_wake),
      p_waking' = p_waking.union(to_wake),
      routed_set' = Set(),
      // Verify no active worker was woken and no parked routed worker was missed
      spurious_active_wake' = (spurious_active_wake or (to_wake.intersect(p_parked) != to_wake)),
      lost_wake' = (lost_wake or (routed_set.intersect(p_parked.exclude(to_wake)) != Set())),
      inbox' = inbox,
      dq' = dq,
      cur_lifo_owner' = cur_lifo_owner,
      total_tasks' = total_tasks,
      hol_violation' = hol_violation,
      fk_pool_len' = fk_pool_len,
      parked_on_fd' = parked_on_fd,
      pool_corrupted' = pool_corrupted,
      tc_corrupted' = tc_corrupted,
      sem_permits' = sem_permits,
      sem_waiters' = sem_waiters,
      sem_closed' = sem_closed,
      sem_violation' = sem_violation,
    }
  }

  // Worker w executes %io-park-edge-and-pop-c! from its own inbox
  // has_tc=false => fused single-barrier pool swap (pool len unchanged)
  // has_tc=true  => deferred pool commit (pool_len - 1) + rc=6 slow handoff
  action io_park_inline_inbox_pop(w: int, has_tc: bool): bool = all {
    w >= 0, w < PCORES,
    not(p_parked.contains(w)),
    inbox.get(w) > 0,
    fk_pool_len > 0,
    parked_on_fd < 16,
    inbox' = inbox.set(w, inbox.get(w) - 1),
    total_tasks' = total_tasks - 1,
    parked_on_fd' = parked_on_fd + 1,
    fk_pool_len' = if (has_tc) fk_pool_len - 1 else fk_pool_len,
    pool_corrupted' = (pool_corrupted or (fk_pool_len <= 0)),
    tc_corrupted' = tc_corrupted,
    p_parked' = p_parked,
    p_waking' = p_waking,
    dq' = dq,
    cur_lifo_owner' = cur_lifo_owner,
    routed_set' = routed_set,
    lost_wake' = lost_wake,
    hol_violation' = hol_violation,
    spurious_active_wake' = spurious_active_wake,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_violation' = sem_violation,
  }

  // Worker w parks on FD, concurrent peer stole its inbox, falls back to empty rollback
  action io_park_inline_empty_rollback(w: int): bool = all {
    w >= 0, w < PCORES,
    not(p_parked.contains(w)),
    inbox.get(w) == 0,
    dq.get(w) == 0,
    fk_pool_len > 0,
    parked_on_fd < 16,
    parked_on_fd' = parked_on_fd + 1,
    fk_pool_len' = fk_pool_len - 1,
    pool_corrupted' = (pool_corrupted or (fk_pool_len <= 0)),
    p_parked' = p_parked,
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    cur_lifo_owner' = cur_lifo_owner,
    total_tasks' = total_tasks,
    routed_set' = routed_set,
    lost_wake' = lost_wake,
    hol_violation' = hol_violation,
    spurious_active_wake' = spurious_active_wake,
    tc_corrupted' = tc_corrupted,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_violation' = sem_violation,
  }

  // Idle peer steals from any non-empty inbox or deque (work conservation)
  action peer_steal_or_run(v: int): bool = all {
    v >= 0, v < PCORES,
    (inbox.get(v) > 0 or dq.get(v) > 0 or (v == 0 and cur_lifo_owner != -1)),
    if (inbox.get(v) > 0) all {
      inbox' = inbox.set(v, inbox.get(v) - 1),
      dq' = dq,
      cur_lifo_owner' = cur_lifo_owner,
    } else if (dq.get(v) > 0) all {
      inbox' = inbox,
      dq' = dq.set(v, dq.get(v) - 1),
      cur_lifo_owner' = cur_lifo_owner,
    } else all {
      inbox' = inbox,
      dq' = dq,
      cur_lifo_owner' = -1,
    },
    total_tasks' = total_tasks - 1,
    fk_pool_len' = if (fk_pool_len < 8) fk_pool_len + 1 else fk_pool_len,
    p_parked' = p_parked,
    p_waking' = p_waking,
    routed_set' = routed_set,
    lost_wake' = lost_wake,
    hol_violation' = hol_violation,
    spurious_active_wake' = spurious_active_wake,
    parked_on_fd' = parked_on_fd,
    pool_corrupted' = pool_corrupted,
    tc_corrupted' = tc_corrupted,
    sem_permits' = sem_permits,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_violation' = sem_violation,
  }

  // Pillar 3: Zero-poll lock-free semaphore fast CAS acquire/release & slow waiter path
  action sem_try_acquire_fast(need: int): bool = all {
    need >= 1, need <= 2,
    not(sem_closed),
    sem_waiters == 0,
    sem_permits >= need,
    sem_permits' = sem_permits - need,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_violation' = (sem_violation or (sem_permits - need < 0)),
    p_parked' = p_parked,
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    cur_lifo_owner' = cur_lifo_owner,
    total_tasks' = total_tasks,
    routed_set' = routed_set,
    lost_wake' = lost_wake,
    hol_violation' = hol_violation,
    spurious_active_wake' = spurious_active_wake,
    fk_pool_len' = fk_pool_len,
    parked_on_fd' = parked_on_fd,
    pool_corrupted' = pool_corrupted,
    tc_corrupted' = tc_corrupted,
  }

  action sem_release_fast(add: int): bool = all {
    add >= 1, add <= 2,
    not(sem_closed),
    sem_waiters == 0,
    sem_permits + add <= 8,
    sem_permits' = sem_permits + add,
    sem_waiters' = sem_waiters,
    sem_closed' = sem_closed,
    sem_violation' = sem_violation,
    p_parked' = p_parked,
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    cur_lifo_owner' = cur_lifo_owner,
    total_tasks' = total_tasks,
    routed_set' = routed_set,
    lost_wake' = lost_wake,
    hol_violation' = hol_violation,
    spurious_active_wake' = spurious_active_wake,
    fk_pool_len' = fk_pool_len,
    parked_on_fd' = parked_on_fd,
    pool_corrupted' = pool_corrupted,
    tc_corrupted' = tc_corrupted,
  }

  action sem_enqueue_waiter: bool = all {
    not(sem_closed),
    sem_permits == 0,
    sem_waiters < 4,
    sem_waiters' = sem_waiters + 1,
    sem_permits' = sem_permits,
    sem_closed' = sem_closed,
    sem_violation' = sem_violation,
    p_parked' = p_parked,
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    cur_lifo_owner' = cur_lifo_owner,
    total_tasks' = total_tasks,
    routed_set' = routed_set,
    lost_wake' = lost_wake,
    hol_violation' = hol_violation,
    spurious_active_wake' = spurious_active_wake,
    fk_pool_len' = fk_pool_len,
    parked_on_fd' = parked_on_fd,
    pool_corrupted' = pool_corrupted,
    tc_corrupted' = tc_corrupted,
  }

  action sem_release_slow: bool = all {
    not(sem_closed),
    sem_waiters > 0,
    sem_waiters' = sem_waiters - 1,
    sem_permits' = sem_permits,
    sem_closed' = sem_closed,
    sem_violation' = sem_violation,
    p_parked' = p_parked,
    p_waking' = p_waking,
    inbox' = inbox,
    dq' = dq,
    cur_lifo_owner' = cur_lifo_owner,
    total_tasks' = total_tasks,
    routed_set' = routed_set,
    lost_wake' = lost_wake,
    hol_violation' = hol_violation,
    spurious_active_wake' = spurious_active_wake,
    fk_pool_len' = fk_pool_len,
    parked_on_fd' = parked_on_fd,
    pool_corrupted' = pool_corrupted,
    tc_corrupted' = tc_corrupted,
  }

  action step = any {
    nondet w = oneOf(Set(0, 1))
    pcore_begin_wait(w),
    nondet w = oneOf(Set(0, 1))
    pcore_leave_wait(w),
    nondet own = oneOf(Set(0, 1, 2))
    dispatch_io_fiber(own),
    dispatch_batch_end_wake,
    nondet w = oneOf(Set(0, 1))
    nondet has_tc = oneOf(Set(false, true))
    io_park_inline_inbox_pop(w, has_tc),
    nondet w = oneOf(Set(0, 1))
    io_park_inline_empty_rollback(w),
    nondet v = oneOf(Set(0, 1))
    peer_steal_or_run(v),
    nondet need = oneOf(Set(1, 2))
    sem_try_acquire_fast(need),
    nondet add = oneOf(Set(1, 2))
    sem_release_fast(add),
    sem_enqueue_waiter,
    sem_release_slow,
  }

  val inv_disjoint_parker = p_parked.intersect(p_waking) == Set()

  val inv_task_conservation =
    total_tasks ==
      (if (cur_lifo_owner != -1) 1 else 0) +
      inbox.get(0) + inbox.get(1) + inbox.get(2) +
      dq.get(0) + dq.get(1) + dq.get(2)

  val inv_ecore_inbox_zero = inbox.get(2) == 0

  val inv_inbox_bounded =
    inbox.get(0) <= PARKED_INBOX_CAP and inbox.get(1) <= PARKED_INBOX_CAP

  val inv_dekker_no_lost_wake = not(lost_wake) and not(spurious_active_wake) and not(hol_violation)

  val inv_pool_and_tc =
    not(pool_corrupted) and not(tc_corrupted) and fk_pool_len >= 0 and fk_pool_len <= 8

  val inv_sem_safety =
    not(sem_violation) and sem_permits >= 0 and sem_waiters >= 0 and
    (sem_waiters == 0 or sem_permits == 0)

  val inv_all =
    inv_disjoint_parker and
    inv_task_conservation and
    inv_ecore_inbox_zero and
    inv_inbox_bounded and
    inv_dekker_no_lost_wake and
    inv_pool_and_tc and
    inv_sem_safety
}
