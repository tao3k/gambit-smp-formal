// -*- mode: quint -*-
// Program P68 (Stage M116 / Phase C169) 1-to-1 SMP Concurrency Model:
//   1. Pillar 1 — Per-Worker Packed 64-Bit Bitmask Parker (atomics.scm):
//      Each tier packs (waking_32 << 32) | parked_32 into one 64-bit atomic
//      word (p_bits / e_bits). Targeted wake_worker(wid) and generic wake_n
//      atomically move bits parked -> waking in one CAS while honoring
//      k = popcount(waking_32) over-wake suppression; leave_wait clears both
//      bits atomically (zero stuck waking bits). Conditional E-core timer
//      deferral checks (low32(p_bits) != 0).
//   2. Pillar 2 — Surplus Parked-P-Core Affinity Inbox (context.scm + io/reactor.scm + scheduler.scm):
//      Surplus I/O wakeups (cur_lifo != #f) whose owner is a parked P-core
//      (owner < pcores && bit in p_bits) route to inboxes[owner] with exact
//      conservation (inbox_count + in_flight_adds - in_flight_subs == in_slots)
//      and pre-driver fallback steal eliminating inbox-park livelock.
//   3. Pillar 3 — Zero-Spurious Steal-Cascade (scheduler.scm):
//      %worker-try-steal emits a cascade wake ONLY when victim deque remains
//      non-empty, and never wakes kqueue drivers when I/O reactor is active.

module fiber_p68_affinity_inbox_directed_parker_smp {
  // === Pillar 1: Packed (waking_32 << 32) | parked_32 Bitmask Parker (P: 0,1; E: 2,3) ===
  var p_mask: Set[int]          // low32 parked P-cores
  var p_waking: Set[int]        // high32 in-flight waking P-cores (disjoint from p_mask!)
  var e_mask: Set[int]          // low32 parked E-cores
  var e_waking: Set[int]        // high32 in-flight waking E-cores (disjoint from e_mask!)
  var w_seq: int -> int         // per-worker monotonic wakeup sequence
  var e_woke_while_p_idle: bool

  // === Pillar 2: Lock-Free 8-Slot Inbox Conservation State (modeled for worker 0) ===
  var in_slots: int             // 0..8 occupied slots
  var in_flight_adds: int       // producers between slot_cas(#f->fk) and fetch_add(+1)
  var in_flight_subs: int       // consumers between slot_cas(fk->#f) and fetch_sub(-1)
  var inbox_count: int          // atomic counter in parker->workers[0].inbox_count
  var total_pushed: int
  var total_popped: int

  // === Pillar 3: Steal-Cascade Guard State ===
  var sc_victim_rem: int
  var sc_io_active: bool
  var sc_woke_sleeper: bool
  var sc_woke_io: bool

  pure def ecore_timer_wait_us(pm: Set[int], timer_rem: int): int =
    if (size(pm) > 0) 10000 else timer_rem

  action init = all {
    p_mask' = Set(),
    p_waking' = Set(),
    e_mask' = Set(),
    e_waking' = Set(),
    w_seq' = Map(0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0),
    e_woke_while_p_idle' = false,
    in_slots' = 0,
    in_flight_adds' = 0,
    in_flight_subs' = 0,
    inbox_count' = 0,
    total_pushed' = 0,
    total_popped' = 0,
    sc_victim_rem' = 0,
    sc_io_active' = false,
    sc_woke_sleeper' = false,
    sc_woke_io' = false,
  }

  // Worker wid enters OS wait (sets parked bit in p_mask or e_mask; waking bit is 0)
  action p1_begin_wait = all {
    nondet wid = oneOf(Set(0, 1, 2, 3))
    val is_e = wid >= 2
    all {
      if (is_e) (not(in(wid, e_mask)) and not(in(wid, e_waking)))
      else (not(in(wid, p_mask)) and not(in(wid, p_waking))),
      p_mask' = if (is_e) p_mask else union(p_mask, Set(wid)),
      p_waking' = p_waking,
      e_mask' = if (is_e) union(e_mask, Set(wid)) else e_mask,
      e_waking' = e_waking,
      w_seq' = w_seq,
      e_woke_while_p_idle' = false,
      in_slots' = in_slots, in_flight_adds' = in_flight_adds,
      in_flight_subs' = in_flight_subs, inbox_count' = inbox_count,
      total_pushed' = total_pushed, total_popped' = total_popped,
      sc_victim_rem' = sc_victim_rem, sc_io_active' = sc_io_active,
      sc_woke_sleeper' = sc_woke_sleeper, sc_woke_io' = sc_woke_io,
    }
  }

  // Worker wid leaves OS wait (atomic fetch_and clearing BOTH parked and waking bits)
  action p1_leave_wait = all {
    nondet wid = oneOf(Set(0, 1, 2, 3))
    val is_e = wid >= 2
    all {
      if (is_e) (in(wid, e_mask) or in(wid, e_waking))
      else (in(wid, p_mask) or in(wid, p_waking)),
      p_mask' = if (is_e) p_mask else exclude(p_mask, Set(wid)),
      p_waking' = if (is_e) p_waking else exclude(p_waking, Set(wid)),
      e_mask' = if (is_e) exclude(e_mask, Set(wid)) else e_mask,
      e_waking' = if (is_e) exclude(e_waking, Set(wid)) else e_waking,
      w_seq' = w_seq,
      e_woke_while_p_idle' = false,
      in_slots' = in_slots, in_flight_adds' = in_flight_adds,
      in_flight_subs' = in_flight_subs, inbox_count' = inbox_count,
      total_pushed' = total_pushed, total_popped' = total_popped,
      sc_victim_rem' = sc_victim_rem, sc_io_active' = sc_io_active,
      sc_woke_sleeper' = sc_woke_sleeper, sc_woke_io' = sc_woke_io,
    }
  }

  // Targeted affinity wake of specific parked P-core wid (atomic parked -> waking CAS)
  action p1_wake_worker = all {
    nondet wid = oneOf(Set(0, 1))
    val was_parked = in(wid, p_mask)
    all {
      p_mask' = exclude(p_mask, Set(wid)),
      p_waking' = if (was_parked) union(p_waking, Set(wid)) else p_waking,
      e_mask' = e_mask,
      e_waking' = e_waking,
      w_seq' = if (was_parked) set(w_seq, wid, get(w_seq, wid) + 1) else w_seq,
      e_woke_while_p_idle' = false,
      in_slots' = in_slots, in_flight_adds' = in_flight_adds,
      in_flight_subs' = in_flight_subs, inbox_count' = inbox_count,
      total_pushed' = total_pushed, total_popped' = total_popped,
      sc_victim_rem' = sc_victim_rem, sc_io_active' = sc_io_active,
      sc_woke_sleeper' = sc_woke_sleeper, sc_woke_io' = sc_woke_io,
    }
  }

  // Generic P-core-first wake_one honoring in-flight waking suppression (km != 0 => 0 extra wake)
  action p1_wake_generic_one = all {
    val p_inflight = size(p_waking) > 0
    val e_inflight = size(e_waking) > 0
    val has_p = size(p_mask) > 0
    val picked = if (p_inflight) -1
                 else if (in(0, p_mask)) 0
                 else if (in(1, p_mask)) 1
                 else if (e_inflight) -1
                 else if (in(2, e_mask)) 2
                 else if (in(3, e_mask)) 3
                 else -1
    all {
      p_mask' = if (picked == 0 or picked == 1) exclude(p_mask, Set(picked)) else p_mask,
      p_waking' = if (picked == 0 or picked == 1) union(p_waking, Set(picked)) else p_waking,
      e_mask' = if (picked == 2 or picked == 3) exclude(e_mask, Set(picked)) else e_mask,
      e_waking' = if (picked == 2 or picked == 3) union(e_waking, Set(picked)) else e_waking,
      w_seq' = if (picked >= 0) set(w_seq, picked, get(w_seq, picked) + 1) else w_seq,
      e_woke_while_p_idle' = (picked >= 2 and (has_p or p_inflight)),
      in_slots' = in_slots, in_flight_adds' = in_flight_adds,
      in_flight_subs' = in_flight_subs, inbox_count' = inbox_count,
      total_pushed' = total_pushed, total_popped' = total_popped,
      sc_victim_rem' = sc_victim_rem, sc_io_active' = sc_io_active,
      sc_woke_sleeper' = sc_woke_sleeper, sc_woke_io' = sc_woke_io,
    }
  }

  // Wake all (shutdown / quiescence / evict): atomically moves all parked -> waking on BOTH tiers
  action p1_wake_all = all {
    p_mask' = Set(),
    p_waking' = union(p_waking, p_mask),
    e_mask' = Set(),
    e_waking' = union(e_waking, e_mask),
    w_seq' = Map(
      0 -> (if (in(0, p_mask)) get(w_seq, 0) + 1 else get(w_seq, 0)),
      1 -> (if (in(1, p_mask)) get(w_seq, 1) + 1 else get(w_seq, 1)),
      2 -> (if (in(2, e_mask)) get(w_seq, 2) + 1 else get(w_seq, 2)),
      3 -> (if (in(3, e_mask)) get(w_seq, 3) + 1 else get(w_seq, 3))
    ),
    e_woke_while_p_idle' = false,
    in_slots' = in_slots, in_flight_adds' = in_flight_adds,
    in_flight_subs' = in_flight_subs, inbox_count' = inbox_count,
    total_pushed' = total_pushed, total_popped' = total_popped,
    sc_victim_rem' = sc_victim_rem, sc_io_active' = sc_io_active,
    sc_woke_sleeper' = sc_woke_sleeper, sc_woke_io' = sc_woke_io,
  }

  // Pillar 2: Producer step A (slot_cas #f -> fk into 8-slot inbox)
  action p2_push_slot = all {
    in_slots < 8,
    in_slots' = in_slots + 1,
    in_flight_adds' = in_flight_adds + 1,
    in_flight_subs' = in_flight_subs,
    inbox_count' = inbox_count,
    total_pushed' = total_pushed + 1,
    total_popped' = total_popped,
    p_mask' = p_mask, p_waking' = p_waking, e_mask' = e_mask, e_waking' = e_waking, w_seq' = w_seq, e_woke_while_p_idle' = false,
    sc_victim_rem' = sc_victim_rem, sc_io_active' = sc_io_active,
    sc_woke_sleeper' = sc_woke_sleeper, sc_woke_io' = sc_woke_io,
  }

  // Pillar 2: Producer step B (fetch_add(&inbox_count, 1, SEQ_CST))
  action p2_finish_add = all {
    in_flight_adds > 0,
    in_slots' = in_slots,
    in_flight_adds' = in_flight_adds - 1,
    in_flight_subs' = in_flight_subs,
    inbox_count' = inbox_count + 1,
    total_pushed' = total_pushed,
    total_popped' = total_popped,
    p_mask' = p_mask, p_waking' = p_waking, e_mask' = e_mask, e_waking' = e_waking, w_seq' = w_seq, e_woke_while_p_idle' = false,
    sc_victim_rem' = sc_victim_rem, sc_io_active' = sc_io_active,
    sc_woke_sleeper' = sc_woke_sleeper, sc_woke_io' = sc_woke_io,
  }

  // Pillar 2: Consumer step A (guarded by inbox_count > 0; slot_cas fk -> #f)
  action p2_pop_slot = all {
    inbox_count > 0,
    in_slots > 0,
    in_slots' = in_slots - 1,
    in_flight_adds' = in_flight_adds,
    in_flight_subs' = in_flight_subs + 1,
    inbox_count' = inbox_count,
    total_pushed' = total_pushed,
    total_popped' = total_popped + 1,
    p_mask' = p_mask, p_waking' = p_waking, e_mask' = e_mask, e_waking' = e_waking, w_seq' = w_seq, e_woke_while_p_idle' = false,
    sc_victim_rem' = sc_victim_rem, sc_io_active' = sc_io_active,
    sc_woke_sleeper' = sc_woke_sleeper, sc_woke_io' = sc_woke_io,
  }

  // Pillar 2: Consumer step B (fetch_sub(&inbox_count, 1, SEQ_CST))
  action p2_finish_sub = all {
    in_flight_subs > 0,
    in_slots' = in_slots,
    in_flight_adds' = in_flight_adds,
    in_flight_subs' = in_flight_subs - 1,
    inbox_count' = inbox_count - 1,
    total_pushed' = total_pushed,
    total_popped' = total_popped,
    p_mask' = p_mask, p_waking' = p_waking, e_mask' = e_mask, e_waking' = e_waking, w_seq' = w_seq, e_woke_while_p_idle' = false,
    sc_victim_rem' = sc_victim_rem, sc_io_active' = sc_io_active,
    sc_woke_sleeper' = sc_woke_sleeper, sc_woke_io' = sc_woke_io,
  }

  // Pillar 3: Zero-spurious steal-cascade evaluation
  action p3_steal_cascade = all {
    nondet rem = oneOf(Set(0, 1, 4))
    nondet io_on = oneOf(Set(false, true))
    all {
      sc_victim_rem' = rem,
      sc_io_active' = io_on,
      sc_woke_sleeper' = (rem > 0),
      sc_woke_io' = (rem > 0 and not(io_on)),
      p_mask' = p_mask, p_waking' = p_waking, e_mask' = e_mask, e_waking' = e_waking, w_seq' = w_seq, e_woke_while_p_idle' = false,
      in_slots' = in_slots, in_flight_adds' = in_flight_adds,
      in_flight_subs' = in_flight_subs, inbox_count' = inbox_count,
      total_pushed' = total_pushed, total_popped' = total_popped,
    }
  }

  action step = any {
    p1_begin_wait,
    p1_leave_wait,
    p1_wake_worker,
    p1_wake_generic_one,
    p1_wake_all,
    p2_push_slot,
    p2_finish_add,
    p2_pop_slot,
    p2_finish_sub,
    p3_steal_cascade,
  }

  // === Safety, Conservation & Heterogeneous Priority Invariants ===
  val inv_p1_disjoint_masks =
    size(intersect(p_mask, e_mask)) == 0 and
    size(intersect(p_mask, p_waking)) == 0 and
    size(intersect(e_mask, e_waking)) == 0
  val inv_p1_pcore_first = not(e_woke_while_p_idle)
  val inv_p1_conditional_timer =
    ((size(p_mask) == 0) implies (ecore_timer_wait_us(p_mask, 300) == 300)) and
    ((size(p_mask) > 0) implies (ecore_timer_wait_us(p_mask, 300) == 10000))
  val inv_p2_conservation = (inbox_count + in_flight_adds - in_flight_subs) == in_slots
  val inv_p2_task_balance = (total_pushed - total_popped) == in_slots
  val inv_p2_settled_visibility =
    ((in_flight_adds == 0 and in_slots > 0) implies (inbox_count >= in_slots)) and
    ((in_flight_adds == 0 and in_flight_subs == 0) implies (inbox_count == in_slots))
  val inv_p3_zero_spurious_steal =
    ((sc_victim_rem == 0) implies (not(sc_woke_sleeper) and not(sc_woke_io))) and
    (sc_io_active implies not(sc_woke_io))

  val inv_all = all {
    inv_p1_disjoint_masks,
    inv_p1_pcore_first,
    inv_p1_conditional_timer,
    inv_p2_conservation,
    inv_p2_task_balance,
    inv_p2_settled_visibility,
    inv_p3_zero_spurious_steal,
  }
}
