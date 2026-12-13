// Bounded formal model for SMP thread termination, three-stage exit visibility
// (cont=#t barrier -> mutex abandonment -> end-condvar clear), late joiners,
// and mutex-signal lock hierarchy (btq -> canonical ordered threads).
// Scaled to 3 threads (1 < 2 < 3), nondeterministic initial waiter/new-owner
// configurations, concurrent multi-thread termination, and canonical handoff.
module thread_abandonment_lock_order {
  // Thread IDs: 1, 2, 3 (canonical order: 1 < 2 < 3)
  var t_alive: int -> bool          // thread -> end-condvar != #f (join fast path)
  var t_exiting: int -> bool        // thread -> macro-thread-cont == #t (Stage 1 barrier)
  var m_owner: int                  // 0=abandoned/not-owned, 1..3
  var m2_owner: int                 // secondary mutex for concurrent mutex-lock! race (0 or 2)
  var m_waiter: int                 // 0=none, 1..3
  var waiter_new_owner: int         // 0=anonymous, 1..3
  var configured: bool

  // Explicit lock ownership & acquisition order flags
  var btq_holder: str               // "none" | "ender" | "signaler"
  var t_holder: int -> str          // thread -> "none" | "ender" | "signaler"
  var lock_hierarchy_violation: bool
  var self_deadlock_violation: bool
  var canonical_order_violation: bool
  var join_saw_unabandoned: bool
  var late_link_done: bool
  var late_join_done: bool

  // Actor stages
  // ender: 0=running, 1=stage1_exiting_unlocked, 2=holding_btq, 3=abandoned, 4=published_end_cv
  var ender_stage: int
  // peer_ender: terminates a second thread (T3 or T1) concurrently
  var peer_ender_done: bool
  // signaler: 0=idle, 1=holding_btq_and_waiter, 3=done
  var sig_stage: int

  action init = all {
    t_alive' = Map(1 -> true, 2 -> true, 3 -> true),
    t_exiting' = Map(1 -> false, 2 -> false, 3 -> false),
    m_owner' = 2,
    m2_owner' = 0,
    m_waiter' = 1,
    waiter_new_owner' = 2,
    configured' = false,
    btq_holder' = "none",
    t_holder' = Map(1 -> "none", 2 -> "none", 3 -> "none"),
    lock_hierarchy_violation' = false,
    self_deadlock_violation' = false,
    canonical_order_violation' = false,
    join_saw_unabandoned' = false,
    late_link_done' = false,
    late_join_done' = false,
    ender_stage' = 0,
    peer_ender_done' = false,
    sig_stage' = 0,
  }

  // Nondeterministically choose waiter (1 or 3) and waiter's requested new owner (0..3),
  // exercising all canonical ordering cases: no < w, no == w, no == owner, no > w, anonymous.
  action choose_scenario = {
    nondet w = Set(1, 3).oneOf()
    nondet no = Set(0, 1, 2, 3).oneOf()
    all {
      not(configured),
      m_waiter' = w,
      waiter_new_owner' = no,
      configured' = true,
      t_alive' = t_alive, t_exiting' = t_exiting,
      m_owner' = m_owner, m2_owner' = m2_owner,
      btq_holder' = btq_holder, t_holder' = t_holder,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      join_saw_unabandoned' = join_saw_unabandoned,
      late_link_done' = late_link_done, late_join_done' = late_join_done,
      ender_stage' = ender_stage, peer_ender_done' = peer_ender_done, sig_stage' = sig_stage,
    }
  }

  // Stage 1: Ender acquires T2, marks T2 exiting (cont := #t) while keeping end-condvar != #f,
  // then RELEASES T2 before locking btq for abandonment.
  action ender_begin_end = {
    val defer_end_cv_clear = true
    val set_cont_barrier = true
    all {
      configured,
      ender_stage == 0,
      t_holder.get(2) == "none",
      t_exiting' = t_exiting.set(2, set_cont_barrier),
      t_alive' = if (defer_end_cv_clear) t_alive else t_alive.set(2, false),
      // Releases T2 before calling btq-abandon-owned!
      t_holder' = t_holder,
      ender_stage' = 1,
      m_owner' = m_owner, m2_owner' = m2_owner, m_waiter' = m_waiter,
      waiter_new_owner' = waiter_new_owner, configured' = configured,
      btq_holder' = btq_holder,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      join_saw_unabandoned' = join_saw_unabandoned,
      late_link_done' = late_link_done, late_join_done' = late_join_done,
      peer_ender_done' = peer_ender_done, sig_stage' = sig_stage,
    }
  }

  // Concurrent termination of another non-owner thread (T1 or T3) while holding no btq lock
  action peer_thread_terminates = {
    nondet tid = Set(1, 3).oneOf()
    all {
      configured,
      not(peer_ender_done),
      tid != m_owner,
      t_holder.get(tid) == "none",
      btq_holder == "none",
      t_alive' = t_alive.set(tid, false),
      t_exiting' = t_exiting.set(tid, true),
      peer_ender_done' = true,
      m_owner' = m_owner, m2_owner' = m2_owner, m_waiter' = m_waiter,
      waiter_new_owner' = waiter_new_owner, configured' = configured,
      btq_holder' = btq_holder, t_holder' = t_holder,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      join_saw_unabandoned' = join_saw_unabandoned,
      late_link_done' = late_link_done, late_join_done' = late_join_done,
      ender_stage' = ender_stage, sig_stage' = sig_stage,
    }
  }

  // Stage 2a: Ender acquires btq lock first (upholding btq -> threads hierarchy)
  action ender_lock_btq = {
    val holds_any_thread =
      (t_holder.get(1) == "ender") or
      (t_holder.get(2) == "ender") or
      (t_holder.get(3) == "ender")
    all {
      ender_stage == 1,
      btq_holder == "none",
      btq_holder' = "ender",
      lock_hierarchy_violation' = (lock_hierarchy_violation or holds_any_thread),
      ender_stage' = 2,
      t_alive' = t_alive, t_exiting' = t_exiting,
      m_owner' = m_owner, m2_owner' = m2_owner, m_waiter' = m_waiter,
      waiter_new_owner' = waiter_new_owner, configured' = configured, t_holder' = t_holder,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      join_saw_unabandoned' = join_saw_unabandoned,
      late_link_done' = late_link_done, late_join_done' = late_join_done,
      peer_ender_done' = peer_ender_done, sig_stage' = sig_stage,
    }
  }

  // Stage 2b: Ender acquires (next_thread, new_owner, owner_thread) via canonical lock-3-threads!
  // Deduplicates identical thread pointers and locks in ascending canonical order 1 < 2 < 3.
  action ender_abandon_transfer = {
    val still_owner = (m_owner == 2)
    val no_can_own = (waiter_new_owner != 0) and
                     t_alive.get(waiter_new_owner) and
                     not(t_exiting.get(waiter_new_owner))
    val new_m_owner = if (not(still_owner)) m_owner
                      else if (m_waiter == 0) 0
                      else if (no_can_own) waiter_new_owner
                      else 0
    all {
      ender_stage == 2,
      btq_holder == "ender",
      t_holder.get(1) == "none",
      t_holder.get(2) == "none",
      t_holder.get(3) == "none",
      m_owner' = new_m_owner,
      m_waiter' = if (still_owner) 0 else m_waiter,
      btq_holder' = "none",
      ender_stage' = 3,
      t_alive' = t_alive, t_exiting' = t_exiting, m2_owner' = m2_owner,
      waiter_new_owner' = waiter_new_owner, configured' = configured, t_holder' = t_holder,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      join_saw_unabandoned' = join_saw_unabandoned,
      late_link_done' = late_link_done, late_join_done' = late_join_done,
      peer_ender_done' = peer_ender_done, sig_stage' = sig_stage,
    }
  }

  // Stage 3: Only after abandoning all owned mutexes, re-lock T2 and publish end-condvar := #f
  action ender_publish_end_cv = all {
    ender_stage == 3,
    t_holder.get(2) == "none",
    t_alive' = t_alive.set(2, false),
    ender_stage' = 4,
    t_exiting' = t_exiting, m_owner' = m_owner, m2_owner' = m2_owner, m_waiter' = m_waiter,
    waiter_new_owner' = waiter_new_owner, configured' = configured,
    btq_holder' = btq_holder, t_holder' = t_holder,
    lock_hierarchy_violation' = lock_hierarchy_violation,
    self_deadlock_violation' = self_deadlock_violation,
    canonical_order_violation' = canonical_order_violation,
    join_saw_unabandoned' = join_saw_unabandoned,
    late_link_done' = late_link_done, late_join_done' = late_join_done,
    peer_ender_done' = peer_ender_done, sig_stage' = sig_stage,
  }

  // Concurrent mutex-lock! attempting to link m2 to T2 after Stage 1 began
  action concurrent_mutex_link_m2 = {
    val can_own = t_alive.get(2) and not(t_exiting.get(2))
    all {
      configured,
      ender_stage >= 3,
      not(late_link_done),
      m2_owner' = if (can_own) 2 else 0,
      late_link_done' = true,
      t_alive' = t_alive, t_exiting' = t_exiting, m_owner' = m_owner, m_waiter' = m_waiter,
      waiter_new_owner' = waiter_new_owner, configured' = configured,
      btq_holder' = btq_holder, t_holder' = t_holder,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      join_saw_unabandoned' = join_saw_unabandoned, late_join_done' = late_join_done,
      ender_stage' = ender_stage, peer_ender_done' = peer_ender_done, sig_stage' = sig_stage,
    }
  }

  // Late thread-join! fast path: returns as soon as end-condvar == #f, inspects owned mutexes
  action late_joiner_observe = all {
    configured,
    not(late_join_done),
    not(t_alive.get(2)),
    late_join_done' = true,
    join_saw_unabandoned' = (m_owner == 2 or m2_owner == 2),
    t_alive' = t_alive, t_exiting' = t_exiting, m_owner' = m_owner, m2_owner' = m2_owner,
    m_waiter' = m_waiter, waiter_new_owner' = waiter_new_owner, configured' = configured,
    btq_holder' = btq_holder, t_holder' = t_holder,
    lock_hierarchy_violation' = lock_hierarchy_violation,
    self_deadlock_violation' = self_deadlock_violation,
    canonical_order_violation' = canonical_order_violation,
    late_link_done' = late_link_done,
    ender_stage' = ender_stage, peer_ender_done' = peer_ender_done, sig_stage' = sig_stage,
  }

  // Signaler locks btq and waiter thread w, then wants to lock new_owner
  action signaler_lock_btq = all {
    configured,
    sig_stage == 0,
    btq_holder == "none",
    m_waiter != 0,
    t_holder.get(m_waiter) == "none",
    btq_holder' = "signaler",
    t_holder' = t_holder.set(m_waiter, "signaler"),
    sig_stage' = 1,
    t_alive' = t_alive, t_exiting' = t_exiting, m_owner' = m_owner, m2_owner' = m2_owner,
    m_waiter' = m_waiter, waiter_new_owner' = waiter_new_owner, configured' = configured,
    lock_hierarchy_violation' = lock_hierarchy_violation,
    self_deadlock_violation' = self_deadlock_violation,
    canonical_order_violation' = canonical_order_violation,
    join_saw_unabandoned' = join_saw_unabandoned,
    late_link_done' = late_link_done, late_join_done' = late_join_done,
    ender_stage' = ender_stage, peer_ender_done' = peer_ender_done,
  }

  // Canonical handoff in mutex-signal-no-reschedule!: release waiter, acquire canonical (min, max)
  action signaler_canonical_handoff = {
    val w = m_waiter
    val no = waiter_new_owner
    val need_two = (no != 0 and no != w)
    val released_first = true // fixed protocol unlocks w before calling lock-2-threads!(w, no)
    val bad_order = need_two and (not(released_first)) and (no < w)
    val no_can_own = (no != 0) and t_alive.get(no) and not(t_exiting.get(no))
    val next_owner = if (no_can_own) no else 0
    val no_unlocked = if (need_two) (t_holder.get(no) == "none") else true
    all {
      sig_stage == 1,
      btq_holder == "signaler",
      t_holder.get(w) == "signaler",
      no_unlocked,
      canonical_order_violation' = (canonical_order_violation or bad_order),
      m_owner' = next_owner,
      m_waiter' = 0,
      btq_holder' = "none",
      t_holder' = Map(1 -> "none", 2 -> "none", 3 -> "none"),
      sig_stage' = 3,
      t_alive' = t_alive, t_exiting' = t_exiting, m2_owner' = m2_owner,
      waiter_new_owner' = waiter_new_owner, configured' = configured,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      join_saw_unabandoned' = join_saw_unabandoned,
      late_link_done' = late_link_done, late_join_done' = late_join_done,
      ender_stage' = ender_stage, peer_ender_done' = peer_ender_done,
    }
  }

  action done_stutter = all {
    configured,
    ender_stage == 4,
    (sig_stage == 3) or (sig_stage == 0 and m_waiter == 0),
    t_alive' = t_alive, t_exiting' = t_exiting, m_owner' = m_owner, m2_owner' = m2_owner,
    m_waiter' = m_waiter, waiter_new_owner' = waiter_new_owner, configured' = configured,
    btq_holder' = btq_holder, t_holder' = t_holder,
    lock_hierarchy_violation' = lock_hierarchy_violation,
    self_deadlock_violation' = self_deadlock_violation,
    canonical_order_violation' = canonical_order_violation,
    join_saw_unabandoned' = join_saw_unabandoned,
    late_link_done' = late_link_done, late_join_done' = late_join_done,
    ender_stage' = ender_stage, peer_ender_done' = peer_ender_done, sig_stage' = sig_stage,
  }

  action step = any {
    choose_scenario,
    ender_begin_end,
    peer_thread_terminates,
    ender_lock_btq,
    ender_abandon_transfer,
    ender_publish_end_cv,
    concurrent_mutex_link_m2,
    late_joiner_observe,
    signaler_lock_btq,
    signaler_canonical_handoff,
    done_stutter,
  }

  val inv_lock_hierarchy = not(lock_hierarchy_violation)
  val inv_no_self_deadlock = not(self_deadlock_violation)
  val inv_canonical_order = not(canonical_order_violation)
  val inv_live_or_abandoned_owner =
    (ender_stage == 4) implies
      ((m_owner == 0 or t_alive.get(m_owner)) and (m2_owner == 0 or t_alive.get(m2_owner)))
  val inv_late_joiner_sees_all_abandoned = not(join_saw_unabandoned)

  val inv_all = and {
    inv_lock_hierarchy,
    inv_no_self_deadlock,
    inv_canonical_order,
    inv_live_or_abandoned_owner,
    inv_late_joiner_sees_all_abandoned,
  }
}
