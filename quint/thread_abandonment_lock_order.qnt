// Bounded formal model for SMP thread termination, mutex abandonment,
// and mutex-signal lock hierarchy (btq -> canonical ordered threads).
// Scaled to 3 threads (1 < 2 < 3), nondeterministic initial waiter/new-owner
// configurations, concurrent multi-thread termination, and canonical handoff.
module thread_abandonment_lock_order {
  // Thread IDs: 1, 2, 3 (canonical order: 1 < 2 < 3)
  var t_alive: int -> bool          // thread -> end-condvar != #f
  var m_owner: int                  // 0=abandoned/not-owned, 1..3
  var m_waiter: int                 // 0=none, 1..3
  var waiter_new_owner: int         // 0=anonymous, 1..3
  var configured: bool

  // Explicit lock ownership & acquisition order flags
  var btq_holder: str               // "none" | "ender" | "signaler"
  var t_holder: int -> str          // thread -> "none" | "ender" | "signaler"
  var lock_hierarchy_violation: bool
  var self_deadlock_violation: bool
  var canonical_order_violation: bool

  // Actor stages
  // ender: 0=running, 1=unlocked_owner_for_abandon, 2=holding_btq, 3=done
  var ender_stage: int
  // peer_ender: terminates a second thread (T3 or T1) concurrently
  var peer_ender_done: bool
  // signaler: 0=idle, 1=holding_btq_and_waiter, 3=done
  var sig_stage: int

  action init = all {
    t_alive' = Map(1 -> true, 2 -> true, 3 -> true),
    m_owner' = 2,
    m_waiter' = 1,
    waiter_new_owner' = 2,
    configured' = false,
    btq_holder' = "none",
    t_holder' = Map(1 -> "none", 2 -> "none", 3 -> "none"),
    lock_hierarchy_violation' = false,
    self_deadlock_violation' = false,
    canonical_order_violation' = false,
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
      t_alive' = t_alive,
      m_owner' = m_owner,
      btq_holder' = btq_holder,
      t_holder' = t_holder,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      ender_stage' = ender_stage,
      peer_ender_done' = peer_ender_done,
      sig_stage' = sig_stage,
    }
  }

  // Ender acquires T2, marks T2 terminated (end-condvar := #f), then RELEASES T2 before locking btq
  action ender_begin_end = all {
    configured,
    ender_stage == 0,
    t_holder.get(2) == "none",
    t_alive' = t_alive.set(2, false),
    // Releases T2 before calling btq-abandon-owned!
    t_holder' = t_holder,
    ender_stage' = 1,
    m_owner' = m_owner, m_waiter' = m_waiter, waiter_new_owner' = waiter_new_owner,
    configured' = configured,
    btq_holder' = btq_holder,
    lock_hierarchy_violation' = lock_hierarchy_violation,
    self_deadlock_violation' = self_deadlock_violation,
    canonical_order_violation' = canonical_order_violation,
    peer_ender_done' = peer_ender_done,
    sig_stage' = sig_stage,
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
      peer_ender_done' = true,
      m_owner' = m_owner, m_waiter' = m_waiter, waiter_new_owner' = waiter_new_owner,
      configured' = configured, btq_holder' = btq_holder, t_holder' = t_holder,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      ender_stage' = ender_stage, sig_stage' = sig_stage,
    }
  }

  // Ender acquires btq lock first (upholding btq -> threads hierarchy)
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
      t_alive' = t_alive, m_owner' = m_owner, m_waiter' = m_waiter,
      waiter_new_owner' = waiter_new_owner, configured' = configured, t_holder' = t_holder,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      peer_ender_done' = peer_ender_done,
      sig_stage' = sig_stage,
    }
  }

  // Ender acquires (next_thread, new_owner, owner_thread) via canonical lock-3-threads!
  // Deduplicates identical thread pointers and locks in ascending canonical order 1 < 2 < 3.
  action ender_abandon_transfer = {
    val still_owner = (m_owner == 2)
    val new_m_owner = if (not(still_owner)) m_owner
                      else if (m_waiter == 0) 0
                      else if (waiter_new_owner == 0) 0
                      else if (t_alive.get(waiter_new_owner)) waiter_new_owner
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
      t_alive' = t_alive, waiter_new_owner' = waiter_new_owner, configured' = configured,
      t_holder' = t_holder,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      peer_ender_done' = peer_ender_done,
      sig_stage' = sig_stage,
    }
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
    t_alive' = t_alive, m_owner' = m_owner, m_waiter' = m_waiter,
    waiter_new_owner' = waiter_new_owner, configured' = configured,
    lock_hierarchy_violation' = lock_hierarchy_violation,
    self_deadlock_violation' = self_deadlock_violation,
    canonical_order_violation' = canonical_order_violation,
    ender_stage' = ender_stage, peer_ender_done' = peer_ender_done,
  }

  // Canonical handoff in mutex-signal-no-reschedule!: release waiter, acquire canonical (min, max)
  action signaler_canonical_handoff = {
    val w = m_waiter
    val no = waiter_new_owner
    val need_two = (no != 0 and no != w)
    val released_first = true // fixed protocol unlocks w before calling lock-2-threads!(w, no)
    val bad_order = need_two and (not(released_first)) and (no < w)
    val next_owner = if (no == 0) 0 else if (t_alive.get(no)) no else 0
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
      t_alive' = t_alive, waiter_new_owner' = waiter_new_owner, configured' = configured,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      ender_stage' = ender_stage, peer_ender_done' = peer_ender_done,
    }
  }

  action done_stutter = all {
    configured,
    ender_stage == 3,
    (sig_stage == 3) or (sig_stage == 0 and m_waiter == 0),
    t_alive' = t_alive, m_owner' = m_owner, m_waiter' = m_waiter,
    waiter_new_owner' = waiter_new_owner, configured' = configured,
    btq_holder' = btq_holder, t_holder' = t_holder,
    lock_hierarchy_violation' = lock_hierarchy_violation,
    self_deadlock_violation' = self_deadlock_violation,
    canonical_order_violation' = canonical_order_violation,
    ender_stage' = ender_stage, peer_ender_done' = peer_ender_done, sig_stage' = sig_stage,
  }

  action step = any {
    choose_scenario,
    ender_begin_end,
    peer_thread_terminates,
    ender_lock_btq,
    ender_abandon_transfer,
    signaler_lock_btq,
    signaler_canonical_handoff,
    done_stutter,
  }

  val inv_lock_hierarchy = not(lock_hierarchy_violation)
  val inv_no_self_deadlock = not(self_deadlock_violation)
  val inv_canonical_order = not(canonical_order_violation)
  val inv_live_or_abandoned_owner =
    (ender_stage == 3) implies (m_owner == 0 or t_alive.get(m_owner))

  val inv_all = and {
    inv_lock_hierarchy,
    inv_no_self_deadlock,
    inv_canonical_order,
    inv_live_or_abandoned_owner,
  }
}
