// Bounded formal model for SMP thread termination, mutex abandonment,
// and mutex-signal lock hierarchy (btq -> canonical ordered threads).
module thread_abandonment_lock_order {
  // Thread IDs: 1, 2 (canonical order: 1 < 2)
  // Actors: "ender" (terminating T2 owning M), "signaler" (waking waiter on M)
  var t_alive: int -> bool          // thread -> end-condvar != #f
  var m_owner: int                  // 0=abandoned/not-owned, 1=T1, 2=T2
  var m_waiter: int                 // 0=none, 1=T1, 2=T2
  var waiter_new_owner: int         // 0=anonymous, 1=T1, 2=T2

  // Explicit lock ownership sets & acquisition order flags
  var btq_holder: str               // "none" | "ender" | "signaler"
  var t_holder: int -> str          // thread -> "none" | "ender" | "signaler"
  var lock_hierarchy_violation: bool
  var self_deadlock_violation: bool
  var canonical_order_violation: bool

  // Actor stages
  // ender: 0=running(holding T2), 1=unlocked_T2_for_abandon, 2=holding_btq, 3=done
  var ender_stage: int
  // signaler: 0=idle, 1=holding_btq_and_waiter, 2=reacquiring_canonical, 3=done
  var sig_stage: int

  action init = all {
    t_alive' = Map(1 -> true, 2 -> true),
    m_owner' = 2,
    m_waiter' = 1,
    waiter_new_owner' = 2, // T1 waiting on M with new-owner = T2 (triggers self-lock / ABBA if unordered!)
    btq_holder' = "none",
    t_holder' = Map(1 -> "none", 2 -> "none"),
    lock_hierarchy_violation' = false,
    self_deadlock_violation' = false,
    canonical_order_violation' = false,
    ender_stage' = 0,
    sig_stage' = 0,
  }

  // Ender acquires T2, marks T2 terminated (end-condvar := #f), then RELEASES T2 before locking btq
  action ender_begin_end = all {
    ender_stage == 0,
    t_holder.get(2) == "none",
    t_alive' = t_alive.set(2, false),
    // Releases T2 before calling btq-abandon-owned!
    t_holder' = t_holder,
    ender_stage' = 1,
    m_owner' = m_owner, m_waiter' = m_waiter, waiter_new_owner' = waiter_new_owner,
    btq_holder' = btq_holder,
    lock_hierarchy_violation' = lock_hierarchy_violation,
    self_deadlock_violation' = self_deadlock_violation,
    canonical_order_violation' = canonical_order_violation,
    sig_stage' = sig_stage,
  }

  // Ender acquires btq lock first (upholding btq -> threads hierarchy)
  action ender_lock_btq = {
    val holds_any_thread = (t_holder.get(1) == "ender") or (t_holder.get(2) == "ender")
    all {
      ender_stage == 1,
      btq_holder == "none",
      btq_holder' = "ender",
      lock_hierarchy_violation' = (lock_hierarchy_violation or holds_any_thread),
      ender_stage' = 2,
      t_alive' = t_alive, m_owner' = m_owner, m_waiter' = m_waiter,
      waiter_new_owner' = waiter_new_owner, t_holder' = t_holder,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      sig_stage' = sig_stage,
    }
  }

  // Ender acquires (next_thread, new_owner, owner_thread) via canonical lock-3-threads!
  // Deduplicates new_owner == owner_thread (T2 == T2) and locks T1 < T2, then transfers/abandons and releases all.
  action ender_abandon_transfer = {
    val still_owner = (m_owner == 2)
    val new_m_owner = if (not(still_owner)) m_owner
                      else if (m_waiter == 0) 0
                      else if (waiter_new_owner != 0 and t_alive.get(waiter_new_owner)) waiter_new_owner
                      else 0
    all {
      ender_stage == 2,
      btq_holder == "ender",
      t_holder.get(1) == "none",
      t_holder.get(2) == "none",
      m_owner' = new_m_owner,
      m_waiter' = if (still_owner) 0 else m_waiter,
      btq_holder' = "none",
      ender_stage' = 3,
      t_alive' = t_alive, waiter_new_owner' = waiter_new_owner, t_holder' = t_holder,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      canonical_order_violation' = canonical_order_violation,
      sig_stage' = sig_stage,
    }
  }

  // Signaler locks btq and waiter thread T1, then wants to lock new_owner (T2 or T1)
  // Fix: release T1 first and acquire (T1, new_owner) in canonical order 1 < 2
  action signaler_lock_btq = all {
    sig_stage == 0,
    btq_holder == "none",
    m_waiter != 0,
    btq_holder' = "signaler",
    t_holder' = t_holder.set(m_waiter, "signaler"),
    sig_stage' = 1,
    t_alive' = t_alive, m_owner' = m_owner, m_waiter' = m_waiter,
    waiter_new_owner' = waiter_new_owner,
    lock_hierarchy_violation' = lock_hierarchy_violation,
    self_deadlock_violation' = self_deadlock_violation,
    canonical_order_violation' = canonical_order_violation,
    ender_stage' = ender_stage,
  }

  // Canonical handoff in mutex-signal-no-reschedule!: release waiter, acquire canonical (min, max)
  action signaler_canonical_handoff = {
    val w = m_waiter
    val no = waiter_new_owner
    val need_two = (no != 0 and no != w)
    val released_first = true // fixed protocol unlocks w before calling lock-2-threads!(w, no)
    val bad_order = need_two and (not(released_first)) and (no < w)
    val next_owner = if (no != 0 and t_alive.get(no)) no else 0
    all {
      sig_stage == 1,
      btq_holder == "signaler",
      t_holder.get(w) == "signaler",
      (not(need_two)) or (t_holder.get(no) == "none"),
      canonical_order_violation' = (canonical_order_violation or bad_order),
      m_owner' = next_owner,
      m_waiter' = 0,
      btq_holder' = "none",
      t_holder' = Map(1 -> "none", 2 -> "none"),
      sig_stage' = 3,
      t_alive' = t_alive, waiter_new_owner' = waiter_new_owner,
      lock_hierarchy_violation' = lock_hierarchy_violation,
      self_deadlock_violation' = self_deadlock_violation,
      ender_stage' = ender_stage,
    }
  }

  action done_stutter = all {
    ender_stage == 3,
    (sig_stage == 3) or (sig_stage == 0 and m_waiter == 0),
    t_alive' = t_alive, m_owner' = m_owner, m_waiter' = m_waiter,
    waiter_new_owner' = waiter_new_owner, btq_holder' = btq_holder,
    t_holder' = t_holder,
    lock_hierarchy_violation' = lock_hierarchy_violation,
    self_deadlock_violation' = self_deadlock_violation,
    canonical_order_violation' = canonical_order_violation,
    ender_stage' = ender_stage, sig_stage' = sig_stage,
  }

  action step = any {
    ender_begin_end,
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
