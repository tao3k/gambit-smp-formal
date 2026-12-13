// Multi-actor interleaving specification for SMP device condvar btq-deq
// ownership and broadcast (`##thread-check-devices!`,
// `##device-condvar-broadcast-no-reschedule!`, and `##wait-for-io!`).
//
// Models two processors (P0, P1) sharing a device condvar whose circular
// btq-deq links (`next`, `prev`) are written as two separate non-atomic stores
// in `macro-btq-deq-init!` (`next := self; prev := self`), including weak-memory
// store reordering on ARM64/PSO.

module device_condvar_btq_deq_interleaving {
  // Red-team mutant toggles (all true in the verified fix).
  val broadcast_locks_condvar = true
  val broadcast_locks_proc = true
  val broadcast_keeps_condvar_lock_until_signal = true

  // Lock ownership: "none", "p0", "p1"
  var cv_lock: str
  var p0_lock: str
  var p1_lock: str

  // Processor btq-deq membership for the shared device condvar
  var p0_has_cv: bool
  var p1_has_cv: bool

  // Non-atomic link fields of condvar: "p0", "p1", or "self"
  var cv_next: str
  var cv_prev: str

  // Waiting threads in condvar BTQ
  var waiter_a_waiting: bool
  var waiter_b_waiting: bool
  var waiter_b_done: bool

  // P0 state machine for ##device-condvar-broadcast-no-reschedule!
  // "idle" -> "locked_cv" -> "detaching_1" -> "detaching_2" -> "signaling" -> "done"
  var p0_pc: str

  // P1 state machine for ##wait-for-io! on the SAME device condvar
  // "idle" -> "locked_cv" -> "checked_prev" -> "done"
  var p1_pc: str
  var p1_saw_detached: bool

  // Violation ghost flags
  var unlocked_deq_mutation: bool
  var torn_link_observed: bool
  var lock_order_inverted: bool
  var lost_wakeup_observed: bool

  action init = all {
    cv_lock' = "none",
    p0_lock' = "none",
    p1_lock' = "none",
    p0_has_cv' = true,
    p1_has_cv' = false,
    cv_next' = "p0",
    cv_prev' = "p0",
    waiter_a_waiting' = true,
    waiter_b_waiting' = false,
    waiter_b_done' = false,
    p0_pc' = "idle",
    p1_pc' = "idle",
    p1_saw_detached' = false,
    unlocked_deq_mutation' = false,
    torn_link_observed' = false,
    lock_order_inverted' = false,
    lost_wakeup_observed' = false,
  }

  // P0 Step 1: Enter ##device-condvar-broadcast-no-reschedule! (P0 lock already released by caller)
  action p0_enter_broadcast = all {
    p0_pc == "idle",
    if (broadcast_locks_condvar) (cv_lock == "none") else true,
    cv_lock' = if (broadcast_locks_condvar) "p0" else cv_lock,
    lock_order_inverted' = (lock_order_inverted or (broadcast_locks_condvar and (p0_lock == "p0"))),
    p0_pc' = "locked_cv",
    p0_lock' = p0_lock,
    p1_lock' = p1_lock,
    p0_has_cv' = p0_has_cv,
    p1_has_cv' = p1_has_cv,
    cv_next' = cv_next,
    cv_prev' = cv_prev,
    waiter_a_waiting' = waiter_a_waiting,
    waiter_b_waiting' = waiter_b_waiting,
    waiter_b_done' = waiter_b_done,
    p1_pc' = p1_pc,
    p1_saw_detached' = p1_saw_detached,
    unlocked_deq_mutation' = unlocked_deq_mutation,
    torn_link_observed' = torn_link_observed,
    lost_wakeup_observed' = lost_wakeup_observed,
  }

  // P0 Step 2: Acquire P0 lock (respecting condvar -> processor order) and unlink from P0's btq-deq,
  // writing FIRST store of macro-btq-deq-init! (prev := self, modeling ARM64/PSO reordering).
  action p0_detach_step1 = all {
    p0_pc == "locked_cv",
    if (broadcast_locks_proc) (p0_lock == "none") else true,
    p0_lock' = if (broadcast_locks_proc) "p0" else p0_lock,
    unlocked_deq_mutation' = (unlocked_deq_mutation or not (broadcast_locks_condvar and broadcast_locks_proc)),
    p0_has_cv' = false,
    cv_prev' = "self",
    p0_pc' = "detaching_1",
    cv_lock' = cv_lock,
    p1_lock' = p1_lock,
    p1_has_cv' = p1_has_cv,
    cv_next' = cv_next,
    waiter_a_waiting' = waiter_a_waiting,
    waiter_b_waiting' = waiter_b_waiting,
    waiter_b_done' = waiter_b_done,
    p1_pc' = p1_pc,
    p1_saw_detached' = p1_saw_detached,
    torn_link_observed' = torn_link_observed,
    lock_order_inverted' = lock_order_inverted,
    lost_wakeup_observed' = lost_wakeup_observed,
  }

  // P0 Step 3: Write SECOND store of macro-btq-deq-init! (next := self) and release P0 lock.
  // If P1 concurrently spliced condvar into P1's btq-deq between step1 and step2,
  // writing cv_next' = "self" severs P1's circular btq-deq into a self-loop!
  action p0_detach_step2 = all {
    p0_pc == "detaching_1",
    torn_link_observed' = (torn_link_observed or p1_has_cv),
    cv_next' = "self",
    p0_lock' = if (broadcast_locks_proc) "none" else p0_lock,
    // Mutant M3: prematurely release condvar lock before signaling waiters!
    cv_lock' = if (broadcast_locks_condvar and not(broadcast_keeps_condvar_lock_until_signal)) "none" else cv_lock,
    p0_pc' = "signaling",
    p1_lock' = p1_lock,
    p0_has_cv' = p0_has_cv,
    p1_has_cv' = p1_has_cv,
    cv_prev' = cv_prev,
    waiter_a_waiting' = waiter_a_waiting,
    waiter_b_waiting' = waiter_b_waiting,
    waiter_b_done' = waiter_b_done,
    p1_pc' = p1_pc,
    p1_saw_detached' = p1_saw_detached,
    unlocked_deq_mutation' = unlocked_deq_mutation,
    lock_order_inverted' = lock_order_inverted,
    lost_wakeup_observed' = lost_wakeup_observed,
  }

  // P0 Step 4: Wake all waiting threads on condvar BTQ and release condvar lock.
  // If condvar lock was NOT held (mutants), acquire it now for ##condvar-signal-no-reschedule!.
  action p0_signal_all = all {
    p0_pc == "signaling",
    if (not(broadcast_locks_condvar) or not(broadcast_keeps_condvar_lock_until_signal))
      (cv_lock == "none")
    else
      (cv_lock == "p0"),
    waiter_a_waiting' = false,
    waiter_b_waiting' = false,
    waiter_b_done' = (waiter_b_done or waiter_b_waiting),
    cv_lock' = "none",
    p0_pc' = "done",
    p0_lock' = p0_lock,
    p1_lock' = p1_lock,
    p0_has_cv' = p0_has_cv,
    p1_has_cv' = p1_has_cv,
    cv_next' = cv_next,
    cv_prev' = cv_prev,
    p1_pc' = p1_pc,
    p1_saw_detached' = p1_saw_detached,
    unlocked_deq_mutation' = unlocked_deq_mutation,
    torn_link_observed' = torn_link_observed,
    lock_order_inverted' = lock_order_inverted,
    lost_wakeup_observed' = lost_wakeup_observed,
  }

  // P1 Step 1: ##wait-for-io! acquires condvar lock, inserts waiter B, acquires P1 lock,
  // and checks (eq? (macro-btq-deq-prev condvar) condvar).
  action p1_wait_for_io_enter = all {
    p1_pc == "idle",
    cv_lock == "none",
    p1_lock == "none",
    cv_lock' = "p1",
    p1_lock' = "p1",
    waiter_b_waiting' = true,
    p1_saw_detached' = (cv_prev == "self"),
    p1_pc' = "checked_prev",
    p0_lock' = p0_lock,
    p0_has_cv' = p0_has_cv,
    p1_has_cv' = p1_has_cv,
    cv_next' = cv_next,
    cv_prev' = cv_prev,
    waiter_a_waiting' = waiter_a_waiting,
    waiter_b_done' = waiter_b_done,
    p0_pc' = p0_pc,
    unlocked_deq_mutation' = unlocked_deq_mutation,
    torn_link_observed' = torn_link_observed,
    lock_order_inverted' = lock_order_inverted,
    lost_wakeup_observed' = lost_wakeup_observed,
  }

  // P1 Step 2: If condvar was detached, insert into P1's btq-deq; then release P1 and condvar locks.
  // Also checks if P0 dropped condvar lock between detach and signal while P1 saw stale/inconsistent state.
  action p1_wait_for_io_commit = all {
    p1_pc == "checked_prev",
    p1_has_cv' = if (p1_saw_detached) true else p1_has_cv,
    cv_next' = if (p1_saw_detached) "p1" else cv_next,
    cv_prev' = if (p1_saw_detached) "p1" else cv_prev,
    // If P0 dropped cv_lock between detach and signal, P1 inserted condvar into P1's btq-deq
    // while P0's stale signal is still in flight (double-wakeup / orphan monitoring race).
    lost_wakeup_observed' = (lost_wakeup_observed or (p1_saw_detached and (p0_pc == "signaling"))),
    p1_lock' = "none",
    cv_lock' = "none",
    p1_pc' = "done",
    p0_lock' = p0_lock,
    p0_has_cv' = p0_has_cv,
    waiter_a_waiting' = waiter_a_waiting,
    waiter_b_waiting' = waiter_b_waiting,
    waiter_b_done' = waiter_b_done,
    p0_pc' = p0_pc,
    p1_saw_detached' = p1_saw_detached,
    unlocked_deq_mutation' = unlocked_deq_mutation,
    torn_link_observed' = torn_link_observed,
    lock_order_inverted' = lock_order_inverted,
  }

  action stutter = all {
    p0_pc == "done",
    p1_pc == "done",
    cv_lock' = cv_lock,
    p0_lock' = p0_lock,
    p1_lock' = p1_lock,
    p0_has_cv' = p0_has_cv,
    p1_has_cv' = p1_has_cv,
    cv_next' = cv_next,
    cv_prev' = cv_prev,
    waiter_a_waiting' = waiter_a_waiting,
    waiter_b_waiting' = waiter_b_waiting,
    waiter_b_done' = waiter_b_done,
    p0_pc' = p0_pc,
    p1_pc' = p1_pc,
    p1_saw_detached' = p1_saw_detached,
    unlocked_deq_mutation' = unlocked_deq_mutation,
    torn_link_observed' = torn_link_observed,
    lock_order_inverted' = lock_order_inverted,
    lost_wakeup_observed' = lost_wakeup_observed,
  }

  action step = any {
    p0_enter_broadcast,
    p0_detach_step1,
    p0_detach_step2,
    p0_signal_all,
    p1_wait_for_io_enter,
    p1_wait_for_io_commit,
    stutter,
  }

  val inv_no_unlocked_deq_mutation = not(unlocked_deq_mutation)
  val inv_no_torn_p1_deq = not(torn_link_observed) and (p1_has_cv implies (cv_next == "p1" and cv_prev == "p1"))
  val inv_unique_processor_owner = not(p0_has_cv and p1_has_cv)
  val inv_lock_order = not(lock_order_inverted)
  val inv_no_lost_or_racy_wakeup =
    not(lost_wakeup_observed) and
    ((p0_pc == "done" and p1_pc == "done" and waiter_b_waiting) implies (p0_has_cv or p1_has_cv))

  val inv_all =
    inv_no_unlocked_deq_mutation and
    inv_no_torn_p1_deq and
    inv_unique_processor_owner and
    inv_lock_order and
    inv_no_lost_or_racy_wakeup
}
