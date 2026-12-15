// -*- mode: quint -*-
// File: "fiber_p43_task_latch_timer_smp.qnt"
// Formal SMP state-machine model for Program P43 (Stage M91 / Phase C144):
//   1. 6-state lock-free waiter-bit fiber-task (0=RUN, 1=RUN_WAITERS, 2=WRITING,
//      3=OK, 4=ERR, 5=ABORTED): concurrent lock-free complete vs abort vs waiter park.
//   2. Waiter-bit packed fiber-latch ((rem << 1) | has_waiters): concurrent
//      countdowns vs waiter registration & lock-free zero-waiter completion.

module fiber_p43_task_latch_timer_smp {

  // =========================================================================
  // 1. 6-State Waiter-Bit fiber-task
  // =========================================================================
  // t_state: 0=RUN, 1=RUN_WAITERS, 2=WRITING, 3=OK, 4=ERR, 5=ABORTED
  var t_state: int
  var t_writer_kind: int     // 0=none, 3=OK, 4=ERR, 5=ABORTED
  var t_val_written: bool
  var t_waiter_parked: bool
  var t_winners: int         // unique writers entering WRITING=2 (must be <= 1)

  // =========================================================================
  // 2. Waiter-Bit Packed fiber-latch (initial rem = 3)
  // =========================================================================
  var l_rem: int             // 0..3
  var l_waitbit: bool        // bit 0 of packed count word
  var l_waiter_parked: bool
  var l_zero_crossings: int  // unique >0 -> 0 crossings (must be <= 1)

  action init = all {
    t_state' = 0,
    t_writer_kind' = 0,
    t_val_written' = false,
    t_waiter_parked' = false,
    t_winners' = 0,
    l_rem' = 3,
    l_waitbit' = false,
    l_waiter_parked' = false,
    l_zero_crossings' = 0,
  }

  // --- fiber-task: lock-free fast complete CAS(0 -> 2) ---
  action task_fast_start = all {
    t_state == 0,
    t_state' = 2,
    t_writer_kind' = 3,
    t_val_written' = t_val_written,
    t_waiter_parked' = t_waiter_parked,
    t_winners' = t_winners + 1,
    l_rem' = l_rem, l_waitbit' = l_waitbit, l_waiter_parked' = l_waiter_parked,
    l_zero_crossings' = l_zero_crossings,
  }

  // --- fiber-task: contended complete or abort CAS(0|1 -> 2) under lock ---
  action task_locked_start = all {
    t_state == 0 or t_state == 1,
    nondet kind = oneOf(Set(3, 4, 5))
    all {
      t_state' = 2,
      t_writer_kind' = kind,
      t_val_written' = t_val_written,
      t_waiter_parked' = if (t_state == 1) false else t_waiter_parked,
      t_winners' = t_winners + 1,
      l_rem' = l_rem, l_waitbit' = l_waitbit, l_waiter_parked' = l_waiter_parked,
      l_zero_crossings' = l_zero_crossings,
    }
  }

  // --- fiber-task: WRITING(2) publishes val and transitions 2 -> target(3/4/5) ---
  action task_publish_finish = all {
    t_state == 2,
    t_state' = t_writer_kind,
    t_writer_kind' = t_writer_kind,
    t_val_written' = true,
    t_waiter_parked' = t_waiter_parked,
    t_winners' = t_winners,
    l_rem' = l_rem, l_waitbit' = l_waitbit, l_waiter_parked' = l_waiter_parked,
    l_zero_crossings' = l_zero_crossings,
  }

  // --- fiber-task: waiter parks under task.lock via CAS(0 -> 1) ---
  action task_waiter_park = all {
    not(t_waiter_parked),
    t_state == 0 or t_state == 1,
    t_state' = 1,
    t_writer_kind' = t_writer_kind,
    t_val_written' = t_val_written,
    t_waiter_parked' = true,
    t_winners' = t_winners,
    l_rem' = l_rem, l_waitbit' = l_waitbit, l_waiter_parked' = l_waiter_parked,
    l_zero_crossings' = l_zero_crossings,
  }

  // --- fiber-latch: waiter registers and sets waitbit while l_rem > 0 ---
  action latch_waiter_park = all {
    not(l_waiter_parked),
    l_rem > 0,
    l_waitbit' = true,
    l_waiter_parked' = true,
    l_rem' = l_rem,
    l_zero_crossings' = l_zero_crossings,
    t_state' = t_state, t_writer_kind' = t_writer_kind, t_val_written' = t_val_written,
    t_waiter_parked' = t_waiter_parked, t_winners' = t_winners,
  }

  // --- fiber-latch: atomic countdown preserving waitbit ---
  action latch_countdown = all {
    l_rem > 0,
    nondet d = oneOf(Set(1, 2))
    val nxt = if (l_rem <= d) 0 else l_rem - d
    all {
      l_rem' = nxt,
      l_waitbit' = l_waitbit,
      l_waiter_parked' = if (nxt == 0 and l_waitbit) false else l_waiter_parked,
      l_zero_crossings' = if (nxt == 0) l_zero_crossings + 1 else l_zero_crossings,
      t_state' = t_state, t_writer_kind' = t_writer_kind, t_val_written' = t_val_written,
      t_waiter_parked' = t_waiter_parked, t_winners' = t_winners,
    }
  }

  action step = any {
    task_fast_start,
    task_locked_start,
    task_publish_finish,
    task_waiter_park,
    latch_waiter_park,
    latch_countdown,
  }

  val inv_task_single_writer: bool = t_winners <= 1
  val inv_task_val_published: bool = (t_state >= 3) implies t_val_written
  val inv_task_no_lost_wake: bool = (t_state >= 3) implies not(t_waiter_parked)
  val inv_latch_bounds: bool = l_rem >= 0 and l_zero_crossings <= 1
  val inv_latch_no_lost_wake: bool = (l_rem == 0) implies not(l_waiter_parked)

  val inv_all: bool = all {
    inv_task_single_writer,
    inv_task_val_published,
    inv_task_no_lost_wake,
    inv_latch_bounds,
    inv_latch_no_lost_wake,
  }
}
