// Formal red-blue specification for Gambit SMP high-level interrupt delivery,
// Dekker stack-trip fencing, non-local handler re-arming, and idle-processor
// async interrupt safety.
//
// Target files:
//   - lib/setup.c (___raise_interrupt_pstate, ___service_interrupts_pstate,
//     ___refresh_interrupts_pstate, ___get_next_high_level_interrupt_pstate)
//   - include/gambit.h.in (___INTERRUPT_FLAGS, ___INTERRUPT_MASK_SET,
//     ___STACK_TRIP_ON/OFF, ___TICKETLOCK_TRYLOCK2)
//   - lib/_thread#.scm (macro-thread-interrupts-insert-at-tail!)
//   - lib/_thread.scm (##thread-intr!, ##thread-intr-propagate!, ##thread-schedule!)

module interrupt_delivery_contracts {

  // =========================================================================
  // 1. Detached-Node Ownership Across Processor & Thread Interrupt Queues
  //    Nodes: 1 (target=1), 2 (target=2). 0 represents NULL ('()).
  // =========================================================================
  var next_link: int -> int         // intrusive slot 0 of interrupt vector
  var p_head: int                   // processor P1 interrupt queue head
  var p_tail: int                   // processor P1 interrupt queue tail
  var t1_head: int                  // thread T1 interrupt queue head
  var t1_tail: int                  // thread T1 interrupt queue tail
  var p_in_flight: int              // interrupt currently popped by P1
  var exec_count: int -> int        // delivery count per interrupt id
  var wrong_target: bool            // true if T1 executes an interrupt for T2
  var q_phase: str                  // "enqueued" | "p_popped" | "draining" | "done"

  // =========================================================================
  // 2. Stranded ___INTR_OTHER Re-Arm on Non-Local Thunk Exit
  // =========================================================================
  var intr_other_flag: bool         // P1->intr_flag[___INTR_OTHER]
  var in_other_loop: bool           // P1 inside ##other-interrupt! loop
  var other_q_len: int              // remaining items in P1 high-level queue
  var thunk_aborted: bool           // thunk exited via block/migrate/exception

  // =========================================================================
  // 3. Dekker Store-Load Fence: ___raise_interrupt_pstate vs ___service_interrupts
  // =========================================================================
  var intr_flag_mem: bool           // visible P1->intr_flag[code]
  var stack_trip_mem: bool          // visible P1->stack_trip (true = ON)
  var p1_trip_off_buffered: bool    // P1 buffered ___STACK_TRIP_OFF() not yet flushed
  var p1_service_pc: str            // "idle" | "trip_off" | "checked_zero" | "serviced"
  var p2_raise_pc: str              // "idle" | "flag_set" | "done"

  // =========================================================================
  // 4. Idle-Processor Async ##thread-intr! & Anonymous Sync Completion
  // =========================================================================
  var idle_proc_raised: bool        // true if idle processor raised with current-thread=#f
  var caller_leaked_mutex: bool     // true if sync abandoned result-mutex stayed owned by caller
  var intr_api_done: bool

  action init = all {
    // Two interrupts queued on P1: 1 (for T1) -> 2 (for T2) -> 0
    next_link' = Map(1 -> 2, 2 -> 0),
    p_head' = 1,
    p_tail' = 2,
    t1_head' = 0,
    t1_tail' = 0,
    p_in_flight' = 0,
    exec_count' = Map(1 -> 0, 2 -> 0),
    wrong_target' = false,
    q_phase' = "enqueued",

    intr_other_flag' = true,
    in_other_loop' = false,
    other_q_len' = 2,
    thunk_aborted' = false,

    intr_flag_mem' = false,
    stack_trip_mem' = false,
    p1_trip_off_buffered' = false,
    p1_service_pc' = "idle",
    p2_raise_pc' = "idle",

    idle_proc_raised' = false,
    caller_leaked_mutex' = false,
    intr_api_done' = false,
  }

  // -------------------------------------------------------------------------
  // Submodel 1: ___get_next_high_level_interrupt_pstate + ##thread-intr-propagate!
  // -------------------------------------------------------------------------
  action p1_pop_intr1 = all {
    q_phase == "enqueued",
    p_head == 1,
    val nxt = next_link.get(1)
    val detach_on_pop = true
    all {
      p_head' = nxt,
      p_tail' = if (nxt == 0) 0 else p_tail,
      next_link' = if (detach_on_pop) next_link.set(1, 0) else next_link,
      p_in_flight' = 1,
      q_phase' = "p_popped",
      t1_head' = t1_head,
      t1_tail' = t1_tail,
      exec_count' = exec_count,
      wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag,
      in_other_loop' = in_other_loop,
      other_q_len' = other_q_len,
      thunk_aborted' = thunk_aborted,
      intr_flag_mem' = intr_flag_mem,
      stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered,
      p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc,
      idle_proc_raised' = idle_proc_raised,
      caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  // P1 sees T1 is not currently running on P1; re-routes intr1 onto T1's queue.
  action p1_reroute_intr1_to_t1 = all {
    q_phase == "p_popped",
    p_in_flight == 1,
    // Detached node invariant: if detach_on_pop cleared next_link[1] = 0,
    // inserting intr1 into T1's queue does NOT alias P1's remaining queue.
    all {
      t1_head' = 1,
      t1_tail' = 1,
      p_in_flight' = 0,
      q_phase' = "draining",
      next_link' = next_link,
      p_head' = p_head,
      p_tail' = p_tail,
      exec_count' = exec_count,
      wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag,
      in_other_loop' = in_other_loop,
      other_q_len' = other_q_len,
      thunk_aborted' = thunk_aborted,
      intr_flag_mem' = intr_flag_mem,
      stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered,
      p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc,
      idle_proc_raised' = idle_proc_raised,
      caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  // T1 drains one node from its own thread interrupt queue (##thread-resume-execution!)
  action t1_drain_one = all {
    q_phase == "draining",
    t1_head != 0,
    val cur = t1_head
    val nxt = next_link.get(cur)
    all {
      t1_head' = nxt,
      t1_tail' = if (nxt == 0) 0 else t1_tail,
      next_link' = next_link.set(cur, 0),
      exec_count' = exec_count.set(cur, exec_count.get(cur) + 1),
      wrong_target' = (wrong_target or (cur == 2)),
      p_head' = p_head,
      p_tail' = p_tail,
      p_in_flight' = p_in_flight,
      q_phase' = if (nxt == 0 and p_head == 0) "done" else "draining",
      intr_other_flag' = intr_other_flag,
      in_other_loop' = in_other_loop,
      other_q_len' = other_q_len,
      thunk_aborted' = thunk_aborted,
      intr_flag_mem' = intr_flag_mem,
      stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered,
      p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc,
      idle_proc_raised' = idle_proc_raised,
      caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  // P1 drains remaining node (intr2) from its processor interrupt queue for T2
  action p1_drain_one = all {
    q_phase == "draining",
    p_head != 0,
    val cur = p_head
    val nxt = next_link.get(cur)
    all {
      p_head' = nxt,
      p_tail' = if (nxt == 0) 0 else p_tail,
      next_link' = next_link.set(cur, 0),
      exec_count' = exec_count.set(cur, exec_count.get(cur) + 1),
      wrong_target' = wrong_target,
      t1_head' = t1_head,
      t1_tail' = t1_tail,
      p_in_flight' = p_in_flight,
      q_phase' = if (nxt == 0 and t1_head == 0) "done" else "draining",
      intr_other_flag' = intr_other_flag,
      in_other_loop' = in_other_loop,
      other_q_len' = other_q_len,
      thunk_aborted' = thunk_aborted,
      intr_flag_mem' = intr_flag_mem,
      stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered,
      p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc,
      idle_proc_raised' = idle_proc_raised,
      caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  // -------------------------------------------------------------------------
  // Submodel 2: ___INTR_OTHER Re-Arm Before Running Interrupt Thunk
  // -------------------------------------------------------------------------
  action p1_enter_other_and_pop = all {
    not(in_other_loop),
    not(thunk_aborted),
    intr_other_flag,
    other_q_len == 2,
    val rearm_when_more = true
    all {
      // ___service_interrupts_pstate cleared intr_other_flag;
      // ___get_next_high_level_interrupt_pstate pops 1 of 2 and re-arms if more remain.
      other_q_len' = 1,
      intr_other_flag' = rearm_when_more,
      in_other_loop' = true,
      thunk_aborted' = false,
      next_link' = next_link,
      p_head' = p_head,
      p_tail' = p_tail,
      t1_head' = t1_head,
      t1_tail' = t1_tail,
      p_in_flight' = p_in_flight,
      exec_count' = exec_count,
      wrong_target' = wrong_target,
      q_phase' = q_phase,
      intr_flag_mem' = intr_flag_mem,
      stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered,
      p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc,
      idle_proc_raised' = idle_proc_raised,
      caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  // Thunk blocks/migrates/raises, exiting ##other-interrupt! before next loop iter.
  action p1_thunk_exits_nonlocally = all {
    in_other_loop,
    other_q_len > 0,
    all {
      in_other_loop' = false,
      thunk_aborted' = true,
      intr_other_flag' = intr_other_flag,
      other_q_len' = other_q_len,
      next_link' = next_link,
      p_head' = p_head,
      p_tail' = p_tail,
      t1_head' = t1_head,
      t1_tail' = t1_tail,
      p_in_flight' = p_in_flight,
      exec_count' = exec_count,
      wrong_target' = wrong_target,
      q_phase' = q_phase,
      intr_flag_mem' = intr_flag_mem,
      stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered,
      p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc,
      idle_proc_raised' = idle_proc_raised,
      caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  // -------------------------------------------------------------------------
  // Submodel 3: Dekker Store-Load Fence (___STACK_TRIP_OFF vs ___raise_interrupt)
  // -------------------------------------------------------------------------
  action p1_begin_service = all {
    p1_service_pc == "idle",
    val dekker_fence = true
    all {
      // With Dekker fence, ___STACK_TRIP_OFF() is flushed to memory immediately
      // before P1 reads intr_flag_mem. Without it, the store stays buffered.
      stack_trip_mem' = if (dekker_fence) false else stack_trip_mem,
      p1_trip_off_buffered' = not(dekker_fence),
      p1_service_pc' = "trip_off",
      intr_flag_mem' = intr_flag_mem,
      p2_raise_pc' = p2_raise_pc,
      next_link' = next_link,
      p_head' = p_head,
      p_tail' = p_tail,
      t1_head' = t1_head,
      t1_tail' = t1_tail,
      p_in_flight' = p_in_flight,
      exec_count' = exec_count,
      wrong_target' = wrong_target,
      q_phase' = q_phase,
      intr_other_flag' = intr_other_flag,
      in_other_loop' = in_other_loop,
      other_q_len' = other_q_len,
      thunk_aborted' = thunk_aborted,
      idle_proc_raised' = idle_proc_raised,
      caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  action p1_read_flags = all {
    p1_service_pc == "trip_off",
    all {
      p1_service_pc' = if (intr_flag_mem) "serviced" else "checked_zero",
      stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered,
      intr_flag_mem' = intr_flag_mem,
      p2_raise_pc' = p2_raise_pc,
      next_link' = next_link,
      p_head' = p_head,
      p_tail' = p_tail,
      t1_head' = t1_head,
      t1_tail' = t1_tail,
      p_in_flight' = p_in_flight,
      exec_count' = exec_count,
      wrong_target' = wrong_target,
      q_phase' = q_phase,
      intr_other_flag' = intr_other_flag,
      in_other_loop' = in_other_loop,
      other_q_len' = other_q_len,
      thunk_aborted' = thunk_aborted,
      idle_proc_raised' = idle_proc_raised,
      caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  action p2_raise_interrupt = all {
    p2_raise_pc == "idle",
    all {
      // P2 stores intr_flag_mem = true, issues Dekker barrier, sets stack_trip_mem = true.
      intr_flag_mem' = true,
      stack_trip_mem' = true,
      p2_raise_pc' = "done",
      p1_trip_off_buffered' = p1_trip_off_buffered,
      p1_service_pc' = p1_service_pc,
      next_link' = next_link,
      p_head' = p_head,
      p_tail' = p_tail,
      t1_head' = t1_head,
      t1_tail' = t1_tail,
      p_in_flight' = p_in_flight,
      exec_count' = exec_count,
      wrong_target' = wrong_target,
      q_phase' = q_phase,
      intr_other_flag' = intr_other_flag,
      in_other_loop' = in_other_loop,
      other_q_len' = other_q_len,
      thunk_aborted' = thunk_aborted,
      idle_proc_raised' = idle_proc_raised,
      caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  // Buffered ___STACK_TRIP_OFF drains lazily to memory if Dekker fence was omitted.
  action p1_flush_buffered_trip_off = all {
    p1_trip_off_buffered,
    all {
      stack_trip_mem' = false,
      p1_trip_off_buffered' = false,
      intr_flag_mem' = intr_flag_mem,
      p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc,
      next_link' = next_link,
      p_head' = p_head,
      p_tail' = p_tail,
      t1_head' = t1_head,
      t1_tail' = t1_tail,
      p_in_flight' = p_in_flight,
      exec_count' = exec_count,
      wrong_target' = wrong_target,
      q_phase' = q_phase,
      intr_other_flag' = intr_other_flag,
      in_other_loop' = in_other_loop,
      other_q_len' = other_q_len,
      thunk_aborted' = thunk_aborted,
      idle_proc_raised' = idle_proc_raised,
      caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  // -------------------------------------------------------------------------
  // Submodel 4: Idle-Processor Async ##thread-intr! & Anonymous Sync Wait
  // -------------------------------------------------------------------------
  action check_intr_api_paths = all {
    not(intr_api_done),
    val async_safe_on_terminated = true
    val sync_uses_anonymous_lock = true
    all {
      // Case A: idle processor calls (##thread-intr! terminated-thread #t thunk)
      idle_proc_raised' = not(async_safe_on_terminated),
      // Case B: caller waits synchronously and target terminates (abandons mutex)
      caller_leaked_mutex' = not(sync_uses_anonymous_lock),
      intr_api_done' = true,
      next_link' = next_link,
      p_head' = p_head,
      p_tail' = p_tail,
      t1_head' = t1_head,
      t1_tail' = t1_tail,
      p_in_flight' = p_in_flight,
      exec_count' = exec_count,
      wrong_target' = wrong_target,
      q_phase' = q_phase,
      intr_other_flag' = intr_other_flag,
      in_other_loop' = in_other_loop,
      other_q_len' = other_q_len,
      thunk_aborted' = thunk_aborted,
      intr_flag_mem' = intr_flag_mem,
      stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered,
      p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc,
    }
  }

  action step = any {
    p1_pop_intr1,
    p1_reroute_intr1_to_t1,
    t1_drain_one,
    p1_drain_one,
    p1_enter_other_and_pop,
    p1_thunk_exits_nonlocally,
    p1_begin_service,
    p1_read_flags,
    p2_raise_interrupt,
    p1_flush_buffered_trip_off,
    check_intr_api_paths,
  }

  // =========================================================================
  // Safety Invariants
  // =========================================================================
  val inv_no_duplicate_delivery =
    exec_count.get(1) <= 1 and exec_count.get(2) <= 1

  val inv_no_cross_thread_delivery =
    not(wrong_target)

  val inv_no_stranded_high_level_interrupt =
    (other_q_len > 0 and not(in_other_loop)) implies intr_other_flag

  val inv_no_lost_stack_trip =
    (p1_service_pc == "checked_zero" and p2_raise_pc == "done" and not(p1_trip_off_buffered))
      implies stack_trip_mem

  val inv_no_idle_processor_raise =
    not(idle_proc_raised)

  val inv_no_caller_mutex_leak =
    not(caller_leaked_mutex)

  val inv_all = and {
    inv_no_duplicate_delivery,
    inv_no_cross_thread_delivery,
    inv_no_stranded_high_level_interrupt,
    inv_no_lost_stack_trip,
    inv_no_idle_processor_raise,
    inv_no_caller_mutex_leak,
  }
}
