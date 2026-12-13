// Formal red-blue specification for Gambit SMP high-level interrupt delivery,
// Dekker stack-trip fencing, non-local handler re-arming, and idle-processor
// async interrupt safety.
//
// Scaled bounded domain:
//   - 3-node intrusive interrupt queue (1:T1 -> 2:T2 -> 3:T1) across processor P1
//     and thread T1's private queue with multi-step reroute & interleaved drains
//   - 3-item INTR_OTHER re-arm sequence with non-local exits at any depth
//   - 2 concurrent remote raisers (P2, P3) in the Dekker store-load race vs P1
//   - Both idle-processor async-terminated and anonymous sync-abandoned API paths
module interrupt_delivery_contracts {

  // =========================================================================
  // 1. Detached-Node Ownership Across Processor & Thread Interrupt Queues
  //    Nodes: 1 (target=T1), 2 (target=T2), 3 (target=T1). 0 = NULL ('()).
  // =========================================================================
  var next_link: int -> int         // intrusive slot 0 of interrupt vector
  var p_head: int                   // processor P1 interrupt queue head
  var p_tail: int                   // processor P1 interrupt queue tail
  var t1_head: int                  // thread T1 interrupt queue head
  var t1_tail: int                  // thread T1 interrupt queue tail
  var p_in_flight: int              // interrupt currently popped by P1 for reroute
  var exec_count: int -> int        // delivery count per interrupt id
  var wrong_target: bool            // true if T1 executes an interrupt for T2 (node 2)

  // =========================================================================
  // 2. Stranded ___INTR_OTHER Re-Arm on Non-Local Thunk Exit (3-item queue)
  // =========================================================================
  var intr_other_flag: bool         // P1->intr_flag[___INTR_OTHER]
  var in_other_loop: bool           // P1 inside ##other-interrupt! loop
  var other_q_len: int              // remaining items in P1 high-level queue (3..0)

  // =========================================================================
  // 3. Dekker Store-Load Fence: P2 & P3 ___raise_interrupt vs P1 ___service_interrupts
  // =========================================================================
  var intr_flag_mem: bool           // visible P1->intr_flag[code]
  var stack_trip_mem: bool          // visible P1->stack_trip (true = ON)
  var p1_trip_off_buffered: bool    // P1 buffered ___STACK_TRIP_OFF() not yet flushed
  var p1_service_pc: str            // "idle" | "trip_off" | "checked_zero" | "serviced"
  var p2_raise_pc: str              // "idle" | "done"
  var p3_raise_pc: str              // "idle" | "done"

  // =========================================================================
  // 4. Idle-Processor Async ##thread-intr! & Anonymous Sync Completion
  // =========================================================================
  var idle_proc_raised: bool
  var caller_leaked_mutex: bool
  var intr_api_done: bool

  // =========================================================================
  // 5. Procedural Interrupt Queue: Ack-Before-Drain vs Concurrent Producer
  // =========================================================================
  var proc_q: int
  var proc_intr_other: bool
  var proc_prod_done: bool
  var proc_cons_stage: int          // 0=ready, 1=drained, 2=finished

  action init = all {
    // 3 interrupts queued on P1: 1 (for T1) -> 2 (for T2) -> 3 (for T1) -> 0
    next_link' = Map(1 -> 2, 2 -> 3, 3 -> 0),
    p_head' = 1,
    p_tail' = 3,
    t1_head' = 0,
    t1_tail' = 0,
    p_in_flight' = 0,
    exec_count' = Map(1 -> 0, 2 -> 0, 3 -> 0),
    wrong_target' = false,

    intr_other_flag' = true,
    in_other_loop' = false,
    other_q_len' = 3,

    intr_flag_mem' = false,
    stack_trip_mem' = false,
    p1_trip_off_buffered' = false,
    p1_service_pc' = "idle",
    p2_raise_pc' = "idle",
    p3_raise_pc' = "idle",

    idle_proc_raised' = false,
    caller_leaked_mutex' = false,
    intr_api_done' = false,

    proc_q' = 1,
    proc_intr_other' = true,
    proc_prod_done' = false,
    proc_cons_stage' = 0,
  }

  // -------------------------------------------------------------------------
  // Submodel 1: ___get_next_high_level_interrupt_pstate + ##thread-intr-propagate!
  // -------------------------------------------------------------------------
  action p1_pop_for_reroute = all {
    p_in_flight == 0,
    p_head != 0,
    (p_head == 1 or p_head == 3), // T1 interrupts are rerouted when T1 is not running on P1
    val cur = p_head
    val nxt = next_link.get(cur)
    val detach_on_pop = true
    all {
      p_head' = nxt,
      p_tail' = if (nxt == 0) 0 else p_tail,
      next_link' = if (detach_on_pop) next_link.set(cur, 0) else next_link,
      p_in_flight' = cur,
      t1_head' = t1_head, t1_tail' = t1_tail,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      intr_flag_mem' = intr_flag_mem, stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
    }
  }

  // Append p_in_flight to tail of T1's interrupt queue (preserving intrusive link chain)
  action p1_reroute_to_t1 = all {
    p_in_flight != 0,
    val cur = p_in_flight
    all {
      t1_head' = if (t1_head == 0) cur else t1_head,
      t1_tail' = cur,
      next_link' = if (t1_tail != 0) next_link.set(t1_tail, cur) else next_link,
      p_in_flight' = 0,
      p_head' = p_head, p_tail' = p_tail,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      intr_flag_mem' = intr_flag_mem, stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
    }
  }

  // T1 drains one node from its own thread interrupt queue
  action t1_drain_one = all {
    t1_head != 0,
    val cur = t1_head
    val nxt = next_link.get(cur)
    all {
      t1_head' = nxt,
      t1_tail' = if (nxt == 0) 0 else t1_tail,
      next_link' = next_link.set(cur, 0),
      exec_count' = exec_count.set(cur, exec_count.get(cur) + 1),
      wrong_target' = (wrong_target or (cur == 2)),
      p_head' = p_head, p_tail' = p_tail, p_in_flight' = p_in_flight,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      intr_flag_mem' = intr_flag_mem, stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
    }
  }

  // P1 directly executes node 2 (targeting currently-running T2)
  action p1_exec_t2 = all {
    p_in_flight == 0,
    p_head == 2,
    val cur = p_head
    val nxt = next_link.get(cur)
    all {
      p_head' = nxt,
      p_tail' = if (nxt == 0) 0 else p_tail,
      next_link' = next_link.set(cur, 0),
      exec_count' = exec_count.set(cur, exec_count.get(cur) + 1),
      wrong_target' = wrong_target,
      t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      intr_flag_mem' = intr_flag_mem, stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
    }
  }

  // -------------------------------------------------------------------------
  // Submodel 2: ___INTR_OTHER Re-Arm Across 3-Item Queue With Non-Local Exits
  // -------------------------------------------------------------------------
  action p1_enter_other_and_pop = all {
    not(in_other_loop),
    intr_other_flag,
    other_q_len > 0,
    val rem = other_q_len - 1
    val rearm_when_more = true
    all {
      other_q_len' = rem,
      intr_other_flag' = if (rem > 0) rearm_when_more else false,
      in_other_loop' = true,
      next_link' = next_link, p_head' = p_head, p_tail' = p_tail,
      t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_flag_mem' = intr_flag_mem, stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
    }
  }

  // Thunk either returns cleanly or exits non-locally (block/migrate/call-cc/exception)
  action p1_thunk_exits_loop = all {
    in_other_loop,
    all {
      in_other_loop' = false,
      intr_other_flag' = intr_other_flag, other_q_len' = other_q_len,
      next_link' = next_link, p_head' = p_head, p_tail' = p_tail,
      t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_flag_mem' = intr_flag_mem, stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
    }
  }

  // -------------------------------------------------------------------------
  // Submodel 3: Dekker Store-Load Fence (P1 service vs P2 & P3 concurrent raises)
  // -------------------------------------------------------------------------
  action p1_begin_service = all {
    p1_service_pc == "idle",
    val dekker_fence = true
    all {
      stack_trip_mem' = if (dekker_fence) false else stack_trip_mem,
      p1_trip_off_buffered' = not(dekker_fence),
      p1_service_pc' = "trip_off",
      intr_flag_mem' = intr_flag_mem,
      p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      next_link' = next_link, p_head' = p_head, p_tail' = p_tail,
      t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
    }
  }

  action p1_read_flags = all {
    p1_service_pc == "trip_off",
    all {
      p1_service_pc' = if (intr_flag_mem) "serviced" else "checked_zero",
      stack_trip_mem' = stack_trip_mem, p1_trip_off_buffered' = p1_trip_off_buffered,
      intr_flag_mem' = intr_flag_mem, p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      next_link' = next_link, p_head' = p_head, p_tail' = p_tail,
      t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
    }
  }

  action p2_raise_interrupt = all {
    p2_raise_pc == "idle",
    all {
      intr_flag_mem' = true,
      stack_trip_mem' = true,
      p2_raise_pc' = "done",
      p3_raise_pc' = p3_raise_pc,
      p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
      next_link' = next_link, p_head' = p_head, p_tail' = p_tail,
      t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
    }
  }

  action p3_raise_interrupt = all {
    p3_raise_pc == "idle",
    all {
      intr_flag_mem' = true,
      stack_trip_mem' = true,
      p3_raise_pc' = "done",
      p2_raise_pc' = p2_raise_pc,
      p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
      next_link' = next_link, p_head' = p_head, p_tail' = p_tail,
      t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
    }
  }

  action p1_flush_buffered_trip_off = all {
    p1_trip_off_buffered,
    all {
      stack_trip_mem' = false,
      p1_trip_off_buffered' = false,
      intr_flag_mem' = intr_flag_mem, p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      next_link' = next_link, p_head' = p_head, p_tail' = p_tail,
      t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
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
      idle_proc_raised' = not(async_safe_on_terminated),
      caller_leaked_mutex' = not(sync_uses_anonymous_lock),
      intr_api_done' = true,
      next_link' = next_link, p_head' = p_head, p_tail' = p_tail,
      t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      intr_flag_mem' = intr_flag_mem, stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      proc_q' = proc_q, proc_intr_other' = proc_intr_other,
      proc_prod_done' = proc_prod_done, proc_cons_stage' = proc_cons_stage,
    }
  }

  // -------------------------------------------------------------------------
  // Submodel 5: Procedural Interrupts Ack-Before-Drain vs Concurrent Producer
  // -------------------------------------------------------------------------
  action proc_cons_ack_and_drain = {
    val ack_before_drain = true
    all {
      proc_cons_stage == 0,
      proc_intr_other,
      proc_intr_other' = if (ack_before_drain) false else proc_intr_other,
      proc_q' = 0,
      proc_cons_stage' = 1,
      proc_prod_done' = proc_prod_done,
      next_link' = next_link, p_head' = p_head, p_tail' = p_tail,
      t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      intr_flag_mem' = intr_flag_mem, stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  action proc_prod_enqueue = all {
    not(proc_prod_done),
    proc_q' = proc_q + 1,
    proc_intr_other' = true,
    proc_prod_done' = true,
    proc_cons_stage' = proc_cons_stage,
    next_link' = next_link, p_head' = p_head, p_tail' = p_tail,
    t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
    exec_count' = exec_count, wrong_target' = wrong_target,
    intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
    intr_flag_mem' = intr_flag_mem, stack_trip_mem' = stack_trip_mem,
    p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
    p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
    idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
    intr_api_done' = intr_api_done,
  }

  action proc_cons_finish_clear = {
    val ack_before_drain = true
    all {
      proc_cons_stage == 1,
      proc_intr_other' = if (ack_before_drain) proc_intr_other else false,
      proc_cons_stage' = 2,
      proc_q' = proc_q, proc_prod_done' = proc_prod_done,
      next_link' = next_link, p_head' = p_head, p_tail' = p_tail,
      t1_head' = t1_head, t1_tail' = t1_tail, p_in_flight' = p_in_flight,
      exec_count' = exec_count, wrong_target' = wrong_target,
      intr_other_flag' = intr_other_flag, in_other_loop' = in_other_loop, other_q_len' = other_q_len,
      intr_flag_mem' = intr_flag_mem, stack_trip_mem' = stack_trip_mem,
      p1_trip_off_buffered' = p1_trip_off_buffered, p1_service_pc' = p1_service_pc,
      p2_raise_pc' = p2_raise_pc, p3_raise_pc' = p3_raise_pc,
      idle_proc_raised' = idle_proc_raised, caller_leaked_mutex' = caller_leaked_mutex,
      intr_api_done' = intr_api_done,
    }
  }

  action step = any {
    p1_pop_for_reroute,
    p1_reroute_to_t1,
    t1_drain_one,
    p1_exec_t2,
    p1_enter_other_and_pop,
    p1_thunk_exits_loop,
    p1_begin_service,
    p1_read_flags,
    p2_raise_interrupt,
    p3_raise_interrupt,
    p1_flush_buffered_trip_off,
    check_intr_api_paths,
    proc_cons_ack_and_drain,
    proc_prod_enqueue,
    proc_cons_finish_clear,
  }

  // =========================================================================
  // Safety Invariants
  // =========================================================================
  val inv_no_duplicate_delivery =
    exec_count.get(1) <= 1 and exec_count.get(2) <= 1 and exec_count.get(3) <= 1

  val inv_no_cross_thread_delivery =
    not(wrong_target)

  val inv_no_stranded_high_level_interrupt =
    (other_q_len > 0 and not(in_other_loop)) implies intr_other_flag

  val inv_no_lost_stack_trip =
    (p1_service_pc == "checked_zero" and
      (p2_raise_pc == "done" or p3_raise_pc == "done") and
      not(p1_trip_off_buffered))
      implies stack_trip_mem

  val inv_no_idle_processor_async_raise =
    not(idle_proc_raised)

  val inv_no_sync_result_mutex_leak =
    not(caller_leaked_mutex)

  val inv_proc_intr_no_lost_wakeup =
    (proc_cons_stage == 2 and proc_q > 0) implies proc_intr_other

  val inv_all = and {
    inv_no_duplicate_delivery,
    inv_no_cross_thread_delivery,
    inv_no_stranded_high_level_interrupt,
    inv_no_lost_stack_trip,
    inv_no_idle_processor_async_raise,
    inv_no_sync_result_mutex_leak,
    inv_proc_intr_no_lost_wakeup,
  }
}
