// -*- mode: quint -*-
// Program P65 (Stage M113 / Phase C166) 1-to-1 SMP Concurrency & GC-Barrier Model:
//   1. Zero-hop C-inline I/O driver wakeup direct oneshot jump (%io-park-and-poll-driver!
//      with direct_out register handoff, pre-jump surplus/uncovered sleeper wake,
//      caller0_done guard, and fallback ctx.lifo preservation).
//   2. Deferred-pop single-barrier FIBER_FK_SWAP_POOL_AND_TRY_ONESHOT_RETURN in
//      %yield-push-and-pop-c! (including concurrent thief + self-pop race and rollback),
//      value-identity GC barrier elision in %fiber-spawn-push-c! & %worker-finish-nursery,
//      and split dual-loop card-coalesced %dq-steal-batch! with single RELEASE tail.
//   3. Default count==1 semaphore try-acquire/release exactness & permit conservation.

module fiber_p65_driver_jump_yield_steal_smp {
  // === Pillar 1: Zero-Hop I/O Driver Direct Oneshot Jump ===
  var drv_woken: int          // events woken in batch (0..4)
  var drv_slow_n: int         // residual slow events (0..1)
  var drv_timer_active: bool  // whether scheduler timer is installed
  var drv_caller0_done: bool  // persistent wid=0 caller_done flag
  var drv_direct_tc: bool     // whether direct_fk carries non-#f tc
  var drv_oneshot_ok: bool    // whether try_return_oneshot_fiber_cont succeeds
  var drv_uncov: int          // uncovered kqueue shards (0..2)
  var drv_woke_io: bool       // sleeper wake issued before jump
  var drv_jumped: bool        // direct C jump taken
  var drv_lifo_present: bool  // whether direct_fk was saved to ctx.lifo
  var drv_dq_pushed: int      // count of woken tasks pushed to ctx.dq
  var drv_lifo_writes: int    // ctx[6] write count in driver fast path
  var drv_done: bool

  // === Pillar 2A: Deferred-Pop Yield Pool Swap (incl. Self-Pop & Thief Race) ===
  // Pool nodes: 1 = parked_fk (old pool head), 2 = pool_nxt, 3 = other_fk (from lifo/dq)
  var y_phase: int            // 0=INIT, 1=PUSHED_DEFERRED, 2=SWITCHED, 3=FALLBACK_COMMITTED
  var y_pool_head: int        // ctx_f[10] (0=FAL, 1=parked_fk, 2=pool_nxt, 3=other_fk)
  var y_pool_len: int         // ctx_f[11]
  var y_dq_has_parked: bool   // parked_fk (1) currently in dq
  var y_dq_has_other: bool    // other_fk (3) currently in dq/lifo
  var y_thief_stole_other: bool
  var y_next_nursery: bool
  var y_oneshot_ok: bool
  var y_next_id: int          // 0=none, 1=self-popped parked_fk, 3=other_fk
  var y_jumped: bool

  // === Pillar 2B: Value-Identity Barrier Elision & Dual-Loop Batch Steal ===
  var gc_satb_active: bool
  var gc_slot_val: int        // current value in ctx_f[15] or ctx_f[16] (0=FAL, 1=nA, 2=nB)
  var gc_satb_marked: Set[int]
  var gc_card_dirty: bool
  var st_n: int               // stolen batch size (0..4)
  var st_buf_written: int     // count written to lbuf[1..n-1]
  var st_nbuf_written: int    // count written to lnbuf[1..n-1]
  var st_tail_pub: int        // published ltail delta (0 or n-1)
  var st_thief_saw_partial: bool

  // === Pillar 3: Default count==1 Semaphore Fast Path ===
  var sem_permits: int        // exposed permits (0..4)
  var sem_closed: bool
  var sem_has_waiters: bool
  var sem_held: int           // acquired permits in flight (0..4)
  var sem_total_init: int

  action init = all {
    drv_woken' = 0,
    drv_slow_n' = 0,
    drv_timer_active' = false,
    drv_caller0_done' = false,
    drv_direct_tc' = false,
    drv_oneshot_ok' = true,
    drv_uncov' = 0,
    drv_woke_io' = false,
    drv_jumped' = false,
    drv_lifo_present' = false,
    drv_dq_pushed' = 0,
    drv_lifo_writes' = 0,
    drv_done' = false,

    y_phase' = 0,
    y_pool_head' = 1,
    y_pool_len' = 2,
    y_dq_has_parked' = false,
    y_dq_has_other' = true,
    y_thief_stole_other' = false,
    y_next_nursery' = true,
    y_oneshot_ok' = true,
    y_next_id' = 0,
    y_jumped' = false,

    gc_satb_active' = false,
    gc_slot_val' = 1,
    gc_satb_marked' = Set(),
    gc_card_dirty' = false,
    st_n' = 0,
    st_buf_written' = 0,
    st_nbuf_written' = 0,
    st_tail_pub' = 0,
    st_thief_saw_partial' = false,

    sem_permits' = 3,
    sem_closed' = false,
    sem_has_waiters' = false,
    sem_held' = 0,
    sem_total_init' = 3,
  }

  // --- Pillar 1 Action: Driver Dispatch + Wake + Optional Direct Jump ---
  action drv_run = {
    nondet w = oneOf(Set(1, 2, 3, 4))
    nondet sn = oneOf(Set(0, 1))
    nondet tm = oneOf(Set(false, true))
    nondet cd = oneOf(Set(false, true))
    nondet tc = oneOf(Set(false, true))
    nondet ok = oneOf(Set(false, true))
    nondet uc = oneOf(Set(0, 1, 2))
    val fast_eligible = (sn == 0 and not(tm))
    val can_jump = (fast_eligible and not(cd) and not(tc) and ok)
    all {
      not(drv_done),
      drv_woken' = w,
      drv_slow_n' = sn,
      drv_timer_active' = tm,
      drv_caller0_done' = cd,
      drv_direct_tc' = tc,
      drv_oneshot_ok' = ok,
      drv_uncov' = uc,
      drv_woke_io' = (w > 1 or uc > 0),
      drv_dq_pushed' = w - 1,
      drv_jumped' = can_jump,
      drv_lifo_present' = not(can_jump),
      drv_lifo_writes' = if (can_jump) 0 else 1,
      drv_done' = true,
      y_phase' = y_phase, y_pool_head' = y_pool_head, y_pool_len' = y_pool_len,
      y_dq_has_parked' = y_dq_has_parked, y_dq_has_other' = y_dq_has_other,
      y_thief_stole_other' = y_thief_stole_other, y_next_nursery' = y_next_nursery,
      y_oneshot_ok' = y_oneshot_ok, y_next_id' = y_next_id, y_jumped' = y_jumped,
      gc_satb_active' = gc_satb_active, gc_slot_val' = gc_slot_val,
      gc_satb_marked' = gc_satb_marked, gc_card_dirty' = gc_card_dirty,
      st_n' = st_n, st_buf_written' = st_buf_written, st_nbuf_written' = st_nbuf_written,
      st_tail_pub' = st_tail_pub, st_thief_saw_partial' = st_thief_saw_partial,
      sem_permits' = sem_permits, sem_closed' = sem_closed,
      sem_has_waiters' = sem_has_waiters, sem_held' = sem_held, sem_total_init' = sem_total_init,
    }
  }

  // --- Pillar 2A Actions: Deferred-Pop Yield Pool Swap ---
  action y_push_deferred = all {
    y_phase == 0,
    y_phase' = 1,
    y_dq_has_parked' = true,
    // ctx_f[10] stays 1 (deferred!), ctx_f[11] stays 2
    y_pool_head' = y_pool_head,
    y_pool_len' = y_pool_len,
    y_dq_has_other' = y_dq_has_other,
    y_thief_stole_other' = y_thief_stole_other,
    y_next_nursery' = y_next_nursery,
    y_oneshot_ok' = y_oneshot_ok,
    y_next_id' = y_next_id,
    y_jumped' = y_jumped,
    drv_woken' = drv_woken, drv_slow_n' = drv_slow_n, drv_timer_active' = drv_timer_active,
    drv_caller0_done' = drv_caller0_done, drv_direct_tc' = drv_direct_tc,
    drv_oneshot_ok' = drv_oneshot_ok, drv_uncov' = drv_uncov, drv_woke_io' = drv_woke_io,
    drv_jumped' = drv_jumped, drv_lifo_present' = drv_lifo_present,
    drv_dq_pushed' = drv_dq_pushed, drv_lifo_writes' = drv_lifo_writes, drv_done' = drv_done,
    gc_satb_active' = gc_satb_active, gc_slot_val' = gc_slot_val,
    gc_satb_marked' = gc_satb_marked, gc_card_dirty' = gc_card_dirty,
    st_n' = st_n, st_buf_written' = st_buf_written, st_nbuf_written' = st_nbuf_written,
    st_tail_pub' = st_tail_pub, st_thief_saw_partial' = st_thief_saw_partial,
    sem_permits' = sem_permits, sem_closed' = sem_closed,
    sem_has_waiters' = sem_has_waiters, sem_held' = sem_held, sem_total_init' = sem_total_init,
  }

  action y_thief_steals_other = all {
    y_phase == 1,
    y_dq_has_other,
    y_dq_has_other' = false,
    y_thief_stole_other' = true,
    y_phase' = y_phase, y_pool_head' = y_pool_head, y_pool_len' = y_pool_len,
    y_dq_has_parked' = y_dq_has_parked, y_next_nursery' = y_next_nursery,
    y_oneshot_ok' = y_oneshot_ok, y_next_id' = y_next_id, y_jumped' = y_jumped,
    drv_woken' = drv_woken, drv_slow_n' = drv_slow_n, drv_timer_active' = drv_timer_active,
    drv_caller0_done' = drv_caller0_done, drv_direct_tc' = drv_direct_tc,
    drv_oneshot_ok' = drv_oneshot_ok, drv_uncov' = drv_uncov, drv_woke_io' = drv_woke_io,
    drv_jumped' = drv_jumped, drv_lifo_present' = drv_lifo_present,
    drv_dq_pushed' = drv_dq_pushed, drv_lifo_writes' = drv_lifo_writes, drv_done' = drv_done,
    gc_satb_active' = gc_satb_active, gc_slot_val' = gc_slot_val,
    gc_satb_marked' = gc_satb_marked, gc_card_dirty' = gc_card_dirty,
    st_n' = st_n, st_buf_written' = st_buf_written, st_nbuf_written' = st_nbuf_written,
    st_tail_pub' = st_tail_pub, st_thief_saw_partial' = st_thief_saw_partial,
    sem_permits' = sem_permits, sem_closed' = sem_closed,
    sem_has_waiters' = sem_has_waiters, sem_held' = sem_held, sem_total_init' = sem_total_init,
  }

  action y_pop_and_swap = {
    nondet is_nurs = oneOf(Set(false, true))
    nondet ok = oneOf(Set(false, true))
    // Pop other (3) if present, else self-pop parked_fk (1)!
    val picked = if (y_dq_has_other) 3 else 1
    val recycled = is_nurs
    all {
      y_phase == 1,
      y_next_nursery' = is_nurs,
      y_oneshot_ok' = ok,
      y_next_id' = picked,
      y_dq_has_other' = if (picked == 3) false else y_dq_has_other,
      y_dq_has_parked' = if (picked == 1) false else y_dq_has_parked,
      // Single-barrier FIBER_FK_SWAP_POOL_AND_TRY_ONESHOT_RETURN semantics:
      // If ok && recycled -> pool_head = picked, pool_len = saved_plen (2)
      // Else (mature or declined rollback) -> pool_head = pool_nxt (2), pool_len = saved_plen - 1 (1)
      y_pool_head' = if (ok and recycled) picked else 2,
      y_pool_len' = if (ok and recycled) 2 else 1,
      y_jumped' = ok,
      y_phase' = if (ok) 2 else 3,
      y_thief_stole_other' = y_thief_stole_other,
      drv_woken' = drv_woken, drv_slow_n' = drv_slow_n, drv_timer_active' = drv_timer_active,
      drv_caller0_done' = drv_caller0_done, drv_direct_tc' = drv_direct_tc,
      drv_oneshot_ok' = drv_oneshot_ok, drv_uncov' = drv_uncov, drv_woke_io' = drv_woke_io,
      drv_jumped' = drv_jumped, drv_lifo_present' = drv_lifo_present,
      drv_dq_pushed' = drv_dq_pushed, drv_lifo_writes' = drv_lifo_writes, drv_done' = drv_done,
      gc_satb_active' = gc_satb_active, gc_slot_val' = gc_slot_val,
      gc_satb_marked' = gc_satb_marked, gc_card_dirty' = gc_card_dirty,
      st_n' = st_n, st_buf_written' = st_buf_written, st_nbuf_written' = st_nbuf_written,
      st_tail_pub' = st_tail_pub, st_thief_saw_partial' = st_thief_saw_partial,
      sem_permits' = sem_permits, sem_closed' = sem_closed,
      sem_has_waiters' = sem_has_waiters, sem_held' = sem_held, sem_total_init' = sem_total_init,
    }
  }

  action y_fallback_commit = all {
    y_phase == 1,
    // Tick/global fallback commits deferred pop cleanly before returning 1
    y_pool_head' = 2,
    y_pool_len' = 1,
    y_phase' = 3,
    y_jumped' = false,
    y_next_id' = 0,
    y_dq_has_parked' = y_dq_has_parked, y_dq_has_other' = y_dq_has_other,
    y_thief_stole_other' = y_thief_stole_other, y_next_nursery' = y_next_nursery,
    y_oneshot_ok' = y_oneshot_ok,
    drv_woken' = drv_woken, drv_slow_n' = drv_slow_n, drv_timer_active' = drv_timer_active,
    drv_caller0_done' = drv_caller0_done, drv_direct_tc' = drv_direct_tc,
    drv_oneshot_ok' = drv_oneshot_ok, drv_uncov' = drv_uncov, drv_woke_io' = drv_woke_io,
    drv_jumped' = drv_jumped, drv_lifo_present' = drv_lifo_present,
    drv_dq_pushed' = drv_dq_pushed, drv_lifo_writes' = drv_lifo_writes, drv_done' = drv_done,
    gc_satb_active' = gc_satb_active, gc_slot_val' = gc_slot_val,
    gc_satb_marked' = gc_satb_marked, gc_card_dirty' = gc_card_dirty,
    st_n' = st_n, st_buf_written' = st_buf_written, st_nbuf_written' = st_nbuf_written,
    st_tail_pub' = st_tail_pub, st_thief_saw_partial' = st_thief_saw_partial,
    sem_permits' = sem_permits, sem_closed' = sem_closed,
    sem_has_waiters' = sem_has_waiters, sem_held' = sem_held, sem_total_init' = sem_total_init,
  }

  // --- Pillar 2B Actions: Value-Identity Barrier Elision & Dual-Loop Batch Steal ---
  action gc_toggle_satb = all {
    gc_satb_active' = not(gc_satb_active),
    gc_slot_val' = gc_slot_val, gc_satb_marked' = gc_satb_marked, gc_card_dirty' = gc_card_dirty,
    st_n' = st_n, st_buf_written' = st_buf_written, st_nbuf_written' = st_nbuf_written,
    st_tail_pub' = st_tail_pub, st_thief_saw_partial' = st_thief_saw_partial,
    drv_woken' = drv_woken, drv_slow_n' = drv_slow_n, drv_timer_active' = drv_timer_active,
    drv_caller0_done' = drv_caller0_done, drv_direct_tc' = drv_direct_tc,
    drv_oneshot_ok' = drv_oneshot_ok, drv_uncov' = drv_uncov, drv_woke_io' = drv_woke_io,
    drv_jumped' = drv_jumped, drv_lifo_present' = drv_lifo_present,
    drv_dq_pushed' = drv_dq_pushed, drv_lifo_writes' = drv_lifo_writes, drv_done' = drv_done,
    y_phase' = y_phase, y_pool_head' = y_pool_head, y_pool_len' = y_pool_len,
    y_dq_has_parked' = y_dq_has_parked, y_dq_has_other' = y_dq_has_other,
    y_thief_stole_other' = y_thief_stole_other, y_next_nursery' = y_next_nursery,
    y_oneshot_ok' = y_oneshot_ok, y_next_id' = y_next_id, y_jumped' = y_jumped,
    sem_permits' = sem_permits, sem_closed' = sem_closed,
    sem_has_waiters' = sem_has_waiters, sem_held' = sem_held, sem_total_init' = sem_total_init,
  }

  action gc_store_slot = {
    nondet new_v = oneOf(Set(0, 1, 2))
    val unchanged = (new_v == gc_slot_val)
    all {
      gc_slot_val' = new_v,
      // Skip barrier & store when unchanged; otherwise SATB marks old value and card dirties if new_v != 0
      gc_satb_marked' = if (not(unchanged) and gc_satb_active and gc_slot_val != 0)
                          gc_satb_marked.union(Set(gc_slot_val))
                        else gc_satb_marked,
      gc_card_dirty' = if (not(unchanged) and new_v != 0) true else gc_card_dirty,
      gc_satb_active' = gc_satb_active,
      st_n' = st_n, st_buf_written' = st_buf_written, st_nbuf_written' = st_nbuf_written,
      st_tail_pub' = st_tail_pub, st_thief_saw_partial' = st_thief_saw_partial,
      drv_woken' = drv_woken, drv_slow_n' = drv_slow_n, drv_timer_active' = drv_timer_active,
      drv_caller0_done' = drv_caller0_done, drv_direct_tc' = drv_direct_tc,
      drv_oneshot_ok' = drv_oneshot_ok, drv_uncov' = drv_uncov, drv_woke_io' = drv_woke_io,
      drv_jumped' = drv_jumped, drv_lifo_present' = drv_lifo_present,
      drv_dq_pushed' = drv_dq_pushed, drv_lifo_writes' = drv_lifo_writes, drv_done' = drv_done,
      y_phase' = y_phase, y_pool_head' = y_pool_head, y_pool_len' = y_pool_len,
      y_dq_has_parked' = y_dq_has_parked, y_dq_has_other' = y_dq_has_other,
      y_thief_stole_other' = y_thief_stole_other, y_next_nursery' = y_next_nursery,
      y_oneshot_ok' = y_oneshot_ok, y_next_id' = y_next_id, y_jumped' = y_jumped,
      sem_permits' = sem_permits, sem_closed' = sem_closed,
      sem_has_waiters' = sem_has_waiters, sem_held' = sem_held, sem_total_init' = sem_total_init,
    }
  }

  action steal_dual_loop = {
    nondet n = oneOf(Set(2, 3, 4))
    all {
      st_n == 0,
      st_n' = n,
      // Loop A writes all n-1 lbuf entries, Loop B writes all n-1 lnbuf entries, then RELEASE tail
      st_buf_written' = n - 1,
      st_nbuf_written' = n - 1,
      st_tail_pub' = n - 1,
      st_thief_saw_partial' = false,
      gc_satb_active' = gc_satb_active, gc_slot_val' = gc_slot_val,
      gc_satb_marked' = gc_satb_marked, gc_card_dirty' = gc_card_dirty,
      drv_woken' = drv_woken, drv_slow_n' = drv_slow_n, drv_timer_active' = drv_timer_active,
      drv_caller0_done' = drv_caller0_done, drv_direct_tc' = drv_direct_tc,
      drv_oneshot_ok' = drv_oneshot_ok, drv_uncov' = drv_uncov, drv_woke_io' = drv_woke_io,
      drv_jumped' = drv_jumped, drv_lifo_present' = drv_lifo_present,
      drv_dq_pushed' = drv_dq_pushed, drv_lifo_writes' = drv_lifo_writes, drv_done' = drv_done,
      y_phase' = y_phase, y_pool_head' = y_pool_head, y_pool_len' = y_pool_len,
      y_dq_has_parked' = y_dq_has_parked, y_dq_has_other' = y_dq_has_other,
      y_thief_stole_other' = y_thief_stole_other, y_next_nursery' = y_next_nursery,
      y_oneshot_ok' = y_oneshot_ok, y_next_id' = y_next_id, y_jumped' = y_jumped,
      sem_permits' = sem_permits, sem_closed' = sem_closed,
      sem_has_waiters' = sem_has_waiters, sem_held' = sem_held, sem_total_init' = sem_total_init,
    }
  }

  // --- Pillar 3 Actions: Default count==1 Semaphore Try-Acquire / Release ---
  action sem_try_acq1 = all {
    not(sem_closed),
    not(sem_has_waiters),
    sem_permits >= 1,
    sem_permits' = sem_permits - 1,
    sem_held' = sem_held + 1,
    sem_closed' = sem_closed, sem_has_waiters' = sem_has_waiters, sem_total_init' = sem_total_init,
    drv_woken' = drv_woken, drv_slow_n' = drv_slow_n, drv_timer_active' = drv_timer_active,
    drv_caller0_done' = drv_caller0_done, drv_direct_tc' = drv_direct_tc,
    drv_oneshot_ok' = drv_oneshot_ok, drv_uncov' = drv_uncov, drv_woke_io' = drv_woke_io,
    drv_jumped' = drv_jumped, drv_lifo_present' = drv_lifo_present,
    drv_dq_pushed' = drv_dq_pushed, drv_lifo_writes' = drv_lifo_writes, drv_done' = drv_done,
    y_phase' = y_phase, y_pool_head' = y_pool_head, y_pool_len' = y_pool_len,
    y_dq_has_parked' = y_dq_has_parked, y_dq_has_other' = y_dq_has_other,
    y_thief_stole_other' = y_thief_stole_other, y_next_nursery' = y_next_nursery,
    y_oneshot_ok' = y_oneshot_ok, y_next_id' = y_next_id, y_jumped' = y_jumped,
    gc_satb_active' = gc_satb_active, gc_slot_val' = gc_slot_val,
    gc_satb_marked' = gc_satb_marked, gc_card_dirty' = gc_card_dirty,
    st_n' = st_n, st_buf_written' = st_buf_written, st_nbuf_written' = st_nbuf_written,
    st_tail_pub' = st_tail_pub, st_thief_saw_partial' = st_thief_saw_partial,
  }

  action sem_rel1 = all {
    not(sem_closed),
    not(sem_has_waiters),
    sem_held >= 1,
    sem_permits' = sem_permits + 1,
    sem_held' = sem_held - 1,
    sem_closed' = sem_closed, sem_has_waiters' = sem_has_waiters, sem_total_init' = sem_total_init,
    drv_woken' = drv_woken, drv_slow_n' = drv_slow_n, drv_timer_active' = drv_timer_active,
    drv_caller0_done' = drv_caller0_done, drv_direct_tc' = drv_direct_tc,
    drv_oneshot_ok' = drv_oneshot_ok, drv_uncov' = drv_uncov, drv_woke_io' = drv_woke_io,
    drv_jumped' = drv_jumped, drv_lifo_present' = drv_lifo_present,
    drv_dq_pushed' = drv_dq_pushed, drv_lifo_writes' = drv_lifo_writes, drv_done' = drv_done,
    y_phase' = y_phase, y_pool_head' = y_pool_head, y_pool_len' = y_pool_len,
    y_dq_has_parked' = y_dq_has_parked, y_dq_has_other' = y_dq_has_other,
    y_thief_stole_other' = y_thief_stole_other, y_next_nursery' = y_next_nursery,
    y_oneshot_ok' = y_oneshot_ok, y_next_id' = y_next_id, y_jumped' = y_jumped,
    gc_satb_active' = gc_satb_active, gc_slot_val' = gc_slot_val,
    gc_satb_marked' = gc_satb_marked, gc_card_dirty' = gc_card_dirty,
    st_n' = st_n, st_buf_written' = st_buf_written, st_nbuf_written' = st_nbuf_written,
    st_tail_pub' = st_tail_pub, st_thief_saw_partial' = st_thief_saw_partial,
  }

  action step = any {
    drv_run,
    y_push_deferred,
    y_thief_steals_other,
    y_pop_and_swap,
    y_fallback_commit,
    gc_toggle_satb,
    gc_store_slot,
    steal_dual_loop,
    sem_try_acq1,
    sem_rel1,
  }

  // === Safety Invariants ===
  val inv_drv_conserved =
    not(drv_done) or (
      (if (drv_jumped) 1 else 0) + (if (drv_lifo_present) 1 else 0) + drv_dq_pushed == drv_woken
    )
  val inv_drv_no_jump_caller0_or_tc =
    not(drv_jumped) or (not(drv_caller0_done) and not(drv_direct_tc) and drv_slow_n == 0 and not(drv_timer_active))
  val inv_drv_wake_before_jump =
    not(drv_jumped) or ((drv_woken <= 1 and drv_uncov == 0) or drv_woke_io)
  val inv_drv_zero_lifo_write_on_jump =
    not(drv_jumped) or (drv_lifo_writes == 0)

  // Pool-swap ownership: once yield exits (phase 2 or 3), parked_fk (1) is NEVER both
  // still live in dq AND at the head of fk_pool!
  val inv_yield_no_alias =
    (y_phase < 2) or not(y_dq_has_parked and y_pool_head == 1)
  // On self-pop recycle (picked==1 && jumped && nursery), dq_has_parked is false and pool_head==1, len==2
  val inv_yield_pool_len_exact =
    (y_phase < 2) or (
      if (y_jumped and y_next_nursery) (y_pool_len == 2 and y_pool_head == y_next_id)
      else (y_pool_len == 1 and y_pool_head == 2)
    )
  val inv_steal_complete_before_pub =
    (st_tail_pub == 0) or (st_buf_written == st_tail_pub and st_nbuf_written == st_tail_pub and not(st_thief_saw_partial))
  val inv_sem_conserved =
    sem_permits >= 0 and sem_held >= 0 and (sem_permits + sem_held == sem_total_init)

  val inv_all = and {
    inv_drv_conserved,
    inv_drv_no_jump_caller0_or_tc,
    inv_drv_wake_before_jump,
    inv_drv_zero_lifo_write_on_jump,
    inv_yield_no_alias,
    inv_yield_pool_len_exact,
    inv_steal_complete_before_pub,
    inv_sem_conserved,
  }
}
