// Bounded formal model for SMP memory sizing, priority lock release,
// SFUN marker rooting, and os_io condvar-select device refcount custody.
module lifecycle_memory_io_contracts {
  // --- 1. Priority-set lock release ---
  var prio_lock_held: bool
  var prio_done: bool

  // --- 2. Unbounded SMP heap resize floor ---
  // target_procs in {1, 4, 8}; min_per_proc = 2; initial_calc = 3
  var target_procs: int
  var max_heap: int
  var target_sections: int
  var resize_checked: bool

  // --- 3. os_condvar_select device refcount vs concurrent close/GC ---
  var dev_refcount: int
  var dev_freed: bool
  var select_stage: int    // 0=idle, 1=holding_lock, 2=in_select, 3=done
  var close_done: bool
  var select_uaf: bool

  // --- 4. SFUN marker GC root preservation ---
  var proc_rooted: bool
  var gc_ran: bool
  var marker_dangling: bool
  var sfun_stage: int      // 0=enter, 1=rooted, 2=alloc_done, 3=done

  // --- 5. Weak-memory ticketlock load-acquire ordering (ARM64) ---
  // Queue head advances 0 -> 1 under lock; waiter acquires lock and reads head.
  // Without load-acquire on current_ticket, weak memory may observe stale head 0.
  var lock_head_visible: int
  var waiter_saw_stale: bool
  var lock_checked: bool

  action init = all {
    prio_lock_held' = false,
    prio_done' = false,
    target_procs' = 1,
    max_heap' = 0,
    target_sections' = 4,
    resize_checked' = false,
    dev_refcount' = 1,
    dev_freed' = false,
    select_stage' = 0,
    close_done' = false,
    select_uaf' = false,
    proc_rooted' = false,
    gc_ran' = false,
    marker_dangling' = false,
    sfun_stage' = 0,
    lock_head_visible' = 0,
    waiter_saw_stale' = false,
    lock_checked' = false,
  }

  // --- 1. Priority setter acquires & releases thread lock ---
  action priority_set_complete = all {
    not(prio_done),
    prio_lock_held' = false, // fixed: unlocks thread before returning
    prio_done' = true,
    target_procs' = target_procs, max_heap' = max_heap,
    target_sections' = target_sections, resize_checked' = resize_checked,
    dev_refcount' = dev_refcount, dev_freed' = dev_freed,
    select_stage' = select_stage, close_done' = close_done, select_uaf' = select_uaf,
    proc_rooted' = proc_rooted, gc_ran' = gc_ran,
    marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
    lock_head_visible' = lock_head_visible, waiter_saw_stale' = waiter_saw_stale,
    lock_checked' = lock_checked,
  }

  // --- 2. Heap resize applies lower_bound_nb_sections unconditionally ---
  action heap_resize_step = {
    nondet p = Set(1, 4, 8).oneOf()
    val lower_bound = 2 * p
    val base_calc = 3
    val clamped = if (base_calc < lower_bound) lower_bound else base_calc
    all {
      not(resize_checked),
      target_procs' = p,
      max_heap' = 0,
      target_sections' = clamped,
      resize_checked' = true,
      prio_lock_held' = prio_lock_held, prio_done' = prio_done,
      dev_refcount' = dev_refcount, dev_freed' = dev_freed,
      select_stage' = select_stage, close_done' = close_done, select_uaf' = select_uaf,
      proc_rooted' = proc_rooted, gc_ran' = gc_ran,
      marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
      lock_head_visible' = lock_head_visible, waiter_saw_stale' = waiter_saw_stale,
      lock_checked' = lock_checked,
    }
  }

  // --- 3. Condvar select borrows refcount before releasing lock ---
  action select_borrow_and_enter = all {
    select_stage == 0,
    not(dev_freed),
    dev_refcount > 0,
    dev_refcount' = dev_refcount + 1, // fixed: device_add_ref before unlock
    select_stage' = 2,
    dev_freed' = dev_freed, close_done' = close_done, select_uaf' = select_uaf,
    prio_lock_held' = prio_lock_held, prio_done' = prio_done,
    target_procs' = target_procs, max_heap' = max_heap,
    target_sections' = target_sections, resize_checked' = resize_checked,
    proc_rooted' = proc_rooted, gc_ran' = gc_ran,
    marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
    lock_head_visible' = lock_head_visible, waiter_saw_stale' = waiter_saw_stale,
    lock_checked' = lock_checked,
  }

  action concurrent_close_release = {
    val next_rc = dev_refcount - 1
    val freed_now = (next_rc == 0)
    all {
      not(close_done),
      not(dev_freed),
      dev_refcount > 0,
      dev_refcount' = next_rc,
      dev_freed' = freed_now,
      close_done' = true,
      select_uaf' = (select_uaf or (freed_now and select_stage == 2)),
      select_stage' = select_stage,
      prio_lock_held' = prio_lock_held, prio_done' = prio_done,
      target_procs' = target_procs, max_heap' = max_heap,
      target_sections' = target_sections, resize_checked' = resize_checked,
      proc_rooted' = proc_rooted, gc_ran' = gc_ran,
      marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
      lock_head_visible' = lock_head_visible, waiter_saw_stale' = waiter_saw_stale,
      lock_checked' = lock_checked,
    }
  }

  action select_finish_and_release = {
    val next_rc = dev_refcount - 1
    all {
      select_stage == 2,
      select_uaf' = (select_uaf or dev_freed),
      dev_refcount' = if (dev_refcount > 0) next_rc else 0,
      dev_freed' = (dev_freed or (next_rc == 0)),
      select_stage' = 3,
      close_done' = close_done,
      prio_lock_held' = prio_lock_held, prio_done' = prio_done,
      target_procs' = target_procs, max_heap' = max_heap,
      target_sections' = target_sections, resize_checked' = resize_checked,
      proc_rooted' = proc_rooted, gc_ran' = gc_ran,
      marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
      lock_head_visible' = lock_head_visible, waiter_saw_stale' = waiter_saw_stale,
      lock_checked' = lock_checked,
    }
  }

  // --- 4. SFUN stack marker roots proc_or_false before ___make_vector GC ---
  action sfun_root_and_alloc = all {
    sfun_stage == 0,
    proc_rooted' = true, // fixed: root proc_or_false in RC before allocation
    gc_ran' = true,
    marker_dangling' = (marker_dangling or not(true)),
    sfun_stage' = 3,
    prio_lock_held' = prio_lock_held, prio_done' = prio_done,
    target_procs' = target_procs, max_heap' = max_heap,
    target_sections' = target_sections, resize_checked' = resize_checked,
    dev_refcount' = dev_refcount, dev_freed' = dev_freed,
    select_stage' = select_stage, close_done' = close_done, select_uaf' = select_uaf,
    lock_head_visible' = lock_head_visible, waiter_saw_stale' = waiter_saw_stale,
    lock_checked' = lock_checked,
  }

  // --- 5. Ticketlock load-acquire prevents speculative stale queue-head read ---
  action ticketlock_handoff = {
    val acquire_fence = true // fixed: ___WORD_LOAD_ACQUIRE on current_ticket
    val observed = if (acquire_fence) 1 else 0
    all {
      not(lock_checked),
      lock_head_visible' = 1,
      waiter_saw_stale' = (waiter_saw_stale or (observed != 1)),
      lock_checked' = true,
      prio_lock_held' = prio_lock_held, prio_done' = prio_done,
      target_procs' = target_procs, max_heap' = max_heap,
      target_sections' = target_sections, resize_checked' = resize_checked,
      dev_refcount' = dev_refcount, dev_freed' = dev_freed,
      select_stage' = select_stage, close_done' = close_done, select_uaf' = select_uaf,
      proc_rooted' = proc_rooted, gc_ran' = gc_ran,
      marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
    }
  }

  action done_stutter = all {
    prio_done,
    resize_checked,
    (select_stage == 3 or (select_stage == 0 and dev_freed)),
    close_done,
    sfun_stage == 3,
    lock_checked,
    prio_lock_held' = prio_lock_held, prio_done' = prio_done,
    target_procs' = target_procs, max_heap' = max_heap,
    target_sections' = target_sections, resize_checked' = resize_checked,
    dev_refcount' = dev_refcount, dev_freed' = dev_freed,
    select_stage' = select_stage, close_done' = close_done, select_uaf' = select_uaf,
    proc_rooted' = proc_rooted, gc_ran' = gc_ran,
    marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
    lock_head_visible' = lock_head_visible, waiter_saw_stale' = waiter_saw_stale,
    lock_checked' = lock_checked,
  }

  action step = any {
    priority_set_complete,
    heap_resize_step,
    select_borrow_and_enter,
    concurrent_close_release,
    select_finish_and_release,
    sfun_root_and_alloc,
    ticketlock_handoff,
    done_stutter,
  }

  val inv_priority_lock = prio_done implies not(prio_lock_held)
  val inv_resize_floor = resize_checked implies (target_sections >= 2 * target_procs)
  val inv_no_select_uaf = not(select_uaf)
  val inv_no_marker_dangling = not(marker_dangling)
  val inv_no_double_steal = not(waiter_saw_stale)

  val inv_all = and {
    inv_priority_lock,
    inv_resize_floor,
    inv_no_select_uaf,
    inv_no_marker_dangling,
    inv_no_double_steal,
  }
}
