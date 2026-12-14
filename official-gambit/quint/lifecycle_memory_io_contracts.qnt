// Bounded formal model for SMP memory sizing, priority lock release,
// SFUN marker rooting, os_io condvar-select multi-borrower refcount custody,
// and multi-waiter ticketlock load-acquire ordering.
module lifecycle_memory_io_contracts {
  import architecture_traits.* from "../../common/quint/architecture_traits"
  // --- 1. Priority-set lock release across multiple threads ---
  var prio_lock_held: bool
  var prio_updates: int
  var prio_done: bool

  // --- 2. Unbounded SMP heap resize floor across processor counts & base calculations ---
  var target_procs: int
  var max_heap: int
  var target_sections: int
  var resize_checked: bool

  // --- 3. os_condvar_select multi-borrower (3 concurrent waiters) refcount vs close/GC ---
  var dev_refcount: int
  var dev_freed: bool
  var s1_stage: int    // 0=idle, 2=in_select, 3=done
  var s2_stage: int    // 0=idle, 2=in_select, 3=done
  var s3_stage: int    // 0=idle, 2=in_select, 3=done
  var close_done: bool
  var select_uaf: bool

  // --- 4. SFUN marker GC root preservation (2-step root then GC+alloc) ---
  var proc_rooted: bool
  var gc_ran: bool
  var marker_dangling: bool
  var sfun_stage: int  // 0=enter, 1=rooted, 3=done

  // --- 5. Weak-memory ticketlock load-acquire ordering (3-ticket chain 0 -> 1 -> 2 -> 3) ---
  var ticket_epoch: int
  var lock_head_visible: int
  var waiter_saw_stale: bool

  action init = all {
    prio_lock_held' = false,
    prio_updates' = 0,
    prio_done' = false,
    target_procs' = 1,
    max_heap' = 0,
    target_sections' = 4,
    resize_checked' = false,
    dev_refcount' = 1,
    dev_freed' = false,
    s1_stage' = 0,
    s2_stage' = 0,
    s3_stage' = 0,
    close_done' = false,
    select_uaf' = false,
    proc_rooted' = false,
    gc_ran' = false,
    marker_dangling' = false,
    sfun_stage' = 0,
    ticket_epoch' = 0,
    lock_head_visible' = 0,
    waiter_saw_stale' = false,
  }

  // --- 1. Priority setter acquires & releases thread lock (up to 2 updates) ---
  action priority_set_complete = all {
    prio_updates < 2,
    prio_lock_held' = false, // fixed: unlocks thread before returning
    prio_updates' = prio_updates + 1,
    prio_done' = (prio_updates + 1 == 2),
    target_procs' = target_procs, max_heap' = max_heap,
    target_sections' = target_sections, resize_checked' = resize_checked,
    dev_refcount' = dev_refcount, dev_freed' = dev_freed,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s3_stage' = s3_stage,
    close_done' = close_done, select_uaf' = select_uaf,
    proc_rooted' = proc_rooted, gc_ran' = gc_ran,
    marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
    ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
    waiter_saw_stale' = waiter_saw_stale,
  }

  // --- 2. Heap resize applies lower_bound_nb_sections unconditionally ---
  action heap_resize_step = {
    nondet p = Set(1, 2, 4, 8, 16, 32, 64).oneOf()
    nondet base_calc = Set(1, 3, 7, 16).oneOf()
    val lower_bound = 2 * p
    val clamped = if (base_calc < lower_bound) lower_bound else base_calc
    all {
      not(resize_checked),
      target_procs' = p,
      max_heap' = 0,
      target_sections' = clamped,
      resize_checked' = true,
      prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
      dev_refcount' = dev_refcount, dev_freed' = dev_freed,
      s1_stage' = s1_stage, s2_stage' = s2_stage, s3_stage' = s3_stage,
      close_done' = close_done, select_uaf' = select_uaf,
      proc_rooted' = proc_rooted, gc_ran' = gc_ran,
      marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
      ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
      waiter_saw_stale' = waiter_saw_stale,
    }
  }

  // --- 3. Three concurrent condvar-select borrowers racing concurrent close ---
  action select1_borrow_and_enter = all {
    s1_stage == 0,
    not(dev_freed),
    dev_refcount > 0,
    dev_refcount' = dev_refcount + 1, // fixed: device_add_ref before unlock
    s1_stage' = 2,
    s2_stage' = s2_stage, s3_stage' = s3_stage,
    dev_freed' = dev_freed, close_done' = close_done, select_uaf' = select_uaf,
    prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
    target_procs' = target_procs, max_heap' = max_heap,
    target_sections' = target_sections, resize_checked' = resize_checked,
    proc_rooted' = proc_rooted, gc_ran' = gc_ran,
    marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
    ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
    waiter_saw_stale' = waiter_saw_stale,
  }

  action select2_borrow_and_enter = all {
    s2_stage == 0,
    not(dev_freed),
    dev_refcount > 0,
    dev_refcount' = dev_refcount + 1, // fixed: device_add_ref before unlock
    s2_stage' = 2,
    s1_stage' = s1_stage, s3_stage' = s3_stage,
    dev_freed' = dev_freed, close_done' = close_done, select_uaf' = select_uaf,
    prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
    target_procs' = target_procs, max_heap' = max_heap,
    target_sections' = target_sections, resize_checked' = resize_checked,
    proc_rooted' = proc_rooted, gc_ran' = gc_ran,
    marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
    ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
    waiter_saw_stale' = waiter_saw_stale,
  }

  action select3_borrow_and_enter = all {
    s3_stage == 0,
    not(dev_freed),
    dev_refcount > 0,
    dev_refcount' = dev_refcount + 1, // fixed: device_add_ref before unlock
    s3_stage' = 2,
    s1_stage' = s1_stage, s2_stage' = s2_stage,
    dev_freed' = dev_freed, close_done' = close_done, select_uaf' = select_uaf,
    prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
    target_procs' = target_procs, max_heap' = max_heap,
    target_sections' = target_sections, resize_checked' = resize_checked,
    proc_rooted' = proc_rooted, gc_ran' = gc_ran,
    marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
    ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
    waiter_saw_stale' = waiter_saw_stale,
  }

  action concurrent_close_release = {
    val next_rc = dev_refcount - 1
    val freed_now = (next_rc == 0)
    val any_in_select = (s1_stage == 2) or (s2_stage == 2) or (s3_stage == 2)
    all {
      not(close_done),
      not(dev_freed),
      dev_refcount > 0,
      dev_refcount' = next_rc,
      dev_freed' = freed_now,
      close_done' = true,
      select_uaf' = (select_uaf or (freed_now and any_in_select)),
      s1_stage' = s1_stage, s2_stage' = s2_stage, s3_stage' = s3_stage,
      prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
      target_procs' = target_procs, max_heap' = max_heap,
      target_sections' = target_sections, resize_checked' = resize_checked,
      proc_rooted' = proc_rooted, gc_ran' = gc_ran,
      marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
      ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
      waiter_saw_stale' = waiter_saw_stale,
    }
  }

  action select1_finish_and_release = {
    val next_rc = dev_refcount - 1
    val freed_now = (next_rc == 0)
    val other_in_select = (s2_stage == 2) or (s3_stage == 2)
    all {
      s1_stage == 2,
      select_uaf' = (select_uaf or dev_freed or (freed_now and other_in_select)),
      dev_refcount' = if (dev_refcount > 0) next_rc else 0,
      dev_freed' = (dev_freed or freed_now),
      s1_stage' = 3, s2_stage' = s2_stage, s3_stage' = s3_stage,
      close_done' = close_done,
      prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
      target_procs' = target_procs, max_heap' = max_heap,
      target_sections' = target_sections, resize_checked' = resize_checked,
      proc_rooted' = proc_rooted, gc_ran' = gc_ran,
      marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
      ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
      waiter_saw_stale' = waiter_saw_stale,
    }
  }

  action select2_finish_and_release = {
    val next_rc = dev_refcount - 1
    val freed_now = (next_rc == 0)
    val other_in_select = (s1_stage == 2) or (s3_stage == 2)
    all {
      s2_stage == 2,
      select_uaf' = (select_uaf or dev_freed or (freed_now and other_in_select)),
      dev_refcount' = if (dev_refcount > 0) next_rc else 0,
      dev_freed' = (dev_freed or freed_now),
      s1_stage' = s1_stage, s2_stage' = 3, s3_stage' = s3_stage,
      close_done' = close_done,
      prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
      target_procs' = target_procs, max_heap' = max_heap,
      target_sections' = target_sections, resize_checked' = resize_checked,
      proc_rooted' = proc_rooted, gc_ran' = gc_ran,
      marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
      ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
      waiter_saw_stale' = waiter_saw_stale,
    }
  }

  action select3_finish_and_release = {
    val next_rc = dev_refcount - 1
    val freed_now = (next_rc == 0)
    val other_in_select = (s1_stage == 2) or (s2_stage == 2)
    all {
      s3_stage == 2,
      select_uaf' = (select_uaf or dev_freed or (freed_now and other_in_select)),
      dev_refcount' = if (dev_refcount > 0) next_rc else 0,
      dev_freed' = (dev_freed or freed_now),
      s1_stage' = s1_stage, s2_stage' = s2_stage, s3_stage' = 3,
      close_done' = close_done,
      prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
      target_procs' = target_procs, max_heap' = max_heap,
      target_sections' = target_sections, resize_checked' = resize_checked,
      proc_rooted' = proc_rooted, gc_ran' = gc_ran,
      marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
      ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
      waiter_saw_stale' = waiter_saw_stale,
    }
  }

  // --- 4. SFUN stack marker roots proc_or_false before ___make_vector GC ---
  action sfun_root_proc = all {
    sfun_stage == 0,
    proc_rooted' = true,
    sfun_stage' = 1,
    gc_ran' = gc_ran, marker_dangling' = marker_dangling,
    prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
    target_procs' = target_procs, max_heap' = max_heap,
    target_sections' = target_sections, resize_checked' = resize_checked,
    dev_refcount' = dev_refcount, dev_freed' = dev_freed,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s3_stage' = s3_stage,
    close_done' = close_done, select_uaf' = select_uaf,
    ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
    waiter_saw_stale' = waiter_saw_stale,
  }

  action sfun_alloc_and_gc = all {
    sfun_stage == 1,
    gc_ran' = true,
    marker_dangling' = (marker_dangling or not(proc_rooted)),
    sfun_stage' = 3,
    proc_rooted' = proc_rooted,
    prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
    target_procs' = target_procs, max_heap' = max_heap,
    target_sections' = target_sections, resize_checked' = resize_checked,
    dev_refcount' = dev_refcount, dev_freed' = dev_freed,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s3_stage' = s3_stage,
    close_done' = close_done, select_uaf' = select_uaf,
    ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
    waiter_saw_stale' = waiter_saw_stale,
  }

  // --- 5. Multi-ticket load-acquire handoff chain (3 sequential handoffs) ---
  action ticketlock_handoff = {
    val acquire_fence = true // fixed: ___WORD_LOAD_ACQUIRE on current_ticket
    val next_epoch = ticket_epoch + 1
    val observed = if (acquire_fence) next_epoch else ticket_epoch
    all {
      ticket_epoch < 3,
      ticket_epoch' = next_epoch,
      lock_head_visible' = next_epoch,
      waiter_saw_stale' = (waiter_saw_stale or (observed != next_epoch)),
      prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
      target_procs' = target_procs, max_heap' = max_heap,
      target_sections' = target_sections, resize_checked' = resize_checked,
      dev_refcount' = dev_refcount, dev_freed' = dev_freed,
      s1_stage' = s1_stage, s2_stage' = s2_stage, s3_stage' = s3_stage,
      close_done' = close_done, select_uaf' = select_uaf,
      proc_rooted' = proc_rooted, gc_ran' = gc_ran,
      marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
    }
  }

  action done_stutter = all {
    prio_done,
    resize_checked,
    (s1_stage == 3 or (s1_stage == 0 and dev_freed)),
    (s2_stage == 3 or (s2_stage == 0 and dev_freed)),
    (s3_stage == 3 or (s3_stage == 0 and dev_freed)),
    close_done,
    sfun_stage == 3,
    ticket_epoch == 3,
    prio_lock_held' = prio_lock_held, prio_updates' = prio_updates, prio_done' = prio_done,
    target_procs' = target_procs, max_heap' = max_heap,
    target_sections' = target_sections, resize_checked' = resize_checked,
    dev_refcount' = dev_refcount, dev_freed' = dev_freed,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s3_stage' = s3_stage,
    close_done' = close_done, select_uaf' = select_uaf,
    proc_rooted' = proc_rooted, gc_ran' = gc_ran,
    marker_dangling' = marker_dangling, sfun_stage' = sfun_stage,
    ticket_epoch' = ticket_epoch, lock_head_visible' = lock_head_visible,
    waiter_saw_stale' = waiter_saw_stale,
  }

  action step = any {
    priority_set_complete,
    heap_resize_step,
    select1_borrow_and_enter,
    select2_borrow_and_enter,
    select3_borrow_and_enter,
    concurrent_close_release,
    select1_finish_and_release,
    select2_finish_and_release,
    select3_finish_and_release,
    sfun_root_proc,
    sfun_alloc_and_gc,
    ticketlock_handoff,
    done_stutter,
  }

  val inv_priority_lock = prio_done implies not(prio_lock_held)
  val inv_resize_floor = resize_checked implies (target_sections >= 2 * target_procs)
  val inv_no_select_uaf =
    refcount_reclamation_inv(
      not(close_done),
      (if (s1_stage == 2) 1 else 0) + (if (s2_stage == 2) 1 else 0) + (if (s3_stage == 2) 1 else 0),
      dev_freed,
      if (dev_freed) 1 else 0,
      select_uaf
    )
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
