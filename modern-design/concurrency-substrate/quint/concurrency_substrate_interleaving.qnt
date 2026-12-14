// Modern-Design Unified Concurrency Substrate Interleaving Specification
// Models four core invariants under hostile preemption, reuse, and exception injection:
//   1. Generational handle table: zero UAF and zero ABA across slot reuse.
//   2. Strict-priority blocking mutex: contending waiters park rather than spin-starving.
//   3. Scoped mutex unwind: synchronous exceptions never leak held mutexes.
//   4. Unified post-registration child reap: zero unreaped zombies after registration.

module concurrency_substrate_interleaving {
  // Generational handle slot state
  var slot_gen: int
  var slot_live: bool
  var slot_borrows: int
  var slot_reclaimed: bool
  var stale_gen: int
  var uaf_observed: bool
  var aba_observed: bool

  // Strict-priority blocking lock + sync-exception state
  var lo_holds_mutex: bool
  var hi_waiting: bool
  var hi_runnable: bool
  var exc_active: bool
  var priority_starved: bool

  // Unified process registration + reap state
  var child_exited: bool
  var child_registered: bool
  var child_reaped: bool

  action init = all {
    slot_gen' = 1,
    slot_live' = true,
    slot_borrows' = 0,
    slot_reclaimed' = false,
    stale_gen' = 1,
    uaf_observed' = false,
    aba_observed' = false,
    lo_holds_mutex' = false,
    hi_waiting' = false,
    hi_runnable' = true,
    exc_active' = false,
    priority_starved' = false,
    child_exited' = false,
    child_registered' = false,
    child_reaped' = false,
  }

  action handle_borrow_live = all {
    slot_live,
    slot_borrows < 3,
    slot_borrows' = slot_borrows + 1,
    uaf_observed' = (uaf_observed or slot_reclaimed),
    slot_gen' = slot_gen,
    slot_live' = slot_live,
    slot_reclaimed' = slot_reclaimed,
    stale_gen' = stale_gen,
    aba_observed' = aba_observed,
    lo_holds_mutex' = lo_holds_mutex,
    hi_waiting' = hi_waiting,
    hi_runnable' = hi_runnable,
    exc_active' = exc_active,
    priority_starved' = priority_starved,
    child_exited' = child_exited,
    child_registered' = child_registered,
    child_reaped' = child_reaped,
  }

  action handle_return_borrow = all {
    slot_borrows > 0,
    slot_borrows' = slot_borrows - 1,
    slot_reclaimed' = (slot_reclaimed or ((not(slot_live)) and (slot_borrows == 1))),
    slot_gen' = slot_gen,
    slot_live' = slot_live,
    stale_gen' = stale_gen,
    uaf_observed' = uaf_observed,
    aba_observed' = aba_observed,
    lo_holds_mutex' = lo_holds_mutex,
    hi_waiting' = hi_waiting,
    hi_runnable' = hi_runnable,
    exc_active' = exc_active,
    priority_starved' = priority_starved,
    child_exited' = child_exited,
    child_registered' = child_registered,
    child_reaped' = child_reaped,
  }

  action handle_release = all {
    slot_live,
    slot_gen < 6,
    slot_live' = false,
    slot_gen' = slot_gen + 1,
    slot_reclaimed' = (slot_borrows == 0),
    slot_borrows' = slot_borrows,
    stale_gen' = stale_gen,
    uaf_observed' = uaf_observed,
    aba_observed' = aba_observed,
    lo_holds_mutex' = lo_holds_mutex,
    hi_waiting' = hi_waiting,
    hi_runnable' = hi_runnable,
    exc_active' = exc_active,
    priority_starved' = priority_starved,
    child_exited' = child_exited,
    child_registered' = child_registered,
    child_reaped' = child_reaped,
  }

  action handle_realloc_slot = all {
    not(slot_live),
    slot_borrows == 0,
    slot_gen < 6,
    slot_gen' = slot_gen + 1,
    slot_live' = true,
    slot_reclaimed' = false,
    slot_borrows' = 0,
    stale_gen' = stale_gen,
    uaf_observed' = uaf_observed,
    aba_observed' = (aba_observed or ((slot_gen + 1) == stale_gen)),
    lo_holds_mutex' = lo_holds_mutex,
    hi_waiting' = hi_waiting,
    hi_runnable' = hi_runnable,
    exc_active' = exc_active,
    priority_starved' = priority_starved,
    child_exited' = child_exited,
    child_registered' = child_registered,
    child_reaped' = child_reaped,
  }

  action lo_acquire_mutex = all {
    not(lo_holds_mutex),
    not(exc_active),
    lo_holds_mutex' = true,
    slot_gen' = slot_gen,
    slot_live' = slot_live,
    slot_borrows' = slot_borrows,
    slot_reclaimed' = slot_reclaimed,
    stale_gen' = stale_gen,
    uaf_observed' = uaf_observed,
    aba_observed' = aba_observed,
    hi_waiting' = hi_waiting,
    hi_runnable' = hi_runnable,
    exc_active' = exc_active,
    priority_starved' = priority_starved,
    child_exited' = child_exited,
    child_registered' = child_registered,
    child_reaped' = child_reaped,
  }

  action hi_park_on_contended_mutex = all {
    lo_holds_mutex,
    hi_runnable,
    hi_waiting' = true,
    hi_runnable' = false,
    slot_gen' = slot_gen,
    slot_live' = slot_live,
    slot_borrows' = slot_borrows,
    slot_reclaimed' = slot_reclaimed,
    stale_gen' = stale_gen,
    uaf_observed' = uaf_observed,
    aba_observed' = aba_observed,
    lo_holds_mutex' = lo_holds_mutex,
    exc_active' = exc_active,
    priority_starved' = priority_starved,
    child_exited' = child_exited,
    child_registered' = child_registered,
    child_reaped' = child_reaped,
  }

  action lo_unlock_or_unwind_on_exc = all {
    lo_holds_mutex,
    lo_holds_mutex' = false,
    hi_runnable' = (hi_runnable or hi_waiting),
    hi_waiting' = false,
    exc_active' = true,
    slot_gen' = slot_gen,
    slot_live' = slot_live,
    slot_borrows' = slot_borrows,
    slot_reclaimed' = slot_reclaimed,
    stale_gen' = stale_gen,
    uaf_observed' = uaf_observed,
    aba_observed' = aba_observed,
    priority_starved' = priority_starved,
    child_exited' = child_exited,
    child_registered' = child_registered,
    child_reaped' = child_reaped,
  }

  action catch_exc = all {
    exc_active,
    exc_active' = false,
    slot_gen' = slot_gen,
    slot_live' = slot_live,
    slot_borrows' = slot_borrows,
    slot_reclaimed' = slot_reclaimed,
    stale_gen' = stale_gen,
    uaf_observed' = uaf_observed,
    aba_observed' = aba_observed,
    lo_holds_mutex' = lo_holds_mutex,
    hi_waiting' = hi_waiting,
    hi_runnable' = hi_runnable,
    priority_starved' = priority_starved,
    child_exited' = child_exited,
    child_registered' = child_registered,
    child_reaped' = child_reaped,
  }

  action child_exit_early = all {
    not(child_exited),
    child_exited' = true,
    child_reaped' = (child_reaped or child_registered),
    slot_gen' = slot_gen,
    slot_live' = slot_live,
    slot_borrows' = slot_borrows,
    slot_reclaimed' = slot_reclaimed,
    stale_gen' = stale_gen,
    uaf_observed' = uaf_observed,
    aba_observed' = aba_observed,
    lo_holds_mutex' = lo_holds_mutex,
    hi_waiting' = hi_waiting,
    hi_runnable' = hi_runnable,
    exc_active' = exc_active,
    priority_starved' = priority_starved,
    child_registered' = child_registered,
  }

  action child_register_and_poll = all {
    not(child_registered),
    child_registered' = true,
    child_reaped' = (child_reaped or child_exited),
    slot_gen' = slot_gen,
    slot_live' = slot_live,
    slot_borrows' = slot_borrows,
    slot_reclaimed' = slot_reclaimed,
    stale_gen' = stale_gen,
    uaf_observed' = uaf_observed,
    aba_observed' = aba_observed,
    lo_holds_mutex' = lo_holds_mutex,
    hi_waiting' = hi_waiting,
    hi_runnable' = hi_runnable,
    exc_active' = exc_active,
    priority_starved' = priority_starved,
    child_exited' = child_exited,
  }

  action step = any {
    handle_borrow_live,
    handle_return_borrow,
    handle_release,
    handle_realloc_slot,
    lo_acquire_mutex,
    hi_park_on_contended_mutex,
    lo_unlock_or_unwind_on_exc,
    catch_exc,
    child_exit_early,
    child_register_and_poll,
  }

  val inv_no_uaf_or_aba =
    (not(uaf_observed)) and (not(aba_observed)) and
    (slot_reclaimed implies ((not(slot_live)) and (slot_borrows == 0)))

  val inv_priority_and_exception_safe =
    (not(priority_starved)) and
    ((lo_holds_mutex and hi_waiting) implies not(hi_runnable)) and
    (exc_active implies not(lo_holds_mutex))

  val inv_registered_zero_zombie =
    (child_registered and child_exited) implies child_reaped

  val invAll =
    inv_no_uaf_or_aba and inv_priority_and_exception_safe and inv_registered_zero_zombie
}
