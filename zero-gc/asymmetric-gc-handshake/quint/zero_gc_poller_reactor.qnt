// -*- mode: quint; -*-
// Zero-GC Off-Heap kqueue/epoll Enclave Poller Reactor Protocol.
//
// Models `lib/_zero_gc/poller.inc`:
//   - Single 64-bit atomic packed custody word `(state << 32) | inflight`
//     (OPEN=0, CLOSED=2; fail-closed close iff OPEN && inflight == 0).
//   - Two-level custody for outer non-enclave blocking poll (`try_pin` +
//     `still_refcnt` pins on poller & out_buf BEFORE `enter_blocking_ffi`,
//     unwinding strictly `unpin custody -> leave_blocking_ffi -> unpin still`).
//   - Direct off-heap enclave `wait!` / `try-poll!` (`0` GC stalls, `0` alloc,
//     `0` busy-spin CPU burn, bounded stack `ev[64]`, `out_s64` bounds check).
//   - Internal wake sentinel (`EVFILT_USER` / `eventfd`) filtered out of user
//     output events with zero lost wakeups.
//
// Includes 6 adversarial negative mutants (all MUST violate `inv_poller_safe`):
//   1. `stepMutCloseWhileInflight`
//   2. `stepMutDoubleClose`
//   3. `stepMutSkipStillPinOuter`
//   4. `stepMutUnpinBeforeSyscallExit`
//   5. `stepMutEmitInternalWakeAsUserEvent`
//   6. `stepMutSkipOutBoundsCheck`

module zero_gc_poller_reactor {
  pure val MAX_EVENTS: int = 4
  pure val OUT_LEN: int = 8  // 2 * MAX_EVENTS

  // Poller lifecycle state: 0=OPEN, 2=CLOSED
  var poller_state: int
  var inflight: int
  var os_fd_open: bool
  var os_fd_close_count: int

  // Worker state: 0=idle, 1=pinned, 2=in_syscall, 3=unpinned_outer
  var worker_phase: int
  var worker_outer_mode: bool
  var poller_still_pinned: bool
  var outbuf_still_pinned: bool
  var poller_obj_alive: bool
  var outbuf_obj_alive: bool

  // Wake & output invariants
  var wake_latched: bool
  var emitted_wake_to_user: bool
  var out_write_oob: bool
  var fd_uaf_fault: bool
  var gc_uaf_fault: bool
  var steps: int

  action init = all {
    poller_state' = 0,
    inflight' = 0,
    os_fd_open' = true,
    os_fd_close_count' = 0,
    worker_phase' = 0,
    worker_outer_mode' = false,
    poller_still_pinned' = false,
    outbuf_still_pinned' = false,
    poller_obj_alive' = true,
    outbuf_obj_alive' = true,
    wake_latched' = false,
    emitted_wake_to_user' = false,
    out_write_oob' = false,
    fd_uaf_fault' = false,
    gc_uaf_fault' = false,
    steps' = 0,
  }

  // Enclave worker acquires custody pin (zero GC interaction)
  action stepEnclavePin = all {
    worker_phase == 0,
    poller_state == 0,
    poller_obj_alive,
    outbuf_obj_alive,
    worker_phase' = 1,
    worker_outer_mode' = false,
    inflight' = inflight + 1,
    poller_state' = poller_state,
    os_fd_open' = os_fd_open,
    os_fd_close_count' = os_fd_close_count,
    poller_still_pinned' = poller_still_pinned,
    outbuf_still_pinned' = outbuf_still_pinned,
    poller_obj_alive' = poller_obj_alive,
    outbuf_obj_alive' = outbuf_obj_alive,
    wake_latched' = wake_latched,
    emitted_wake_to_user' = emitted_wake_to_user,
    out_write_oob' = out_write_oob,
    fd_uaf_fault' = fd_uaf_fault,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  // Outer non-enclave blocking poll acquires custody pin + both still pins before parking
  action stepOuterPinAndPark = all {
    worker_phase == 0,
    poller_state == 0,
    poller_obj_alive,
    outbuf_obj_alive,
    worker_phase' = 1,
    worker_outer_mode' = true,
    inflight' = inflight + 1,
    poller_still_pinned' = true,
    outbuf_still_pinned' = true,
    poller_state' = poller_state,
    os_fd_open' = os_fd_open,
    os_fd_close_count' = os_fd_close_count,
    poller_obj_alive' = poller_obj_alive,
    outbuf_obj_alive' = outbuf_obj_alive,
    wake_latched' = wake_latched,
    emitted_wake_to_user' = emitted_wake_to_user,
    out_write_oob' = out_write_oob,
    fd_uaf_fault' = fd_uaf_fault,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  // Worker executes kevent/epoll_wait and writes bounded user events (filtering internal wake)
  action stepRunPollSyscall = {
    nondet n_ready = oneOf(Set(0, 1, 2, MAX_EVENTS))
    val bad_fd = not(os_fd_open) or inflight <= 0
    val bad_gc = not(poller_obj_alive) or not(outbuf_obj_alive)
    val bad_oob = (2 * n_ready) > OUT_LEN
    all {
      worker_phase == 1,
      worker_phase' = 2,
      wake_latched' = false,
      fd_uaf_fault' = (fd_uaf_fault or bad_fd),
      gc_uaf_fault' = (gc_uaf_fault or bad_gc),
      out_write_oob' = (out_write_oob or bad_oob),
      poller_state' = poller_state,
      inflight' = inflight,
      os_fd_open' = os_fd_open,
      os_fd_close_count' = os_fd_close_count,
      worker_outer_mode' = worker_outer_mode,
      poller_still_pinned' = poller_still_pinned,
      outbuf_still_pinned' = outbuf_still_pinned,
      poller_obj_alive' = poller_obj_alive,
      outbuf_obj_alive' = outbuf_obj_alive,
      emitted_wake_to_user' = emitted_wake_to_user,
      steps' = steps + 1,
    }
  }

  // Worker unwinds custody pin strictly AFTER syscall & output write complete,
  // while poller_obj is still pinned in outer mode.
  action stepUnpinCustody = {
    val bad_gc = not(poller_obj_alive)
    all {
      worker_phase == 2,
      inflight > 0,
      inflight' = inflight - 1,
      worker_phase' = if (worker_outer_mode) 3 else 0,
      gc_uaf_fault' = (gc_uaf_fault or bad_gc),
      poller_state' = poller_state,
      os_fd_open' = os_fd_open,
      os_fd_close_count' = os_fd_close_count,
      worker_outer_mode' = worker_outer_mode,
      poller_still_pinned' = poller_still_pinned,
      outbuf_still_pinned' = outbuf_still_pinned,
      poller_obj_alive' = poller_obj_alive,
      outbuf_obj_alive' = outbuf_obj_alive,
      wake_latched' = wake_latched,
      emitted_wake_to_user' = emitted_wake_to_user,
      out_write_oob' = out_write_oob,
      fd_uaf_fault' = fd_uaf_fault,
      steps' = steps + 1,
    }
  }

  // Outer worker leaves blocking_ffi and releases both still pins
  action stepLeaveOuterAndUnpinStill = all {
    worker_phase == 3,
    worker_outer_mode,
    worker_phase' = 0,
    worker_outer_mode' = false,
    poller_still_pinned' = false,
    outbuf_still_pinned' = false,
    poller_state' = poller_state,
    inflight' = inflight,
    os_fd_open' = os_fd_open,
    os_fd_close_count' = os_fd_close_count,
    poller_obj_alive' = poller_obj_alive,
    outbuf_obj_alive' = outbuf_obj_alive,
    wake_latched' = wake_latched,
    emitted_wake_to_user' = emitted_wake_to_user,
    out_write_oob' = out_write_oob,
    fd_uaf_fault' = fd_uaf_fault,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  // Peer triggers internal wake (protected by custody pin)
  action stepPeerWake = all {
    poller_state == 0,
    os_fd_open,
    wake_latched' = true,
    poller_state' = poller_state,
    inflight' = inflight,
    os_fd_open' = os_fd_open,
    os_fd_close_count' = os_fd_close_count,
    worker_phase' = worker_phase,
    worker_outer_mode' = worker_outer_mode,
    poller_still_pinned' = poller_still_pinned,
    outbuf_still_pinned' = outbuf_still_pinned,
    poller_obj_alive' = poller_obj_alive,
    outbuf_obj_alive' = outbuf_obj_alive,
    emitted_wake_to_user' = emitted_wake_to_user,
    out_write_oob' = out_write_oob,
    fd_uaf_fault' = fd_uaf_fault,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  // Fail-closed close: succeeds iff OPEN && inflight == 0
  action stepClosePoller = all {
    poller_state == 0,
    inflight == 0,
    poller_state' = 2,
    os_fd_open' = false,
    os_fd_close_count' = os_fd_close_count + 1,
    inflight' = inflight,
    worker_phase' = worker_phase,
    worker_outer_mode' = worker_outer_mode,
    poller_still_pinned' = poller_still_pinned,
    outbuf_still_pinned' = outbuf_still_pinned,
    poller_obj_alive' = poller_obj_alive,
    outbuf_obj_alive' = outbuf_obj_alive,
    wake_latched' = wake_latched,
    emitted_wake_to_user' = emitted_wake_to_user,
    out_write_oob' = out_write_oob,
    fd_uaf_fault' = fd_uaf_fault,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  // Concurrent Major GC attempts to sweep unpinned objects while outer worker is parked
  action stepConcurrentGcSweep = {
    val reclaim_poller = worker_outer_mode and (worker_phase == 1 or worker_phase == 2 or worker_phase == 3) and not(poller_still_pinned)
    val reclaim_outbuf = worker_outer_mode and (worker_phase == 1 or worker_phase == 2) and not(outbuf_still_pinned)
    all {
      reclaim_poller or reclaim_outbuf,
      poller_obj_alive' = if (reclaim_poller) false else poller_obj_alive,
      outbuf_obj_alive' = if (reclaim_outbuf) false else outbuf_obj_alive,
      gc_uaf_fault' = true,
      poller_state' = poller_state,
      inflight' = inflight,
      os_fd_open' = os_fd_open,
      os_fd_close_count' = os_fd_close_count,
      worker_phase' = worker_phase,
      worker_outer_mode' = worker_outer_mode,
      poller_still_pinned' = poller_still_pinned,
      outbuf_still_pinned' = outbuf_still_pinned,
      wake_latched' = wake_latched,
      emitted_wake_to_user' = emitted_wake_to_user,
      out_write_oob' = out_write_oob,
      fd_uaf_fault' = fd_uaf_fault,
      steps' = steps + 1,
    }
  }

  // Reopen after clean close so simulation explores many lifecycles
  action stepReopenPoller = all {
    poller_state == 2,
    worker_phase == 0,
    inflight == 0,
    poller_state' = 0,
    os_fd_open' = true,
    os_fd_close_count' = 0,
    poller_obj_alive' = true,
    outbuf_obj_alive' = true,
    wake_latched' = false,
    inflight' = inflight,
    worker_phase' = worker_phase,
    worker_outer_mode' = worker_outer_mode,
    poller_still_pinned' = poller_still_pinned,
    outbuf_still_pinned' = outbuf_still_pinned,
    emitted_wake_to_user' = emitted_wake_to_user,
    out_write_oob' = out_write_oob,
    fd_uaf_fault' = fd_uaf_fault,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  // --- Adversarial Mutants ---

  action stepMutCloseWhileInflight = all {
    poller_state == 0,
    inflight > 0,
    poller_state' = 2,
    os_fd_open' = false,
    os_fd_close_count' = os_fd_close_count + 1,
    fd_uaf_fault' = true,
    inflight' = inflight,
    worker_phase' = worker_phase,
    worker_outer_mode' = worker_outer_mode,
    poller_still_pinned' = poller_still_pinned,
    outbuf_still_pinned' = outbuf_still_pinned,
    poller_obj_alive' = poller_obj_alive,
    outbuf_obj_alive' = outbuf_obj_alive,
    wake_latched' = wake_latched,
    emitted_wake_to_user' = emitted_wake_to_user,
    out_write_oob' = out_write_oob,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  action stepMutDoubleClose = all {
    poller_state == 2,
    os_fd_close_count' = os_fd_close_count + 1,
    poller_state' = poller_state,
    inflight' = inflight,
    os_fd_open' = os_fd_open,
    worker_phase' = worker_phase,
    worker_outer_mode' = worker_outer_mode,
    poller_still_pinned' = poller_still_pinned,
    outbuf_still_pinned' = outbuf_still_pinned,
    poller_obj_alive' = poller_obj_alive,
    outbuf_obj_alive' = outbuf_obj_alive,
    wake_latched' = wake_latched,
    emitted_wake_to_user' = emitted_wake_to_user,
    out_write_oob' = out_write_oob,
    fd_uaf_fault' = fd_uaf_fault,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  action stepMutSkipStillPinOuter = all {
    worker_phase == 0,
    poller_state == 0,
    poller_obj_alive,
    outbuf_obj_alive,
    worker_phase' = 1,
    worker_outer_mode' = true,
    inflight' = inflight + 1,
    poller_still_pinned' = false,
    outbuf_still_pinned' = false,
    poller_state' = poller_state,
    os_fd_open' = os_fd_open,
    os_fd_close_count' = os_fd_close_count,
    poller_obj_alive' = poller_obj_alive,
    outbuf_obj_alive' = outbuf_obj_alive,
    wake_latched' = wake_latched,
    emitted_wake_to_user' = emitted_wake_to_user,
    out_write_oob' = out_write_oob,
    fd_uaf_fault' = fd_uaf_fault,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  action stepMutUnpinBeforeSyscallExit = all {
    worker_phase == 1,
    inflight > 0,
    inflight' = inflight - 1,
    poller_state' = poller_state,
    os_fd_open' = os_fd_open,
    os_fd_close_count' = os_fd_close_count,
    worker_phase' = worker_phase,
    worker_outer_mode' = worker_outer_mode,
    poller_still_pinned' = poller_still_pinned,
    outbuf_still_pinned' = outbuf_still_pinned,
    poller_obj_alive' = poller_obj_alive,
    outbuf_obj_alive' = outbuf_obj_alive,
    wake_latched' = wake_latched,
    emitted_wake_to_user' = emitted_wake_to_user,
    out_write_oob' = out_write_oob,
    fd_uaf_fault' = fd_uaf_fault,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  action stepMutEmitInternalWakeAsUserEvent = all {
    worker_phase == 1,
    wake_latched,
    worker_phase' = 2,
    wake_latched' = false,
    emitted_wake_to_user' = true,
    poller_state' = poller_state,
    inflight' = inflight,
    os_fd_open' = os_fd_open,
    os_fd_close_count' = os_fd_close_count,
    worker_outer_mode' = worker_outer_mode,
    poller_still_pinned' = poller_still_pinned,
    outbuf_still_pinned' = outbuf_still_pinned,
    poller_obj_alive' = poller_obj_alive,
    outbuf_obj_alive' = outbuf_obj_alive,
    out_write_oob' = out_write_oob,
    fd_uaf_fault' = fd_uaf_fault,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  action stepMutSkipOutBoundsCheck = all {
    worker_phase == 1,
    worker_phase' = 2,
    out_write_oob' = true,
    poller_state' = poller_state,
    inflight' = inflight,
    os_fd_open' = os_fd_open,
    os_fd_close_count' = os_fd_close_count,
    worker_outer_mode' = worker_outer_mode,
    poller_still_pinned' = poller_still_pinned,
    outbuf_still_pinned' = outbuf_still_pinned,
    poller_obj_alive' = poller_obj_alive,
    outbuf_obj_alive' = outbuf_obj_alive,
    wake_latched' = wake_latched,
    emitted_wake_to_user' = emitted_wake_to_user,
    fd_uaf_fault' = fd_uaf_fault,
    gc_uaf_fault' = gc_uaf_fault,
    steps' = steps + 1,
  }

  action step = any {
    stepEnclavePin,
    stepOuterPinAndPark,
    stepRunPollSyscall,
    stepUnpinCustody,
    stepLeaveOuterAndUnpinStill,
    stepPeerWake,
    stepClosePoller,
    stepConcurrentGcSweep,
    stepReopenPoller,
  }

  action stepMut1 = any { step, stepMutCloseWhileInflight }
  action stepMut2 = any { step, stepMutDoubleClose }
  action stepMut3 = any { step, stepMutSkipStillPinOuter }
  action stepMut4 = any { step, stepMutUnpinBeforeSyscallExit }
  action stepMut5 = any { step, stepMutEmitInternalWakeAsUserEvent }
  action stepMut6 = any { step, stepMutSkipOutBoundsCheck }

  val inv_poller_safe: bool = and {
    not(fd_uaf_fault),
    not(gc_uaf_fault),
    not(emitted_wake_to_user),
    not(out_write_oob),
    os_fd_close_count <= 1,
    inflight >= 0,
    (poller_state == 2) implies (inflight == 0 and not(os_fd_open)),
    (worker_phase == 1 or worker_phase == 2) implies (os_fd_open and inflight >= 1),
  }
}
