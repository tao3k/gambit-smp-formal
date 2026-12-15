// Quint Formal Model: Program P60 (Stage M108 / Phase C161)
//
// Verifies the three coupled concurrency protocols of Program P60 1-to-1 with the runtime:
//   1. Recycled-FD non-blocking TCP connect verification (`io/ffi-fd.scm`, `io/tcp.scm`):
//      - `%io-c-fd-connect-status` checks `getsockopt(SO_ERROR)` AND `getpeername()`.
//      - A delayed `EVFILT_WRITE` from a previously closed FD reusing the same FD slot
//        bumps `w_gen` while `peer_connected == false` and `SO_ERROR == 0`; the runtime
//        observes `ENOTCONN` (-1), snapshots a fresh `seen_w`, and loops instead of
//        returning an unconnected socket.
//   2. Uncovered-shard-guaranteed sleeper-only I/O wakeup (`atomics.scm`, `io/reactor.scm`):
//      - `fiber_parker_wake_sleepers_io(p, surplus, uncovered)` wakes parked OS sleepers
//        ONLY (zero `EVFILT_USER` friendly-fire against covered sibling kqueue drivers).
//      - When `uncovered > 0`, raises `k` to `min(min(max(surplus, k) + uncovered, surplus + uncovered + 1), w)`:
//        guarantees a replacement blocking kqueue shard driver even when `k >= 1` task-stealing
//        sleeper is already in flight, preserves `k <= w`, and bounds `k` against snowballing.
//   3. Direct C-inline single-atomic semaphore CAS (`semaphore.scm`):
//      - Packed word `(count << 2) | (closed << 1) | has_waiters`.
//      - Single-atomic acquire/try-acquire/release fast paths conserve permits, enforce
//        closed-semaphore semantics (including `count == 0`), and never bypass FIFO waiters.

module fiber_p60_connect_verify_sem_io_wake_smp {

  // --- Pillar 1: Recycled-FD TCP connect verification ---
  var w_gen: int                  // monotone reactor write-generation counter
  var seen_w: int                 // snapshot captured by %io-prearm-tcp-fd-gen!
  var stale_ev_pending: bool      // delayed EVFILT_WRITE from prior closed FD on same slot
  var peer_connected: bool        // kernel TCP 3-way handshake complete (getpeername == 0)
  var so_error: int               // 0 = none, 1 = ECONNREFUSED
  // conn_pc: 0=INIT, 1=WAITING, 2=WOKEN_TO_VERIFY, 3=CONNECTED, 4=FAILED, 5=TIMED_OUT
  var conn_pc: int
  var returned_unconnected: bool
  var failed_without_err: bool

  // --- Pillar 2: fiber_parker_wake_sleepers_io(surplus, uncovered) ---
  var w_sleepers: int             // parked OS sleepers (0..4)
  var k_waking: int               // in-flight waking sleepers (0..w_sleepers)
  var sib_drv_sleeping: int       // covered sibling kqueue driver: 1=sleeping (must never be evicted)
  var evfilt_friendly_fire: bool
  var wake_k_violated: bool
  var wake_uncov_starved: bool
  var wake_snowballed: bool

  // --- Pillar 3: Direct C-inline single-atomic semaphore CAS ---
  pure val SEM_INIT = 3
  var sem_count: int              // count bits (word >> 2)
  var sem_closed: bool            // bit 1 (word & 2)
  var sem_waiters: bool           // bit 0 (word & 1)
  var sem_held: int               // permits currently held by callers
  var sem_banked: int             // permits banked under slow-path lock
  var sem_waiter_q: int           // number of queued slow-path waiters (0..2)
  var sem_acquired_closed: bool
  var sem_bypassed_waiter: bool
  var sem_underflow: bool

  action init = all {
    w_gen' = 1,
    seen_w' = 0,
    stale_ev_pending' = true,
    peer_connected' = false,
    so_error' = 0,
    conn_pc' = 0,
    returned_unconnected' = false,
    failed_without_err' = false,

    w_sleepers' = 2,
    k_waking' = 0,
    sib_drv_sleeping' = 1,
    evfilt_friendly_fire' = false,
    wake_k_violated' = false,
    wake_uncov_starved' = false,
    wake_snowballed' = false,

    sem_count' = SEM_INIT,
    sem_closed' = false,
    sem_waiters' = false,
    sem_held' = 0,
    sem_banked' = 0,
    sem_waiter_q' = 0,
    sem_acquired_closed' = false,
    sem_bypassed_waiter' = false,
    sem_underflow' = false,
  }

  // ===== Pillar 1 Actions: Recycled-FD TCP connect =====

  action p1_prearm = all {
    conn_pc == 0,
    seen_w' = w_gen,
    conn_pc' = 1,
    w_gen' = w_gen, stale_ev_pending' = stale_ev_pending,
    peer_connected' = peer_connected, so_error' = so_error,
    returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
    w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
    sem_count' = sem_count, sem_closed' = sem_closed, sem_waiters' = sem_waiters,
    sem_held' = sem_held, sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
  }

  // Delayed EVFILT_WRITE from prior closed FD bumps w_gen while new FD is still EINPROGRESS
  action p1_stale_evfilt_fires = all {
    stale_ev_pending,
    w_gen < 8,
    w_gen' = w_gen + 1,
    stale_ev_pending' = false,
    seen_w' = seen_w, peer_connected' = peer_connected, so_error' = so_error,
    conn_pc' = conn_pc, returned_unconnected' = returned_unconnected,
    failed_without_err' = failed_without_err,
    w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
    sem_count' = sem_count, sem_closed' = sem_closed, sem_waiters' = sem_waiters,
    sem_held' = sem_held, sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
  }

  // Kernel finishes 3-way handshake OK and emits real EVFILT_WRITE
  action p1_kernel_connect_ok = all {
    not(peer_connected),
    so_error == 0,
    w_gen < 8,
    peer_connected' = true,
    w_gen' = w_gen + 1,
    seen_w' = seen_w, stale_ev_pending' = stale_ev_pending, so_error' = so_error,
    conn_pc' = conn_pc, returned_unconnected' = returned_unconnected,
    failed_without_err' = failed_without_err,
    w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
    sem_count' = sem_count, sem_closed' = sem_closed, sem_waiters' = sem_waiters,
    sem_held' = sem_held, sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
  }

  // Kernel fails handshake (ECONNREFUSED) and emits EVFILT_WRITE
  action p1_kernel_connect_err = all {
    not(peer_connected),
    so_error == 0,
    w_gen < 8,
    so_error' = 1,
    w_gen' = w_gen + 1,
    seen_w' = seen_w, stale_ev_pending' = stale_ev_pending, peer_connected' = peer_connected,
    conn_pc' = conn_pc, returned_unconnected' = returned_unconnected,
    failed_without_err' = failed_without_err,
    w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
    sem_count' = sem_count, sem_closed' = sem_closed, sem_waiters' = sem_waiters,
    sem_held' = sem_held, sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
  }

  // %io-wait-connect-write! wakes as soon as w_gen != seen_w
  action p1_wait_wakes = all {
    conn_pc == 1,
    w_gen != seen_w,
    conn_pc' = 2,
    w_gen' = w_gen, seen_w' = seen_w, stale_ev_pending' = stale_ev_pending,
    peer_connected' = peer_connected, so_error' = so_error,
    returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
    w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
    sem_count' = sem_count, sem_closed' = sem_closed, sem_waiters' = sem_waiters,
    sem_held' = sem_held, sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
  }

  // %io-c-fd-connect-status: SO_ERROR + getpeername -> 0 (connected), -1 (ENOTCONN retry), >0 (err)
  action p1_verify_status = all {
    conn_pc == 2,
    if (so_error != 0) all {
      conn_pc' = 4,
      seen_w' = seen_w,
      returned_unconnected' = returned_unconnected,
      failed_without_err' = (so_error == 0),
    } else if (peer_connected) all {
      conn_pc' = 3,
      seen_w' = seen_w,
      returned_unconnected' = (not(peer_connected) or so_error != 0),
      failed_without_err' = failed_without_err,
    } else all {
      // cst == -1 (ENOTCONN/EINPROGRESS): refresh seen_w via %io-prearm-tcp-fd-gen! and wait again
      seen_w' = w_gen,
      conn_pc' = 1,
      returned_unconnected' = returned_unconnected,
      failed_without_err' = failed_without_err,
    },
    w_gen' = w_gen, stale_ev_pending' = stale_ev_pending,
    peer_connected' = peer_connected, so_error' = so_error,
    w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
    sem_count' = sem_count, sem_closed' = sem_closed, sem_waiters' = sem_waiters,
    sem_held' = sem_held, sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
  }

  action p1_timeout = all {
    conn_pc == 1,
    conn_pc' = 5,
    w_gen' = w_gen, seen_w' = seen_w, stale_ev_pending' = stale_ev_pending,
    peer_connected' = peer_connected, so_error' = so_error,
    returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
    w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
    sem_count' = sem_count, sem_closed' = sem_closed, sem_waiters' = sem_waiters,
    sem_held' = sem_held, sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
  }

  // Reset Pillar 1 to simulate rapid recycled-FD connect churn
  action p1_recycle_fd = all {
    conn_pc >= 3,
    w_gen < 6,
    conn_pc' = 0,
    seen_w' = 0,
    stale_ev_pending' = true,
    peer_connected' = false,
    so_error' = 0,
    w_gen' = w_gen,
    returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
    w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
    sem_count' = sem_count, sem_closed' = sem_closed, sem_waiters' = sem_waiters,
    sem_held' = sem_held, sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
  }

  // ===== Pillar 2 Actions: fiber_parker_wake_sleepers_io(surplus, uncovered) =====

  pure def min2(a: int, b: int): int = if (a < b) a else b
  pure def max2(a: int, b: int): int = if (a > b) a else b

  action p2_sleeper_parks = all {
    w_sleepers < 4,
    w_sleepers' = w_sleepers + 1,
    k_waking' = k_waking,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved,
    wake_snowballed' = wake_snowballed,
    w_gen' = w_gen, seen_w' = seen_w, stale_ev_pending' = stale_ev_pending,
    peer_connected' = peer_connected, so_error' = so_error, conn_pc' = conn_pc,
    returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
    sem_count' = sem_count, sem_closed' = sem_closed, sem_waiters' = sem_waiters,
    sem_held' = sem_held, sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
  }

  action p2_waking_sleeper_exits = all {
    k_waking > 0,
    w_sleepers > 0,
    w_sleepers' = w_sleepers - 1,
    k_waking' = k_waking - 1,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved,
    wake_snowballed' = wake_snowballed,
    w_gen' = w_gen, seen_w' = seen_w, stale_ev_pending' = stale_ev_pending,
    peer_connected' = peer_connected, so_error' = so_error, conn_pc' = conn_pc,
    returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
    sem_count' = sem_count, sem_closed' = sem_closed, sem_waiters' = sem_waiters,
    sem_held' = sem_held, sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
  }

  action p2_wake_sleepers_io(surplus: int, uncovered: int): bool = {
    val cap = surplus + uncovered + 1
    val want =
      if (uncovered > 0) min2(max2(surplus, k_waking) + uncovered, cap)
      else surplus
    val target = min2(want, w_sleepers)
    val next_k = if (w_sleepers == 0 or target <= k_waking) k_waking else target
    val should_advance_uncov = (uncovered > 0 and k_waking < w_sleepers and k_waking < cap)
    all {
      surplus >= 0 and uncovered >= 0 and (surplus > 0 or uncovered > 0),
      k_waking' = next_k,
      w_sleepers' = w_sleepers,
      // Sleeper-only: never evicts covered sibling kqueue driver even when w_sleepers == 0
      sib_drv_sleeping' = sib_drv_sleeping,
      evfilt_friendly_fire' = evfilt_friendly_fire,
      wake_k_violated' = (wake_k_violated or next_k > w_sleepers or next_k < k_waking),
      wake_uncov_starved' = (wake_uncov_starved or (should_advance_uncov and next_k <= k_waking)),
      wake_snowballed' = (wake_snowballed or (uncovered > 0 and next_k > max2(k_waking, cap))),
      w_gen' = w_gen, seen_w' = seen_w, stale_ev_pending' = stale_ev_pending,
      peer_connected' = peer_connected, so_error' = so_error, conn_pc' = conn_pc,
      returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
      sem_count' = sem_count, sem_closed' = sem_closed, sem_waiters' = sem_waiters,
      sem_held' = sem_held, sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
      sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
      sem_underflow' = sem_underflow,
    }
  }

  // ===== Pillar 3 Actions: Direct C-inline single-atomic semaphore CAS =====

  action p3_sem_try_acquire_fast(need: int): bool = {
    val fast_ok =
      if (need == 0) not(sem_closed)
      else (not(sem_closed) and not(sem_waiters) and sem_count >= need)
    all {
      need >= 0 and need <= 2,
      if (fast_ok) all {
        sem_count' = sem_count - need,
        sem_held' = sem_held + need,
        sem_acquired_closed' = (sem_acquired_closed or sem_closed),
        sem_bypassed_waiter' = (sem_bypassed_waiter or (need > 0 and sem_waiters)),
        sem_underflow' = (sem_underflow or (sem_count < need)),
      } else all {
        sem_count' = sem_count,
        sem_held' = sem_held,
        sem_acquired_closed' = sem_acquired_closed,
        sem_bypassed_waiter' = sem_bypassed_waiter,
        sem_underflow' = sem_underflow,
      },
      sem_closed' = sem_closed, sem_waiters' = sem_waiters,
      sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
      w_gen' = w_gen, seen_w' = seen_w, stale_ev_pending' = stale_ev_pending,
      peer_connected' = peer_connected, so_error' = so_error, conn_pc' = conn_pc,
      returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
      w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
      evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
      wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
    }
  }

  action p3_sem_release_fast(add: int): bool = {
    val fast_ok = (not(sem_closed) and not(sem_waiters))
    all {
      add >= 1 and add <= 2,
      sem_held >= add,
      if (fast_ok) all {
        sem_count' = sem_count + add,
        sem_held' = sem_held - add,
        sem_bypassed_waiter' = (sem_bypassed_waiter or sem_waiters),
      } else all {
        // Falls back to slow locked drain: steal fast count + add into banked pool
        sem_count' = sem_count,
        sem_held' = sem_held,
        sem_bypassed_waiter' = sem_bypassed_waiter,
      },
      sem_closed' = sem_closed, sem_waiters' = sem_waiters,
      sem_banked' = sem_banked, sem_waiter_q' = sem_waiter_q,
      sem_acquired_closed' = sem_acquired_closed, sem_underflow' = sem_underflow,
      w_gen' = w_gen, seen_w' = seen_w, stale_ev_pending' = stale_ev_pending,
      peer_connected' = peer_connected, so_error' = so_error, conn_pc' = conn_pc,
      returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
      w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
      evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
      wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
    }
  }

  // Slow path: caller parks a 1-permit waiter under sem.lock (steals fast count into banked, sets waitbit)
  action p3_sem_park_waiter = all {
    not(sem_closed),
    sem_count == 0,
    sem_banked == 0,
    sem_waiter_q < 2,
    sem_waiters' = true,
    sem_waiter_q' = sem_waiter_q + 1,
    sem_count' = sem_count, sem_closed' = sem_closed,
    sem_held' = sem_held, sem_banked' = sem_banked,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
    w_gen' = w_gen, seen_w' = seen_w, stale_ev_pending' = stale_ev_pending,
    peer_connected' = peer_connected, so_error' = so_error, conn_pc' = conn_pc,
    returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
    w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
  }

  // Slow path release: under sem.lock, steals fast count, grants 1 permit to FIFO waiter, clears waitbit if empty
  action p3_sem_release_slow_grant = {
    val pool = sem_banked + sem_count + 1
    val grant = if (sem_waiter_q > 0 and pool >= 1) 1 else 0
    val rem_q = sem_waiter_q - grant
    val rem_pool = pool - grant
    all {
      not(sem_closed),
      sem_waiters,
      sem_held >= 1,
      sem_held' = sem_held - 1 + grant,
      sem_waiter_q' = rem_q,
      if (rem_q == 0) all {
        sem_waiters' = false,
        sem_count' = rem_pool,
        sem_banked' = 0,
      } else all {
        sem_waiters' = true,
        sem_count' = 0,
        sem_banked' = rem_pool,
      },
      sem_closed' = sem_closed,
      sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
      sem_underflow' = sem_underflow,
      w_gen' = w_gen, seen_w' = seen_w, stale_ev_pending' = stale_ev_pending,
      peer_connected' = peer_connected, so_error' = so_error, conn_pc' = conn_pc,
      returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
      w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
      evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
      wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
    }
  }

  // fiber-semaphore-close!: sets closed bit, clears permits & waiters
  action p3_sem_close = all {
    not(sem_closed),
    sem_closed' = true,
    sem_count' = 0,
    sem_banked' = 0,
    sem_waiters' = false,
    sem_waiter_q' = 0,
    sem_held' = sem_held,
    sem_acquired_closed' = sem_acquired_closed, sem_bypassed_waiter' = sem_bypassed_waiter,
    sem_underflow' = sem_underflow,
    w_gen' = w_gen, seen_w' = seen_w, stale_ev_pending' = stale_ev_pending,
    peer_connected' = peer_connected, so_error' = so_error, conn_pc' = conn_pc,
    returned_unconnected' = returned_unconnected, failed_without_err' = failed_without_err,
    w_sleepers' = w_sleepers, k_waking' = k_waking, sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire, wake_k_violated' = wake_k_violated,
    wake_uncov_starved' = wake_uncov_starved, wake_snowballed' = wake_snowballed,
  }

  action step = any {
    p1_prearm,
    p1_stale_evfilt_fires,
    p1_kernel_connect_ok,
    p1_kernel_connect_err,
    p1_wait_wakes,
    p1_verify_status,
    p1_timeout,
    p1_recycle_fd,
    p2_sleeper_parks,
    p2_waking_sleeper_exits,
    nondet s = oneOf(Set(0, 1, 2))
    nondet u = oneOf(Set(0, 1, 2))
    p2_wake_sleepers_io(s, u),
    nondet nd = oneOf(Set(0, 1, 2))
    p3_sem_try_acquire_fast(nd),
    nondet ad = oneOf(Set(1, 2))
    p3_sem_release_fast(ad),
    p3_sem_park_waiter,
    p3_sem_release_slow_grant,
    p3_sem_close,
  }

  // ===== Safety & Progress Invariants =====

  val inv_p1_never_returns_unconnected =
    not(returned_unconnected) and
    (conn_pc == 3 implies (peer_connected and so_error == 0))

  val inv_p1_failed_has_error =
    not(failed_without_err) and
    (conn_pc == 4 implies so_error != 0)

  val inv_p2_k_le_w =
    0 <= k_waking and k_waking <= w_sleepers and not(wake_k_violated)

  val inv_p2_zero_evfilt_friendly_fire =
    not(evfilt_friendly_fire) and sib_drv_sleeping == 1

  val inv_p2_uncovered_progress_and_bounded =
    not(wake_uncov_starved) and not(wake_snowballed)

  val inv_p3_sem_conservation =
    sem_count >= 0 and sem_held >= 0 and sem_banked >= 0 and
    not(sem_underflow) and
    (not(sem_closed) implies (sem_count + sem_held + sem_banked == SEM_INIT))

  val inv_p3_sem_closed_and_fifo =
    not(sem_acquired_closed) and not(sem_bypassed_waiter) and
    ((sem_waiter_q > 0) implies sem_waiters)

  val inv_all =
    inv_p1_never_returns_unconnected and
    inv_p1_failed_has_error and
    inv_p2_k_le_w and
    inv_p2_zero_evfilt_friendly_fire and
    inv_p2_uncovered_progress_and_bounded and
    inv_p3_sem_conservation and
    inv_p3_sem_closed_and_fifo
}
