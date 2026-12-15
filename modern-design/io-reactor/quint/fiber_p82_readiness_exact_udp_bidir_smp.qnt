// ============================================================================
// Program P82 (Stage M130 / Phase C183): Unified Zero-EAGAIN Readiness &
// Byte-Credit Protocol Across `read-exact`, `write-all`, `copy`, UDP Recv,
// and Armed-Gated Full-Duplex Bidir Stall-Unblock Re-Check
// ============================================================================
// Models 1-to-1 with:
//   - io/ffi-fd.scm  (%io-c-fd-read-exact-gen-nb, %io-c-fd-write-all-gen-nb,
//                     %io-c-fd-copy-nb! tail drain, fiber_io_bidir_step_c)
//   - io/ffi-net.scm (fiber_udp_recv_from_raw, %io-c-udp-recv-gen-nb,
//                     %io-c-udp-recv-from-gen-nb)
// ============================================================================

module fiber_p82_readiness_exact_udp_bidir_smp {

  // ==========================================================================
  // Part 1: `%io-c-fd-read-exact-gen-nb` Byte-Credit & EV_EOF Protocol
  // ==========================================================================
  // Kernel byte-stream buffer (`rx_bytes >= 0`) and sticky EOF (`rx_eof`)
  var rx_bytes: int
  var rx_eof: bool
  // Packed r_state fields:
  //   rx_ready: 0 or 1
  //   rx_gen: monotonic generation
  //   rx_avail: -1 = AVAIL_UNKNOWN (used on EV_EOF or non-byte-stream), else >= 0
  var rx_ready: int
  var rx_gen: int
  var rx_avail: int
  // Worker state: 0=idle, 1=read_exact_active, 2=park_check, 3=parked
  var rx_w_state: int
  var rx_w_seen: int
  var rx_w_want: int
  var rx_w_tot: int
  var rx_lost_wakeup: bool
  var rx_missed_eof: bool

  // ==========================================================================
  // Part 2: Readiness-Gated UDP Fast Path (`byte_stream = 0`, `avail = UNKNOWN`)
  // ==========================================================================
  var udp_q_normal: int
  var udp_q_zero: int
  var udp_r_ready: int
  var udp_r_gen: int
  var udp_w_state: int     // 0=idle, 1=peeked_ready, 2=eagain_clear, 3=park_check, 4=parked
  var udp_w_seen: int
  var udp_lost_wakeup: bool

  // ==========================================================================
  // Part 3: Armed-Gated `fiber_io_bidir_step_c` Stall-Unblock Re-Check
  // ==========================================================================
  var ab_armed: bool       // whether EVFILT_READ/WRITE is armed for stalled dir
  var ab_skip: bool
  var ab_seen: int
  var ab_ready: int
  var ab_gen: int
  var ab_parked: bool
  var ab_data_avail: bool
  var bidir_spurious_unblock: bool
  var bidir_lost_wakeup: bool

  action init = all {
    rx_bytes' = 0,
    rx_eof' = false,
    rx_ready' = 0,
    rx_gen' = 1,
    rx_avail' = 0,
    rx_w_state' = 0,
    rx_w_seen' = 0,
    rx_w_want' = 64,
    rx_w_tot' = 0,
    rx_lost_wakeup' = false,
    rx_missed_eof' = false,

    udp_q_normal' = 0,
    udp_q_zero' = 0,
    udp_r_ready' = 0,
    udp_r_gen' = 1,
    udp_w_state' = 0,
    udp_w_seen' = 0,
    udp_lost_wakeup' = false,

    ab_armed' = false,
    ab_skip' = false,
    ab_seen' = 0,
    ab_ready' = 0,
    ab_gen' = 1,
    ab_parked' = false,
    ab_data_avail' = false,
    bidir_spurious_unblock' = false,
    bidir_lost_wakeup' = false,
  }

  // ---- Part 1 Actions: Byte-Stream `read-exact` + `consume_read` + `EV_EOF` ----
  action step_rx_arrive_bytes = {
    nondet add_b = oneOf(Set(32, 64))
    val nb = rx_bytes + add_b
    // Reactor publishes (gen+1, ready=1, avail = if rx_eof then -1 else nb)
    all {
      rx_bytes < 128,
      not(rx_eof),
      rx_bytes' = nb,
      rx_eof' = rx_eof,
      rx_ready' = 1,
      rx_gen' = rx_gen + 1,
      rx_avail' = nb,
      rx_w_state' = if (rx_w_state == 3) 0 else rx_w_state,
      rx_w_seen' = rx_w_seen,
      rx_w_want' = rx_w_want,
      rx_w_tot' = rx_w_tot,
      rx_lost_wakeup' = rx_lost_wakeup,
      rx_missed_eof' = rx_missed_eof,
      udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
      udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
      udp_w_state' = udp_w_state, udp_w_seen' = udp_w_seen,
      udp_lost_wakeup' = udp_lost_wakeup,
      ab_armed' = ab_armed, ab_skip' = ab_skip, ab_seen' = ab_seen,
      ab_ready' = ab_ready, ab_gen' = ab_gen, ab_parked' = ab_parked,
      ab_data_avail' = ab_data_avail,
      bidir_spurious_unblock' = bidir_spurious_unblock,
      bidir_lost_wakeup' = bidir_lost_wakeup,
    }
  }

  action step_rx_arrive_eof = all {
    not(rx_eof),
    rx_bytes' = rx_bytes,
    rx_eof' = true,
    // EV_EOF publishes AVAIL_UNKNOWN (-1) and ready=1 so consume_read NEVER clears ready!
    rx_ready' = 1,
    rx_gen' = rx_gen + 1,
    rx_avail' = -1,
    rx_w_state' = if (rx_w_state == 3) 0 else rx_w_state,
    rx_w_seen' = rx_w_seen,
    rx_w_want' = rx_w_want,
    rx_w_tot' = rx_w_tot,
    rx_lost_wakeup' = rx_lost_wakeup,
    rx_missed_eof' = rx_missed_eof,
    udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
    udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
    udp_w_state' = udp_w_state, udp_w_seen' = udp_w_seen,
    udp_lost_wakeup' = udp_lost_wakeup,
    ab_armed' = ab_armed, ab_skip' = ab_skip, ab_seen' = ab_seen,
    ab_ready' = ab_ready, ab_gen' = ab_gen, ab_parked' = ab_parked,
    ab_data_avail' = ab_data_avail,
    bidir_spurious_unblock' = bidir_spurious_unblock,
    bidir_lost_wakeup' = bidir_lost_wakeup,
  }

  // Worker Step 1a: `fiber_io_st_peek_ready_acq` on entry to `%io-c-fd-read-exact-gen-nb`
  action step_rx_peek = all {
    rx_w_state == 0,
    rx_w_seen' = rx_gen,
    rx_w_want' = 64,
    rx_w_tot' = 0,
    rx_w_state' = if (rx_ready == 0) 2 else 1,
    rx_bytes' = rx_bytes, rx_eof' = rx_eof,
    rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
    rx_lost_wakeup' = rx_lost_wakeup, rx_missed_eof' = rx_missed_eof,
    udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
    udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
    udp_w_state' = udp_w_state, udp_w_seen' = udp_w_seen,
    udp_lost_wakeup' = udp_lost_wakeup,
    ab_armed' = ab_armed, ab_skip' = ab_skip, ab_seen' = ab_seen,
    ab_ready' = ab_ready, ab_gen' = ab_gen, ab_parked' = ab_parked,
    ab_data_avail' = ab_data_avail,
    bidir_spurious_unblock' = bidir_spurious_unblock,
    bidir_lost_wakeup' = bidir_lost_wakeup,
  }

  // Worker Step 1b: `read()` + `fiber_io_st_consume_read` / `clear_ready_at`
  action step_rx_read_step = {
    val rem = rx_w_want - rx_w_tot
    val take = if (rx_bytes < rem) rx_bytes else rem
    // `consume_read`: updates avail & clears ready iff gen == rx_w_seen and avail != -1
    val upd_same_gen = (rx_gen == rx_w_seen and rx_avail > 0)
    val next_ready_on_read =
      if (upd_same_gen and take >= rx_avail) 0 else rx_ready
    val next_avail_on_read =
      if (upd_same_gen and take >= rx_avail) 0
      else if (upd_same_gen) rx_avail - take
      else rx_avail
    all {
      rx_w_state == 1,
      if (take > 0) all {
        rx_bytes' = rx_bytes - take,
        rx_ready' = next_ready_on_read,
        rx_avail' = next_avail_on_read,
        rx_w_tot' = rx_w_tot + take,
        // If reached want OR next peek sees ready==0, return tot (>0) to Scheme!
        rx_w_state' = if (rx_w_tot + take >= rx_w_want or next_ready_on_read == 0) 0 else 1,
      } else if (rx_eof) all {
        // read() returns 0 (EOF) -> done
        rx_bytes' = rx_bytes,
        rx_ready' = rx_ready,
        rx_avail' = rx_avail,
        rx_w_tot' = rx_w_tot,
        rx_w_state' = 0,
      } else all {
        // EAGAIN -> clear_ready_at(rx_w_seen)
        rx_bytes' = rx_bytes,
        rx_ready' = if (rx_gen == rx_w_seen) 0 else rx_ready,
        rx_avail' = if (rx_gen == rx_w_seen) 0 else rx_avail,
        rx_w_tot' = rx_w_tot,
        rx_w_state' = if (rx_w_tot == 0) 2 else 0,
      },
      rx_eof' = rx_eof,
      rx_gen' = rx_gen,
      rx_w_seen' = rx_w_seen,
      rx_w_want' = rx_w_want,
      rx_lost_wakeup' = rx_lost_wakeup,
      rx_missed_eof' = rx_missed_eof,
      udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
      udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
      udp_w_state' = udp_w_state, udp_w_seen' = udp_w_seen,
      udp_lost_wakeup' = udp_lost_wakeup,
      ab_armed' = ab_armed, ab_skip' = ab_skip, ab_seen' = ab_seen,
      ab_ready' = ab_ready, ab_gen' = ab_gen, ab_parked' = ab_parked,
      ab_data_avail' = ab_data_avail,
      bidir_spurious_unblock' = bidir_spurious_unblock,
      bidir_lost_wakeup' = bidir_lost_wakeup,
    }
  }

  // Worker Step 1c: Park check (`rx_gen == rx_w_seen`)
  action step_rx_park = {
    val park_ok = (rx_gen == rx_w_seen)
    val lost = park_ok and (rx_bytes > 0)
    val meof = park_ok and rx_eof
    all {
      rx_w_state == 2,
      rx_w_state' = if (park_ok) 3 else 0,
      rx_lost_wakeup' = (rx_lost_wakeup or lost),
      rx_missed_eof' = (rx_missed_eof or meof),
      rx_bytes' = rx_bytes, rx_eof' = rx_eof,
      rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
      rx_w_seen' = rx_w_seen, rx_w_want' = rx_w_want, rx_w_tot' = rx_w_tot,
      udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
      udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
      udp_w_state' = udp_w_state, udp_w_seen' = udp_w_seen,
      udp_lost_wakeup' = udp_lost_wakeup,
      ab_armed' = ab_armed, ab_skip' = ab_skip, ab_seen' = ab_seen,
      ab_ready' = ab_ready, ab_gen' = ab_gen, ab_parked' = ab_parked,
      ab_data_avail' = ab_data_avail,
      bidir_spurious_unblock' = bidir_spurious_unblock,
      bidir_lost_wakeup' = bidir_lost_wakeup,
    }
  }

  // ---- Part 2 Actions: UDP Fast Path (`64B + 0B` datagram pairs) ----
  action step_udp_arrive = {
    nondet kind = oneOf(Set(1, 2, 3))
    val next_norm = if (kind == 1 or kind == 3) udp_q_normal + 1 else udp_q_normal
    val next_zero = if (kind == 2 or kind == 3) udp_q_zero + 1 else udp_q_zero
    all {
      udp_q_normal + udp_q_zero < 6,
      udp_q_normal' = next_norm,
      udp_q_zero' = next_zero,
      udp_r_ready' = 1,
      udp_r_gen' = udp_r_gen + 1,
      udp_w_state' = if (udp_w_state == 4) 0 else udp_w_state,
      udp_w_seen' = udp_w_seen,
      udp_lost_wakeup' = udp_lost_wakeup,
      rx_bytes' = rx_bytes, rx_eof' = rx_eof,
      rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
      rx_w_state' = rx_w_state, rx_w_seen' = rx_w_seen,
      rx_w_want' = rx_w_want, rx_w_tot' = rx_w_tot,
      rx_lost_wakeup' = rx_lost_wakeup, rx_missed_eof' = rx_missed_eof,
      ab_armed' = ab_armed, ab_skip' = ab_skip, ab_seen' = ab_seen,
      ab_ready' = ab_ready, ab_gen' = ab_gen, ab_parked' = ab_parked,
      ab_data_avail' = ab_data_avail,
      bidir_spurious_unblock' = bidir_spurious_unblock,
      bidir_lost_wakeup' = bidir_lost_wakeup,
    }
  }

  action step_udp_peek = all {
    udp_w_state == 0,
    udp_w_seen' = udp_r_gen,
    udp_w_state' = if (udp_r_ready == 0) 3 else 1,
    udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
    udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
    udp_lost_wakeup' = udp_lost_wakeup,
    rx_bytes' = rx_bytes, rx_eof' = rx_eof,
    rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
    rx_w_state' = rx_w_state, rx_w_seen' = rx_w_seen,
    rx_w_want' = rx_w_want, rx_w_tot' = rx_w_tot,
    rx_lost_wakeup' = rx_lost_wakeup, rx_missed_eof' = rx_missed_eof,
    ab_armed' = ab_armed, ab_skip' = ab_skip, ab_seen' = ab_seen,
    ab_ready' = ab_ready, ab_gen' = ab_gen, ab_parked' = ab_parked,
    ab_data_avail' = ab_data_avail,
    bidir_spurious_unblock' = bidir_spurious_unblock,
    bidir_lost_wakeup' = bidir_lost_wakeup,
  }

  action step_udp_recvfrom = all {
    udp_w_state == 1,
    if (udp_q_normal > 0) all {
      udp_q_normal' = udp_q_normal - 1,
      udp_q_zero' = udp_q_zero,
      udp_w_state' = 0,
    } else if (udp_q_zero > 0) all {
      udp_q_normal' = udp_q_normal,
      udp_q_zero' = udp_q_zero - 1,
      udp_w_state' = 0,
    } else all {
      udp_q_normal' = udp_q_normal,
      udp_q_zero' = udp_q_zero,
      udp_w_state' = 2,
    },
    udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
    udp_w_seen' = udp_w_seen, udp_lost_wakeup' = udp_lost_wakeup,
    rx_bytes' = rx_bytes, rx_eof' = rx_eof,
    rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
    rx_w_state' = rx_w_state, rx_w_seen' = rx_w_seen,
    rx_w_want' = rx_w_want, rx_w_tot' = rx_w_tot,
    rx_lost_wakeup' = rx_lost_wakeup, rx_missed_eof' = rx_missed_eof,
    ab_armed' = ab_armed, ab_skip' = ab_skip, ab_seen' = ab_seen,
    ab_ready' = ab_ready, ab_gen' = ab_gen, ab_parked' = ab_parked,
    ab_data_avail' = ab_data_avail,
    bidir_spurious_unblock' = bidir_spurious_unblock,
    bidir_lost_wakeup' = bidir_lost_wakeup,
  }

  action step_udp_clear = all {
    udp_w_state == 2,
    udp_r_ready' = if (udp_r_gen == udp_w_seen) 0 else udp_r_ready,
    udp_w_state' = 3,
    udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
    udp_r_gen' = udp_r_gen, udp_w_seen' = udp_w_seen,
    udp_lost_wakeup' = udp_lost_wakeup,
    rx_bytes' = rx_bytes, rx_eof' = rx_eof,
    rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
    rx_w_state' = rx_w_state, rx_w_seen' = rx_w_seen,
    rx_w_want' = rx_w_want, rx_w_tot' = rx_w_tot,
    rx_lost_wakeup' = rx_lost_wakeup, rx_missed_eof' = rx_missed_eof,
    ab_armed' = ab_armed, ab_skip' = ab_skip, ab_seen' = ab_seen,
    ab_ready' = ab_ready, ab_gen' = ab_gen, ab_parked' = ab_parked,
    ab_data_avail' = ab_data_avail,
    bidir_spurious_unblock' = bidir_spurious_unblock,
    bidir_lost_wakeup' = bidir_lost_wakeup,
  }

  action step_udp_park = {
    val park_ok = (udp_r_gen == udp_w_seen)
    val lost = park_ok and (udp_q_normal + udp_q_zero > 0)
    all {
      udp_w_state == 3,
      udp_w_state' = if (park_ok) 4 else 0,
      udp_lost_wakeup' = (udp_lost_wakeup or lost),
      udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
      udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
      udp_w_seen' = udp_w_seen,
      rx_bytes' = rx_bytes, rx_eof' = rx_eof,
      rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
      rx_w_state' = rx_w_state, rx_w_seen' = rx_w_seen,
      rx_w_want' = rx_w_want, rx_w_tot' = rx_w_tot,
      rx_lost_wakeup' = rx_lost_wakeup, rx_missed_eof' = rx_missed_eof,
      ab_armed' = ab_armed, ab_skip' = ab_skip, ab_seen' = ab_seen,
      ab_ready' = ab_ready, ab_gen' = ab_gen, ab_parked' = ab_parked,
      ab_data_avail' = ab_data_avail,
      bidir_spurious_unblock' = bidir_spurious_unblock,
      bidir_lost_wakeup' = bidir_lost_wakeup,
    }
  }

  // ---- Part 3 Actions: Armed-Gated Bidir Stall-Unblock Re-Check ----
  action step_bidir_eagain = all {
    not(ab_parked),
    not(ab_skip),
    not(ab_data_avail),
    ab_skip' = true,
    ab_seen' = ab_gen,
    ab_ready' = 0,
    ab_armed' = ab_armed,
    ab_gen' = ab_gen, ab_parked' = ab_parked, ab_data_avail' = ab_data_avail,
    bidir_spurious_unblock' = bidir_spurious_unblock,
    bidir_lost_wakeup' = bidir_lost_wakeup,
    rx_bytes' = rx_bytes, rx_eof' = rx_eof,
    rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
    rx_w_state' = rx_w_state, rx_w_seen' = rx_w_seen,
    rx_w_want' = rx_w_want, rx_w_tot' = rx_w_tot,
    rx_lost_wakeup' = rx_lost_wakeup, rx_missed_eof' = rx_missed_eof,
    udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
    udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
    udp_w_state' = udp_w_state, udp_w_seen' = udp_w_seen,
    udp_lost_wakeup' = udp_lost_wakeup,
  }

  action step_bidir_reactor_ready = all {
    ab_armed,
    ab_ready' = 1,
    ab_gen' = ab_gen + 1,
    ab_data_avail' = true,
    ab_parked' = false,
    ab_armed' = ab_armed, ab_skip' = ab_skip, ab_seen' = ab_seen,
    bidir_spurious_unblock' = bidir_spurious_unblock,
    bidir_lost_wakeup' = bidir_lost_wakeup,
    rx_bytes' = rx_bytes, rx_eof' = rx_eof,
    rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
    rx_w_state' = rx_w_state, rx_w_seen' = rx_w_seen,
    rx_w_want' = rx_w_want, rx_w_tot' = rx_w_tot,
    rx_lost_wakeup' = rx_lost_wakeup, rx_missed_eof' = rx_missed_eof,
    udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
    udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
    udp_w_state' = udp_w_state, udp_w_seen' = udp_w_seen,
    udp_lost_wakeup' = udp_lost_wakeup,
  }

  // Opposite direction made progress -> armed-gated re-check!
  // Note: peek_ready_acq returns 1 when NOT armed, so caller MUST check `ab_armed` first!
  action step_bidir_recheck = {
    val effective_ready = if (ab_armed) (ab_ready == 1) else false
    val unblocked = ab_skip and effective_ready
    val spurious = unblocked and not(ab_data_avail)
    all {
      not(ab_parked),
      ab_skip,
      ab_skip' = if (unblocked) false else true,
      bidir_spurious_unblock' = (bidir_spurious_unblock or spurious),
      ab_armed' = ab_armed, ab_seen' = ab_seen, ab_ready' = ab_ready,
      ab_gen' = ab_gen, ab_parked' = ab_parked, ab_data_avail' = ab_data_avail,
      bidir_lost_wakeup' = bidir_lost_wakeup,
      rx_bytes' = rx_bytes, rx_eof' = rx_eof,
      rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
      rx_w_state' = rx_w_state, rx_w_seen' = rx_w_seen,
      rx_w_want' = rx_w_want, rx_w_tot' = rx_w_tot,
      rx_lost_wakeup' = rx_lost_wakeup, rx_missed_eof' = rx_missed_eof,
      udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
      udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
      udp_w_state' = udp_w_state, udp_w_seen' = udp_w_seen,
      udp_lost_wakeup' = udp_lost_wakeup,
    }
  }

  action step_bidir_consume = all {
    not(ab_parked),
    not(ab_skip),
    ab_data_avail,
    ab_data_avail' = false,
    ab_armed' = ab_armed, ab_skip' = false, ab_seen' = ab_seen,
    ab_ready' = ab_ready, ab_gen' = ab_gen, ab_parked' = ab_parked,
    bidir_spurious_unblock' = bidir_spurious_unblock,
    bidir_lost_wakeup' = bidir_lost_wakeup,
    rx_bytes' = rx_bytes, rx_eof' = rx_eof,
    rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
    rx_w_state' = rx_w_state, rx_w_seen' = rx_w_seen,
    rx_w_want' = rx_w_want, rx_w_tot' = rx_w_tot,
    rx_lost_wakeup' = rx_lost_wakeup, rx_missed_eof' = rx_missed_eof,
    udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
    udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
    udp_w_state' = udp_w_state, udp_w_seen' = udp_w_seen,
    udp_lost_wakeup' = udp_lost_wakeup,
  }

  // Park exit arms the FD filter (`ab_armed' = true`) and checks `ab_gen == ab_seen`
  action step_bidir_park = {
    val park_ok = (ab_gen == ab_seen)
    val lost = park_ok and ab_data_avail
    all {
      not(ab_parked),
      ab_skip,
      ab_armed' = true,
      ab_parked' = park_ok,
      ab_skip' = if (park_ok) true else false,
      bidir_lost_wakeup' = (bidir_lost_wakeup or lost),
      ab_seen' = ab_seen, ab_ready' = ab_ready,
      ab_gen' = ab_gen, ab_data_avail' = ab_data_avail,
      bidir_spurious_unblock' = bidir_spurious_unblock,
      rx_bytes' = rx_bytes, rx_eof' = rx_eof,
      rx_ready' = rx_ready, rx_gen' = rx_gen, rx_avail' = rx_avail,
      rx_w_state' = rx_w_state, rx_w_seen' = rx_w_seen,
      rx_w_want' = rx_w_want, rx_w_tot' = rx_w_tot,
      rx_lost_wakeup' = rx_lost_wakeup, rx_missed_eof' = rx_missed_eof,
      udp_q_normal' = udp_q_normal, udp_q_zero' = udp_q_zero,
      udp_r_ready' = udp_r_ready, udp_r_gen' = udp_r_gen,
      udp_w_state' = udp_w_state, udp_w_seen' = udp_w_seen,
      udp_lost_wakeup' = udp_lost_wakeup,
    }
  }

  action step = any {
    step_rx_arrive_bytes,
    step_rx_arrive_eof,
    step_rx_peek,
    step_rx_read_step,
    step_rx_park,
    step_udp_arrive,
    step_udp_peek,
    step_udp_recvfrom,
    step_udp_clear,
    step_udp_park,
    step_bidir_eagain,
    step_bidir_reactor_ready,
    step_bidir_recheck,
    step_bidir_consume,
    step_bidir_park,
  }

  // ==========================================================================
  // Safety Invariants
  // ==========================================================================
  val inv_rx_zero_lost_wakeup = not(rx_lost_wakeup)
  val inv_rx_zero_missed_eof = not(rx_missed_eof)
  val inv_rx_bytes_or_eof_implies_ready =
    (rx_bytes > 0 or rx_eof) implies (rx_ready == 1)
  val inv_rx_no_stranded_parked =
    (rx_w_state == 3) implies (rx_bytes == 0 and not(rx_eof))

  val inv_udp_zero_lost_wakeup = not(udp_lost_wakeup)
  val inv_udp_queued_implies_ready =
    (udp_q_normal + udp_q_zero > 0) implies (udp_r_ready == 1)
  val inv_udp_no_stranded_parked =
    (udp_w_state == 4) implies (udp_q_normal + udp_q_zero == 0)

  val inv_bidir_no_spurious_unblock = not(bidir_spurious_unblock)
  val inv_bidir_zero_lost_wakeup = not(bidir_lost_wakeup)
  val inv_bidir_no_stranded_parked = ab_parked implies not(ab_data_avail)

  val inv_all = and {
    inv_rx_zero_lost_wakeup,
    inv_rx_zero_missed_eof,
    inv_rx_bytes_or_eof_implies_ready,
    inv_rx_no_stranded_parked,
    inv_udp_zero_lost_wakeup,
    inv_udp_queued_implies_ready,
    inv_udp_no_stranded_parked,
    inv_bidir_no_spurious_unblock,
    inv_bidir_zero_lost_wakeup,
    inv_bidir_no_stranded_parked,
  }
}
