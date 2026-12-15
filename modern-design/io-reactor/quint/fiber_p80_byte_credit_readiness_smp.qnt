// -*- mode: Bluespec; -*-
// Program P80 (Stage M128 / Phase C181):
// Exact kqueue kev.data Byte-Credit Readiness & Epoch-Guarded Zero-EAGAIN Skip
//
// Models 1-to-1 the packed 64-bit r_state ([63:32]=avail | [31:2]=gen | [1]=ready | [0]=has_waiter),
// fd_flags (byte_stream, eof_seen), XNU/BSD kqueue EV_CLEAR re-triggering on non-empty buffer &
// EV_EOF delivery, concurrent readers (peek_ready_acq -> read -> consume_read / clear_ready_at),
// Dekker waiter publication (publish_waiter_and_gen), and disarm/FD-reuse reset.

module fiber_p80_byte_credit_readiness_smp {
  pure val UNKNOWN: int = -1
  pure val MAX_BYTES: int = 12

  // Kernel socket/pipe buffer & kqueue EV_CLEAR knote state
  var kern_bytes: int
  var kern_eof: bool
  var kn_active: bool

  // C-slab fiber_io_fd_state_t
  var armed: bool
  var byte_stream: bool
  var eof_seen: bool
  var r_gen: int
  var r_ready: bool
  var r_has_waiter: bool
  var r_avail: int      // UNKNOWN (-1), 0, or >0 exact byte credits from kev.data

  // Reader state machine: 0=IDLE, 1=PEEKED_READY(reading), 2=SKIPPED_OR_EAGAIN(parking), 3=PARKED
  var r_phase: int
  var r_seen_gen: int
  var slot_waiter: bool
  var woken: bool
  var bad_event: bool

  action init = all {
    kern_bytes' = 0,
    kern_eof' = false,
    kn_active' = false,
    armed' = true,
    byte_stream' = true,
    eof_seen' = false,
    r_gen' = 0,
    r_ready' = true,
    r_has_waiter' = false,
    r_avail' = UNKNOWN,
    r_phase' = 0,
    r_seen_gen' = 0,
    slot_waiter' = false,
    woken' = false,
    bad_event' = false,
  }

  // Re-initialize as a non-byte-stream FD (UDP/listener/generic)
  action init_non_stream = all {
    r_phase == 0,
    not(slot_waiter),
    kern_bytes' = 0,
    kern_eof' = false,
    kn_active' = false,
    armed' = true,
    byte_stream' = false,
    eof_seen' = false,
    r_gen' = r_gen + 1,
    r_ready' = true,
    r_has_waiter' = false,
    r_avail' = UNKNOWN,
    r_phase' = 0,
    r_seen_gen' = 0,
    slot_waiter' = false,
    woken' = false,
    bad_event' = bad_event,
  }

  // Peer writes chunk of 1..3 bytes into kernel buffer; under EV_CLEAR, always activates knote
  action peer_write(sz: int): bool = all {
    armed,
    not(kern_eof),
    sz >= 1,
    sz <= 3,
    kern_bytes + sz <= MAX_BYTES,
    kern_bytes' = kern_bytes + sz,
    kn_active' = true,
    kern_eof' = kern_eof,
    armed' = armed,
    byte_stream' = byte_stream,
    eof_seen' = eof_seen,
    r_gen' = r_gen,
    r_ready' = r_ready,
    r_has_waiter' = r_has_waiter,
    r_avail' = r_avail,
    r_phase' = r_phase,
    r_seen_gen' = r_seen_gen,
    slot_waiter' = slot_waiter,
    woken' = woken,
    bad_event' = bad_event,
  }

  // Peer closes / shuts down write half: sets kern_eof and activates EV_EOF knote
  action peer_close_eof = all {
    armed,
    not(kern_eof),
    kern_eof' = true,
    kn_active' = true,
    kern_bytes' = kern_bytes,
    armed' = armed,
    byte_stream' = byte_stream,
    eof_seen' = eof_seen,
    r_gen' = r_gen,
    r_ready' = r_ready,
    r_has_waiter' = r_has_waiter,
    r_avail' = r_avail,
    r_phase' = r_phase,
    r_seen_gen' = r_seen_gen,
    slot_waiter' = slot_waiter,
    woken' = woken,
    bad_event' = bad_event,
  }

  // Kernel kqueue harvest (fiber_io_harvest_once):
  // Only fires when kn_active and (kern_bytes > 0 or kern_eof); EV_CLEAR clears kn_active.
  // If kern_bytes == 0 and not kern_eof, filt_soread drops kn_active without emitting event.
  action kqueue_harvest = all {
    armed,
    kn_active,
    if (kern_bytes == 0 and not(kern_eof)) all {
      kn_active' = false,
      kern_bytes' = kern_bytes,
      kern_eof' = kern_eof,
      armed' = armed,
      byte_stream' = byte_stream,
      eof_seen' = eof_seen,
      r_gen' = r_gen,
      r_ready' = r_ready,
      r_has_waiter' = r_has_waiter,
      r_avail' = r_avail,
      r_phase' = r_phase,
      r_seen_gen' = r_seen_gen,
      slot_waiter' = slot_waiter,
      woken' = woken,
      bad_event' = bad_event,
    } else {
      val next_eof_seen = eof_seen or kern_eof
      val new_avail = if (next_eof_seen or not(byte_stream) or kern_bytes <= 0) UNKNOWN else kern_bytes
      val had_waiter = r_has_waiter
      all {
        kn_active' = false,
        eof_seen' = next_eof_seen,
        r_gen' = r_gen + 1,
        r_ready' = true,
        r_has_waiter' = false,
        r_avail' = new_avail,
        slot_waiter' = if (had_waiter) false else slot_waiter,
        woken' = if (had_waiter and slot_waiter) true else woken,
        r_phase' = if (had_waiter and slot_waiter and r_phase == 3) 0 else r_phase,
        kern_bytes' = kern_bytes,
        kern_eof' = kern_eof,
        armed' = armed,
        byte_stream' = byte_stream,
        r_seen_gen' = r_seen_gen,
        bad_event' = bad_event,
      }
    }
  }

  // Reader Step 1: fiber_io_st_peek_ready_acq
  action reader_peek = all {
    armed,
    r_phase == 0,
    r_seen_gen' = r_gen,
    r_phase' = if (r_ready) 1 else 2,
    woken' = false,
    kern_bytes' = kern_bytes,
    kern_eof' = kern_eof,
    kn_active' = kn_active,
    armed' = armed,
    byte_stream' = byte_stream,
    eof_seen' = eof_seen,
    r_gen' = r_gen,
    r_ready' = r_ready,
    r_has_waiter' = r_has_waiter,
    r_avail' = r_avail,
    slot_waiter' = slot_waiter,
    bad_event' = bad_event,
  }

  // Reader Step 2a: read(fd, req) succeeds with n bytes (1..min(req, kern_bytes)) -> consume_read
  action reader_read_ok(req: int): bool = all {
    armed,
    r_phase == 1,
    req >= 1,
    req <= 4,
    kern_bytes > 0,
    val n = if (req <= kern_bytes) req else kern_bytes
    val same_gen = (r_gen == r_seen_gen)
    val can_dec = (same_gen and r_avail != UNKNOWN and r_avail > 0)
    val exhausted = (can_dec and n >= r_avail)
    all {
      kern_bytes' = kern_bytes - n,
      r_avail' = if (exhausted) 0 else (if (can_dec) r_avail - n else r_avail),
      r_ready' = if (exhausted) false else r_ready,
      r_phase' = 0,
      kern_eof' = kern_eof,
      kn_active' = kn_active,
      armed' = armed,
      byte_stream' = byte_stream,
      eof_seen' = eof_seen,
      r_gen' = r_gen,
      r_has_waiter' = r_has_waiter,
      r_seen_gen' = r_seen_gen,
      slot_waiter' = slot_waiter,
      woken' = woken,
      bad_event' = bad_event,
    }
  }

  // Reader Step 2b: read(fd) observes clean EOF (kern_bytes == 0 and kern_eof)
  action reader_read_eof = all {
    armed,
    r_phase == 1,
    kern_bytes == 0,
    kern_eof,
    r_phase' = 0,
    kern_bytes' = kern_bytes,
    kern_eof' = kern_eof,
    kn_active' = kn_active,
    armed' = armed,
    byte_stream' = byte_stream,
    eof_seen' = eof_seen,
    r_gen' = r_gen,
    r_ready' = r_ready,
    r_has_waiter' = r_has_waiter,
    r_avail' = r_avail,
    r_seen_gen' = r_seen_gen,
    slot_waiter' = slot_waiter,
    woken' = woken,
    bad_event' = bad_event,
  }

  // Reader Step 2c: read(fd) returns EAGAIN (kern_bytes == 0 and not kern_eof) -> clear_ready_at
  action reader_read_eagain = all {
    armed,
    r_phase == 1,
    kern_bytes == 0,
    not(kern_eof),
    val same_gen = (r_gen == r_seen_gen)
    all {
      r_ready' = if (same_gen) false else r_ready,
      r_avail' = if (same_gen) 0 else r_avail,
      r_phase' = 2,
      kern_bytes' = kern_bytes,
      kern_eof' = kern_eof,
      kn_active' = kn_active,
      armed' = armed,
      byte_stream' = byte_stream,
      eof_seen' = eof_seen,
      r_gen' = r_gen,
      r_has_waiter' = r_has_waiter,
      r_seen_gen' = r_seen_gen,
      slot_waiter' = slot_waiter,
      woken' = woken,
      bad_event' = bad_event,
    }
  }

  // Reader Step 3: Dekker park (fiber_io_try_park_fast_inline):
  // publishes slot_waiter + r_has_waiter (SEQ_CST) and checks r_gen == r_seen_gen.
  // If r_gen != r_seen_gen, rolls back and retries cleanly; else parks (phase 3).
  action reader_dekker_park = all {
    armed,
    r_phase == 2,
    if (r_gen == r_seen_gen) all {
      slot_waiter' = true,
      r_has_waiter' = true,
      r_phase' = 3,
      kern_bytes' = kern_bytes,
      kern_eof' = kern_eof,
      kn_active' = kn_active,
      armed' = armed,
      byte_stream' = byte_stream,
      eof_seen' = eof_seen,
      r_gen' = r_gen,
      r_ready' = r_ready,
      r_avail' = r_avail,
      r_seen_gen' = r_seen_gen,
      woken' = woken,
      bad_event' = bad_event,
    } else all {
      // Epoch advanced: rollback & retry immediately
      slot_waiter' = false,
      r_phase' = 0,
      kern_bytes' = kern_bytes,
      kern_eof' = kern_eof,
      kn_active' = kn_active,
      armed' = armed,
      byte_stream' = byte_stream,
      eof_seen' = eof_seen,
      r_gen' = r_gen,
      r_ready' = r_ready,
      r_has_waiter' = r_has_waiter,
      r_avail' = r_avail,
      r_seen_gen' = r_seen_gen,
      woken' = woken,
      bad_event' = bad_event,
    }
  }

  // Close & disarm + FD recycle: clears fd_flags, restores avail=UNKNOWN, ready=true, wakes waiter
  action close_and_recycle(next_stream: bool): bool = all {
    armed,
    kern_bytes' = 0,
    kern_eof' = false,
    kn_active' = false,
    armed' = true,
    byte_stream' = next_stream,
    eof_seen' = false,
    r_gen' = r_gen + 1,
    r_ready' = true,
    r_has_waiter' = false,
    r_avail' = UNKNOWN,
    r_phase' = 0,
    r_seen_gen' = 0,
    slot_waiter' = false,
    woken' = false,
    bad_event' = bad_event,
  }

  action step = any {
    nondet sz = oneOf(Set(1, 2, 3))
    peer_write(sz),
    peer_close_eof,
    kqueue_harvest,
    reader_peek,
    nondet req = oneOf(Set(1, 2, 3, 4))
    reader_read_ok(req),
    reader_read_eof,
    reader_read_eagain,
    reader_dekker_park,
    init_non_stream,
    nondet ns = oneOf(Set(true, false))
    close_and_recycle(ns),
  }

  // Fundamental soundness invariant #1:
  // Whenever r_ready == false (causing zero-EAGAIN read skip), if data or EOF exists in the
  // kernel, an active EV_CLEAR knote MUST be pending to bump r_gen and wake any parker.
  val inv_skip_soundness: bool =
    (not(r_ready) and (kern_bytes > 0 or kern_eof)) implies kn_active

  // Fundamental soundness invariant #2 (Zero Lost Wakeup):
  // Whenever a reader is parked (r_phase == 3) and data or EOF exists in the kernel,
  // either kn_active is true (kqueue will wake it) or r_gen already advanced past r_seen_gen.
  val inv_no_lost_wakeup: bool =
    (r_phase == 3 and (kern_bytes > 0 or kern_eof)) implies (kn_active or r_gen != r_seen_gen or woken)

  // Invariant #3: Once EV_EOF is observed, credit is sticky UNKNOWN and r_ready stays true
  // (never suppresses EOF detection).
  val inv_eof_sticky_unknown: bool =
    eof_seen implies (r_avail == UNKNOWN and r_ready)

  // Invariant #4: Non-byte-stream FDs (UDP/listeners/generic) never install finite byte credits
  // (only EAGAIN may set r_avail == 0; otherwise r_avail == UNKNOWN).
  val inv_non_stream_no_credit: bool =
    not(byte_stream) implies (r_avail == UNKNOWN or (r_avail == 0 and not(r_ready)))

  // Invariant #5: Exact credit conservation — whenever r_avail > 0 and no pending knote exists,
  // r_avail >= kern_bytes (credit never under-estimates unread kernel bytes when kn_active == false!).
  val inv_credit_upper_bound: bool =
    (r_avail > 0 and not(kn_active)) implies (r_avail >= kern_bytes and not(kern_eof))

  val inv_all: bool = all {
    not(bad_event),
    inv_skip_soundness,
    inv_no_lost_wakeup,
    inv_eof_sticky_unknown,
    inv_non_stream_no_credit,
    inv_credit_upper_bound,
  }
}
