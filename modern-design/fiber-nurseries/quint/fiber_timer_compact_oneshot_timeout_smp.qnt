// Stage M34 (Phase C87) — Amortized Lock-Free Timer Wheel Compaction,
// Dekker Lock-Free Timed fiber-oneshot-recv-timeout!, & fiber-timeout / fiber-promise Parity
module fiber_timer_compact_oneshot_timeout_smp {
  // ---- A. Timer Wheel Compaction Model ----
  // 3 timer slots: state in {0=EMPTY_SLOT, 1=ACTIVE, 2=CANCELLED, 3=FIRED}
  // Using small explicit fields for fast exhaustive & randomized exploration.
  var tw_s0: int
  var tw_s1: int
  var tw_s2: int
  var tw_fires0: int
  var tw_fires1: int
  var tw_fires2: int
  var tw_live_expected: int
  var tw_compacted: bool

  // ---- B. Dekker Lock-Free Timed fiber-oneshot Model ----
  // os_st: 0=EMPTY, 1=SENDING, 2=SENT, 3=PARKING, 4=WAITING,
  //        5=HANDOFF_VAL, 6=CLOSED, 7=HANDOFF_CLOSED, 8=UNPARKING
  var os_st: int
  var os_val: int
  var os_fk_present: bool
  // Parker PC: 0=INIT, 1=TIMER_ARMED, 2=PARKING_3, 3=PUBLISHED_4, 4=SWITCHED_WAITING, 5=DONE_VAL, 6=DONE_EOF, 7=DONE_TO
  var park_pc: int
  // Timer PC: 0=IDLE, 1=SET_TSTATE1, 2=DONE
  var tmr_pc: int
  var tstate: int        // 0=ARMED, 1=FIRED, 2=CANCELLED
  var wake_count: int    // total wakes delivered to parked fk (must be <= 1)
  var wake_kind: int     // 0=NONE, 1=VAL, 2=EOF, 3=TIMEOUT
  var sender_done: bool
  var sender_won: bool

  // ---- C. fiber-timeout & fiber-promise Model ----
  // prom_st: 0=PENDING, 1=WRITING, 2=OK, 3=ERR
  var prom_st: int
  var prom_val: int
  var prom_try_ok: bool

  action init = all {
    tw_s0' = 1, tw_s1' = 1, tw_s2' = 1,
    tw_fires0' = 0, tw_fires1' = 0, tw_fires2' = 0,
    tw_live_expected' = 3, tw_compacted' = false,

    os_st' = 0, os_val' = 0, os_fk_present' = false,
    park_pc' = 0, tmr_pc' = 0, tstate' = 0,
    wake_count' = 0, wake_kind' = 0,
    sender_done' = false, sender_won' = false,

    prom_st' = 0, prom_val' = 0, prom_try_ok' = true,
  }

  // ---- Timer wheel actions ----
  action tw_cancel0 = all {
    tw_s0 == 1,
    tw_s0' = 2,
    tw_live_expected' = tw_live_expected - 1,
    tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_compacted' = tw_compacted,
    os_st' = os_st, os_val' = os_val, os_fk_present' = os_fk_present,
    park_pc' = park_pc, tmr_pc' = tmr_pc, tstate' = tstate,
    wake_count' = wake_count, wake_kind' = wake_kind,
    sender_done' = sender_done, sender_won' = sender_won,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  action tw_fire0 = all {
    tw_s0 == 1,
    tw_s0' = 3,
    tw_fires0' = tw_fires0 + 1,
    tw_live_expected' = tw_live_expected - 1,
    tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_compacted' = tw_compacted,
    os_st' = os_st, os_val' = os_val, os_fk_present' = os_fk_present,
    park_pc' = park_pc, tmr_pc' = tmr_pc, tstate' = tstate,
    wake_count' = wake_count, wake_kind' = wake_kind,
    sender_done' = sender_done, sender_won' = sender_won,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  action tw_cancel1 = all {
    tw_s1 == 1,
    tw_s1' = 2,
    tw_live_expected' = tw_live_expected - 1,
    tw_s0' = tw_s0, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_compacted' = tw_compacted,
    os_st' = os_st, os_val' = os_val, os_fk_present' = os_fk_present,
    park_pc' = park_pc, tmr_pc' = tmr_pc, tstate' = tstate,
    wake_count' = wake_count, wake_kind' = wake_kind,
    sender_done' = sender_done, sender_won' = sender_won,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  action tw_compact = all {
    // Drops cancelled(2)/fired(3) entries -> 0, preserves all ACTIVE(1) entries!
    tw_s0' = if (tw_s0 == 1) 1 else 0,
    tw_s1' = if (tw_s1 == 1) 1 else 0,
    tw_s2' = if (tw_s2 == 1) 1 else 0,
    tw_compacted' = true,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_live_expected' = tw_live_expected,
    os_st' = os_st, os_val' = os_val, os_fk_present' = os_fk_present,
    park_pc' = park_pc, tmr_pc' = tmr_pc, tstate' = tstate,
    wake_count' = wake_count, wake_kind' = wake_kind,
    sender_done' = sender_done, sender_won' = sender_won,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  // ---- Dekker Lock-Free Timed Oneshot actions ----
  action park_arm_timer = all {
    park_pc == 0,
    park_pc' = 1,
    tstate' = 0,
    tw_s0' = tw_s0, tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_live_expected' = tw_live_expected, tw_compacted' = tw_compacted,
    os_st' = os_st, os_val' = os_val, os_fk_present' = os_fk_present,
    tmr_pc' = tmr_pc, wake_count' = wake_count, wake_kind' = wake_kind,
    sender_done' = sender_done, sender_won' = sender_won,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  // Parker attempts CAS(0->3) or observes already SENT(2)/CLOSED(6)
  action park_try_enter = all {
    park_pc == 1,
    os_st != 1, os_st != 8,
    if (os_st == 0) all {
      os_st' = 3,
      os_fk_present' = true,
      park_pc' = 2,
    } else if (os_st == 2) all {
      os_st' = os_st,
      os_fk_present' = os_fk_present,
      park_pc' = 5,
    } else all {
      os_st' = os_st,
      os_fk_present' = os_fk_present,
      park_pc' = 6,
    },
    tw_s0' = tw_s0, tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_live_expected' = tw_live_expected, tw_compacted' = tw_compacted,
    os_val' = os_val, tmr_pc' = tmr_pc, tstate' = tstate,
    wake_count' = wake_count, wake_kind' = wake_kind,
    sender_done' = sender_done, sender_won' = sender_won,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  // Parker publishes WAITING(4)
  action park_publish4 = all {
    park_pc == 2,
    os_st == 3,
    os_st' = 4,
    park_pc' = 3,
    tw_s0' = tw_s0, tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_live_expected' = tw_live_expected, tw_compacted' = tw_compacted,
    os_val' = os_val, os_fk_present' = os_fk_present,
    tmr_pc' = tmr_pc, tstate' = tstate,
    wake_count' = wake_count, wake_kind' = wake_kind,
    sender_done' = sender_done, sender_won' = sender_won,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  // Parker Dekker re-check of tstate after publishing 4
  action park_dekker_check = all {
    park_pc == 3,
    if (tstate == 0) all {
      // Timer not fired yet -> switch to next fiber cleanly
      park_pc' = 4,
      os_st' = os_st, os_fk_present' = os_fk_present,
      wake_count' = wake_count, wake_kind' = wake_kind,
    } else if (os_st == 4) all {
      // Timer already set tstate=1; parker wins CAS(4->8->0) directly!
      os_st' = 0,
      os_fk_present' = false,
      park_pc' = 7,
      wake_count' = wake_count + 1,
      wake_kind' = 3,
    } else all {
      // Someone else (sender/closer/timer) already claimed 4 -> wait for their wake
      park_pc' = 4,
      os_st' = os_st, os_fk_present' = os_fk_present,
      wake_count' = wake_count, wake_kind' = wake_kind,
    },
    tw_s0' = tw_s0, tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_live_expected' = tw_live_expected, tw_compacted' = tw_compacted,
    os_val' = os_val, tmr_pc' = tmr_pc, tstate' = tstate,
    sender_done' = sender_done, sender_won' = sender_won,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  // Timer step 1: sets tstate = 1 (seq_cst) once armed
  action tmr_set_fired = all {
    park_pc >= 1,
    tmr_pc == 0,
    tstate == 0,
    tstate' = 1,
    tmr_pc' = 1,
    tw_s0' = tw_s0, tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_live_expected' = tw_live_expected, tw_compacted' = tw_compacted,
    os_st' = os_st, os_val' = os_val, os_fk_present' = os_fk_present,
    park_pc' = park_pc, wake_count' = wake_count, wake_kind' = wake_kind,
    sender_done' = sender_done, sender_won' = sender_won,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  // Timer step 2: spins past 3, tries CAS(4->8->0) to wake fk with TIMEOUT
  action tmr_try_unpark = all {
    tmr_pc == 1,
    os_st != 3,
    tmr_pc' = 2,
    if (os_st == 4 and os_fk_present) all {
      os_st' = 0,
      os_fk_present' = false,
      wake_count' = wake_count + 1,
      wake_kind' = 3,
    } else all {
      os_st' = os_st,
      os_fk_present' = os_fk_present,
      wake_count' = wake_count,
      wake_kind' = wake_kind,
    },
    tw_s0' = tw_s0, tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_live_expected' = tw_live_expected, tw_compacted' = tw_compacted,
    os_val' = os_val, park_pc' = park_pc, tstate' = tstate,
    sender_done' = sender_done, sender_won' = sender_won,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  // Concurrent sender: 0->2 (fast) or 4->5 (direct handoff)
  action sender_send = all {
    not(sender_done),
    os_st != 3, os_st != 8,
    sender_done' = true,
    if (os_st == 0) all {
      os_st' = 2,
      os_val' = 42,
      os_fk_present' = os_fk_present,
      sender_won' = true,
      wake_count' = wake_count,
      wake_kind' = wake_kind,
    } else if (os_st == 4) all {
      os_st' = 5,
      os_val' = 42,
      os_fk_present' = false,
      sender_won' = true,
      wake_count' = wake_count + 1,
      wake_kind' = 1,
    } else all {
      os_st' = os_st,
      os_val' = os_val,
      os_fk_present' = os_fk_present,
      sender_won' = false,
      wake_count' = wake_count,
      wake_kind' = wake_kind,
    },
    tw_s0' = tw_s0, tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_live_expected' = tw_live_expected, tw_compacted' = tw_compacted,
    park_pc' = park_pc, tmr_pc' = tmr_pc, tstate' = tstate,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  // Parked receiver resumes when woken
  action park_resume_from_wake = all {
    park_pc == 4,
    wake_count == 1,
    park_pc' = if (wake_kind == 1) 5 else if (wake_kind == 2) 6 else 7,
    tw_s0' = tw_s0, tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_live_expected' = tw_live_expected, tw_compacted' = tw_compacted,
    os_st' = os_st, os_val' = os_val, os_fk_present' = os_fk_present,
    tmr_pc' = tmr_pc, tstate' = tstate,
    wake_count' = wake_count, wake_kind' = wake_kind,
    sender_done' = sender_done, sender_won' = sender_won,
    prom_st' = prom_st, prom_val' = prom_val, prom_try_ok' = prom_try_ok,
  }

  // ---- Promise deliver & wait-free try-await ----
  action prom_deliver = all {
    prom_st == 0,
    prom_val' = 99,
    prom_st' = 2,
    prom_try_ok' = prom_try_ok,
    tw_s0' = tw_s0, tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_live_expected' = tw_live_expected, tw_compacted' = tw_compacted,
    os_st' = os_st, os_val' = os_val, os_fk_present' = os_fk_present,
    park_pc' = park_pc, tmr_pc' = tmr_pc, tstate' = tstate,
    wake_count' = wake_count, wake_kind' = wake_kind,
    sender_done' = sender_done, sender_won' = sender_won,
  }

  action prom_try_await = all {
    prom_try_ok' = (prom_try_ok and (if (prom_st == 2) prom_val == 99 else true)),
    prom_st' = prom_st, prom_val' = prom_val,
    tw_s0' = tw_s0, tw_s1' = tw_s1, tw_s2' = tw_s2,
    tw_fires0' = tw_fires0, tw_fires1' = tw_fires1, tw_fires2' = tw_fires2,
    tw_live_expected' = tw_live_expected, tw_compacted' = tw_compacted,
    os_st' = os_st, os_val' = os_val, os_fk_present' = os_fk_present,
    park_pc' = park_pc, tmr_pc' = tmr_pc, tstate' = tstate,
    wake_count' = wake_count, wake_kind' = wake_kind,
    sender_done' = sender_done, sender_won' = sender_won,
  }

  action step = any {
    tw_cancel0, tw_fire0, tw_cancel1, tw_compact,
    park_arm_timer, park_try_enter, park_publish4, park_dekker_check,
    tmr_set_fired, tmr_try_unpark, sender_send, park_resume_from_wake,
    prom_deliver, prom_try_await,
  }

  // ---- Safety Invariants ----
  val inv_timer_at_most_once =
    tw_fires0 <= 1 and tw_fires1 <= 1 and tw_fires2 <= 1

  val inv_timer_compact_preserves_live =
    ((if (tw_s0 == 1) 1 else 0) + (if (tw_s1 == 1) 1 else 0) + (if (tw_s2 == 1) 1 else 0)) == tw_live_expected

  val inv_oneshot_no_double_wake =
    wake_count <= 1

  // Dekker liveness-safety: impossible for parker to be stuck in SWITCHED_WAITING(4)
  // after timer completed (tmr_pc == 2) with wake_count == 0!
  val inv_oneshot_no_lost_timeout =
    not(park_pc == 4 and tmr_pc == 2 and wake_count == 0)

  // If receiver finished with DONE_VAL(5), sender MUST have delivered val=42
  val inv_oneshot_val_sound =
    (park_pc == 5) implies (sender_won and os_val == 42)

  // Wait-free promise try-await never observes torn/uninitialized payload
  val inv_promise_try_await_sound =
    prom_try_ok

  val inv_all =
    inv_timer_at_most_once and
    inv_timer_compact_preserves_live and
    inv_oneshot_no_double_wake and
    inv_oneshot_no_lost_timeout and
    inv_oneshot_val_sound and
    inv_promise_try_await_sound

  // ---- Deterministic Scenarios ----
  run test_timer_cancel_and_compact =
    init.then(tw_cancel0).then(tw_cancel1).then(tw_compact)
      .expect(tw_s0 == 0 and tw_s1 == 0 and tw_s2 == 1 and inv_all)

  run test_oneshot_early_timer_caught_by_dekker =
    init.then(park_arm_timer).then(tmr_set_fired).then(tmr_try_unpark)
      .then(park_try_enter).then(park_publish4).then(park_dekker_check)
      .expect(park_pc == 7 and os_st == 0 and wake_count == 1 and inv_all)

  run test_oneshot_normal_timer_unpark_then_reuse_send =
    init.then(park_arm_timer).then(park_try_enter).then(park_publish4)
      .then(park_dekker_check).then(tmr_set_fired).then(tmr_try_unpark)
      .then(park_resume_from_wake).then(sender_send)
      .expect(park_pc == 7 and os_st == 2 and os_val == 42 and wake_count == 1 and inv_all)

  run test_oneshot_send_races_timer_single_wake =
    init.then(park_arm_timer).then(park_try_enter).then(park_publish4)
      .then(park_dekker_check).then(sender_send).then(tmr_set_fired)
      .then(tmr_try_unpark).then(park_resume_from_wake)
      .expect(park_pc == 5 and wake_count == 1 and os_val == 42 and inv_all)

  run test_promise_try_await_before_and_after_deliver =
    init.then(prom_try_await).then(prom_deliver).then(prom_try_await)
      .expect(prom_st == 2 and prom_val == 99 and inv_all)
}
