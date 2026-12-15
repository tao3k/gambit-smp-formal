// -*- mode: quint -*-
// File: "fiber_p41_watch_dekker_unbounded_ldadd_pool_smp.qnt"
// Formal SMP state-machine model for Program P41 (Stage M89 / Phase C142):
//   1. fiber-watch zero-convoy Dekker waiter queue (sharing sel-lock/sel-cnt),
//      exact sel-cnt == |sel-rx| + |wait-q| conservation, and close-drain safety.
//   2. fiber-unbounded-channel wait-free ldaddal (+4) admission with closed-bit
//      rollback and exact len / premature-EOF invariants.
//   3. fiber-pool lock-free packed (pending << 1) | closed admission & close drain.

module fiber_p41_watch_dekker_unbounded_ldadd_pool_smp {

  // =========================================================================
  // 1. fiber-watch Dekker Waiter Queue & Close-Drain Protocol
  // =========================================================================
  var w_ver: int            // published version (monotone >= 0)
  var w_snap_ver: int       // snapshot pair car (published before w_ver)
  var w_closed: bool        // closed bit
  var w_sel_rx: int         // parked select entries count
  var w_wait_q: int         // parked fiber waiters count
  var w_sel_cnt: int        // Dekker atomic count == w_sel_rx + w_wait_q
  var sub_seen: int         // subscriber last seen version
  var sub_parked: bool      // subscriber currently parked in w_wait_q
  var sub_eof: bool         // subscriber observed EOF
  var w_lost_wake: bool     // error latch: parked while unseen update & missed wake

  // =========================================================================
  // 2. fiber-unbounded-channel ldaddal (+4) Admission & Rollback
  // =========================================================================
  var uch_len: int          // packed len (bits 2..)
  var uch_closed: bool      // packed closed (bit 0)
  var uch_queued: int       // items physically in lf-queue
  var uch_inflight: int     // admitted sends not yet enqueued
  var uch_rolling_back: int // sends that ldadd'd after close, pending sub(-4)
  var uch_eof_returned: bool
  var uch_admitted_after_close: bool

  // =========================================================================
  // 3. fiber-pool Packed (pending << 1) | closed Admission & Close Drain
  // =========================================================================
  var pool_pending: int     // packed pending (bits 1..)
  var pool_closed: bool     // packed closed (bit 0)
  var pool_qch_closed: bool // underlying channel closed after pending == 0
  var pool_inflight: int    // admitted submitters currently sending to qch
  var pool_rollback: int    // submitters that ldadd'd after close, pending sub(-2)
  var pool_send_after_qch_close: bool

  action init = all {
    w_ver' = 0,
    w_snap_ver' = 0,
    w_closed' = false,
    w_sel_rx' = 0,
    w_wait_q' = 0,
    w_sel_cnt' = 0,
    sub_seen' = 0,
    sub_parked' = false,
    sub_eof' = false,
    w_lost_wake' = false,

    uch_len' = 0,
    uch_closed' = false,
    uch_queued' = 0,
    uch_inflight' = 0,
    uch_rolling_back' = 0,
    uch_eof_returned' = false,
    uch_admitted_after_close' = false,

    pool_pending' = 0,
    pool_closed' = false,
    pool_qch_closed' = false,
    pool_inflight' = 0,
    pool_rollback' = 0,
    pool_send_after_qch_close' = false,
  }

  // --- Watch actions ---
  action watch_send = all {
    not(w_closed),
    w_ver < 6,
    val nv = w_ver + 1
    all {
      w_snap_ver' = nv,
      w_ver' = nv,
      w_closed' = w_closed,
      // Dekker: after seq_cst store + fence, check w_sel_cnt > 0 -> wake all
      w_sel_rx' = if (w_sel_cnt > 0) 0 else w_sel_rx,
      w_wait_q' = if (w_sel_cnt > 0) 0 else w_wait_q,
      w_sel_cnt' = if (w_sel_cnt > 0) 0 else w_sel_cnt,
      sub_parked' = if (w_sel_cnt > 0) false else sub_parked,
      sub_seen' = sub_seen,
      sub_eof' = sub_eof,
      w_lost_wake' = w_lost_wake,
      uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
      uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
      uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
      pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
      pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
      pool_send_after_qch_close' = pool_send_after_qch_close,
    }
  }

  action watch_close = all {
    not(w_closed),
    w_closed' = true,
    w_ver' = w_ver,
    w_snap_ver' = w_snap_ver,
    w_sel_rx' = if (w_sel_cnt > 0) 0 else w_sel_rx,
    w_wait_q' = if (w_sel_cnt > 0) 0 else w_wait_q,
    w_sel_cnt' = if (w_sel_cnt > 0) 0 else w_sel_cnt,
    sub_parked' = if (w_sel_cnt > 0) false else sub_parked,
    sub_seen' = sub_seen,
    sub_eof' = sub_eof,
    w_lost_wake' = w_lost_wake,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
    uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
    pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
  }

  action watch_sub_step = all {
    not(sub_parked),
    not(sub_eof),
    // Wait-free fast path or Dekker park
    if (w_snap_ver > sub_seen) all {
      sub_seen' = w_snap_ver,
      sub_parked' = false,
      sub_eof' = false,
      w_wait_q' = w_wait_q,
      w_sel_cnt' = w_sel_cnt,
      w_lost_wake' = w_lost_wake,
    } else if (w_closed) all {
      // Re-read snap after observing closed
      sub_seen' = if (w_snap_ver > sub_seen) w_snap_ver else sub_seen,
      sub_eof' = (w_snap_ver <= sub_seen),
      sub_parked' = false,
      w_wait_q' = w_wait_q,
      w_sel_cnt' = w_sel_cnt,
      w_lost_wake' = w_lost_wake,
    } else all {
      // Dekker park under sel-lock: pre-inc sel_cnt, fence, re-check w_ver & w_closed
      sub_seen' = sub_seen,
      sub_eof' = false,
      sub_parked' = true,
      w_wait_q' = w_wait_q + 1,
      w_sel_cnt' = w_sel_cnt + 1,
      w_lost_wake' = (w_ver > sub_seen or w_closed),
    },
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed, w_sel_rx' = w_sel_rx,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
    uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
    pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
  }

  action watch_sub_timeout_unlink = all {
    sub_parked,
    w_wait_q > 0,
    sub_parked' = false,
    w_wait_q' = w_wait_q - 1,
    w_sel_cnt' = w_sel_cnt - 1,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed, w_sel_rx' = w_sel_rx,
    sub_seen' = sub_seen, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
    uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
    pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
  }

  action watch_sel_register = all {
    w_sel_rx < 2,
    w_sel_rx' = w_sel_rx + 1,
    w_sel_cnt' = w_sel_cnt + 1,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_wait_q' = w_wait_q, sub_seen' = sub_seen, sub_parked' = sub_parked,
    sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
    uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
    pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
  }

  action watch_sel_unregister = all {
    w_sel_rx > 0,
    w_sel_rx' = w_sel_rx - 1,
    w_sel_cnt' = w_sel_cnt - 1,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_wait_q' = w_wait_q, sub_seen' = sub_seen, sub_parked' = sub_parked,
    sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
    uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
    pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
  }

  // --- Unbounded channel ldaddal (+4) actions ---
  action uch_ldadd_admit = all {
    uch_len < 6,
    uch_len' = uch_len + 1,
    uch_inflight' = if (not(uch_closed)) uch_inflight + 1 else uch_inflight,
    uch_rolling_back' = if (uch_closed) uch_rolling_back + 1 else uch_rolling_back,
    uch_admitted_after_close' = uch_admitted_after_close,
    uch_closed' = uch_closed, uch_queued' = uch_queued, uch_eof_returned' = uch_eof_returned,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_sel_rx' = w_sel_rx, w_wait_q' = w_wait_q, w_sel_cnt' = w_sel_cnt,
    sub_seen' = sub_seen, sub_parked' = sub_parked, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
  }

  action uch_finish_enqueue = all {
    uch_inflight > 0,
    uch_inflight' = uch_inflight - 1,
    uch_queued' = uch_queued + 1,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_sel_rx' = w_sel_rx, w_wait_q' = w_wait_q, w_sel_cnt' = w_sel_cnt,
    sub_seen' = sub_seen, sub_parked' = sub_parked, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
  }

  action uch_finish_rollback = all {
    uch_rolling_back > 0,
    uch_rolling_back' = uch_rolling_back - 1,
    uch_len' = uch_len - 1,
    uch_closed' = uch_closed, uch_queued' = uch_queued, uch_inflight' = uch_inflight,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_sel_rx' = w_sel_rx, w_wait_q' = w_wait_q, w_sel_cnt' = w_sel_cnt,
    sub_seen' = sub_seen, sub_parked' = sub_parked, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
  }

  action uch_recv = all {
    uch_queued > 0,
    uch_queued' = uch_queued - 1,
    uch_len' = uch_len - 1,
    uch_closed' = uch_closed, uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_sel_rx' = w_sel_rx, w_wait_q' = w_wait_q, w_sel_cnt' = w_sel_cnt,
    sub_seen' = sub_seen, sub_parked' = sub_parked, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
  }

  action uch_close = all {
    not(uch_closed),
    uch_closed' = true,
    uch_len' = uch_len, uch_queued' = uch_queued, uch_inflight' = uch_inflight,
    uch_rolling_back' = uch_rolling_back, uch_eof_returned' = uch_eof_returned,
    uch_admitted_after_close' = uch_admitted_after_close,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_sel_rx' = w_sel_rx, w_wait_q' = w_wait_q, w_sel_cnt' = w_sel_cnt,
    sub_seen' = sub_seen, sub_parked' = sub_parked, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
  }

  action uch_observe_eof = all {
    uch_closed,
    uch_len == 0,
    uch_eof_returned' = true,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
    uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_admitted_after_close' = uch_admitted_after_close,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_sel_rx' = w_sel_rx, w_wait_q' = w_wait_q, w_sel_cnt' = w_sel_cnt,
    sub_seen' = sub_seen, sub_parked' = sub_parked, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    pool_pending' = pool_pending, pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
  }

  // --- Fiber-pool packed state actions ---
  action pool_ldadd_admit = all {
    pool_pending < 4,
    pool_pending' = pool_pending + 1,
    pool_inflight' = if (not(pool_closed)) pool_inflight + 1 else pool_inflight,
    pool_rollback' = if (pool_closed) pool_rollback + 1 else pool_rollback,
    pool_send_after_qch_close' = (pool_send_after_qch_close or (not(pool_closed) and pool_qch_closed)),
    pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_sel_rx' = w_sel_rx, w_wait_q' = w_wait_q, w_sel_cnt' = w_sel_cnt,
    sub_seen' = sub_seen, sub_parked' = sub_parked, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
    uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
  }

  action pool_finish_send = all {
    pool_inflight > 0,
    pool_send_after_qch_close' = (pool_send_after_qch_close or pool_qch_closed),
    pool_inflight' = pool_inflight - 1,
    pool_pending' = pool_pending - 1,
    pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed, pool_rollback' = pool_rollback,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_sel_rx' = w_sel_rx, w_wait_q' = w_wait_q, w_sel_cnt' = w_sel_cnt,
    sub_seen' = sub_seen, sub_parked' = sub_parked, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
    uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
  }

  action pool_finish_rollback = all {
    pool_rollback > 0,
    pool_rollback' = pool_rollback - 1,
    pool_pending' = pool_pending - 1,
    pool_closed' = pool_closed, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_send_after_qch_close' = pool_send_after_qch_close,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_sel_rx' = w_sel_rx, w_wait_q' = w_wait_q, w_sel_cnt' = w_sel_cnt,
    sub_seen' = sub_seen, sub_parked' = sub_parked, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
    uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
  }

  action pool_begin_close = all {
    not(pool_closed),
    pool_closed' = true,
    pool_pending' = pool_pending, pool_qch_closed' = pool_qch_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_sel_rx' = w_sel_rx, w_wait_q' = w_wait_q, w_sel_cnt' = w_sel_cnt,
    sub_seen' = sub_seen, sub_parked' = sub_parked, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
    uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
  }

  action pool_close_qch = all {
    pool_closed,
    not(pool_qch_closed),
    pool_pending == 0,
    pool_qch_closed' = true,
    pool_pending' = pool_pending, pool_closed' = pool_closed,
    pool_inflight' = pool_inflight, pool_rollback' = pool_rollback,
    pool_send_after_qch_close' = pool_send_after_qch_close,
    w_ver' = w_ver, w_snap_ver' = w_snap_ver, w_closed' = w_closed,
    w_sel_rx' = w_sel_rx, w_wait_q' = w_wait_q, w_sel_cnt' = w_sel_cnt,
    sub_seen' = sub_seen, sub_parked' = sub_parked, sub_eof' = sub_eof, w_lost_wake' = w_lost_wake,
    uch_len' = uch_len, uch_closed' = uch_closed, uch_queued' = uch_queued,
    uch_inflight' = uch_inflight, uch_rolling_back' = uch_rolling_back,
    uch_eof_returned' = uch_eof_returned, uch_admitted_after_close' = uch_admitted_after_close,
  }

  action step = any {
    watch_send,
    watch_close,
    watch_sub_step,
    watch_sub_timeout_unlink,
    watch_sel_register,
    watch_sel_unregister,
    uch_ldadd_admit,
    uch_finish_enqueue,
    uch_finish_rollback,
    uch_recv,
    uch_close,
    uch_observe_eof,
    pool_ldadd_admit,
    pool_finish_send,
    pool_finish_rollback,
    pool_begin_close,
    pool_close_qch,
  }

  // --- Invariants ---
  val inv_watch_sel_cnt = (w_sel_cnt == w_sel_rx + w_wait_q) and (w_sel_rx >= 0) and (w_wait_q >= 0)
  val inv_watch_no_lost_wake = not(w_lost_wake) and (sub_parked implies (w_ver == sub_seen and not(w_closed)))
  val inv_watch_close_drain = sub_eof implies (w_closed and sub_seen == w_ver)
  val inv_uch_conservation = (uch_len == uch_queued + uch_inflight + uch_rolling_back) and (uch_len >= 0)
  val inv_uch_no_premature_eof = uch_eof_returned implies (uch_closed and uch_queued == 0 and uch_inflight == 0)
  val inv_pool_conservation = (pool_pending == pool_inflight + pool_rollback) and (pool_pending >= 0)
  val inv_pool_safe_qch_close = not(pool_send_after_qch_close) and (pool_qch_closed implies (pool_closed and pool_inflight == 0))

  val inv_all = and {
    inv_watch_sel_cnt,
    inv_watch_no_lost_wake,
    inv_watch_close_drain,
    inv_uch_conservation,
    inv_uch_no_premature_eof,
    inv_pool_conservation,
    inv_pool_safe_qch_close,
  }
}
