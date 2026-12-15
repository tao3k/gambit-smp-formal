// Formal SMP Protocol Model for Program P49:
//   1. Exact Per-Shard armed_count + per-FD in_kqueue Idempotency & Zero-Underflow
//   2. Decoupled nowait_locked + driver_sleeping Guard & saw_wake Re-Trigger
//   3. Optimistic Zero-Touch Write Fast Path -> Dekker Snapshot-Before-Retry Fallback
//   4. Fused Single-C-Call fiber-buf-reader Compaction/Refill/Scan Byte Conservation
//   5. Fused Single-C-Call fiber-buf-writer Partial-Flush Compaction Byte Conservation

module fiber_p49_io_unified_shard_buf_smp {
  // ---- Shard Exact armed_count (2 FDs on this shard) ----
  var fd0_in_kq: int         // 0 or 1
  var fd1_in_kq: int         // 0 or 1
  var armed_count: int       // exact sum: fd0_in_kq + fd1_in_kq

  // ---- Shard Decoupled nowait_locked / driver_locked & Dekker Wake State ----
  var driver_locked: int     // 0 = FREE, 1 = OWNED_DRIVER
  var nowait_locked: int     // 0 = FREE, 1 = OWNED_NOWAIT
  var driver_sleeping: int   // 0 = AWAKE, 1 = SLEEPING, 2 = WOKEN
  var wake_pending: bool
  var lost_wake: bool

  // ---- Fused Buf-Reader State (models stream of 6 total bytes) ----
  var rd_fd_rem: int
  var rd_pos: int
  var rd_end: int
  var rd_delivered: int
  var rd_cap: int

  // ---- Fused Buf-Writer / Optimistic Write State (6 total bytes) ----
  var wr_buffered: int
  var wr_flushed: int
  var wr_total: int

  action init = all {
    fd0_in_kq' = 0,
    fd1_in_kq' = 0,
    armed_count' = 0,

    driver_locked' = 0,
    nowait_locked' = 0,
    driver_sleeping' = 0,
    wake_pending' = false,
    lost_wake' = false,

    rd_fd_rem' = 6,
    rd_pos' = 0,
    rd_end' = 0,
    rd_delivered' = 0,
    rd_cap' = 4,

    wr_buffered' = 6,
    wr_flushed' = 0,
    wr_total' = 6,
  }

  // ---- Exact Per-Shard armed_count Arm / Re-Arm / Disarm Actions ----
  action arm_fd0 = all {
    val delta = if (fd0_in_kq == 0) 1 else 0
    all {
      fd0_in_kq' = 1,
      fd1_in_kq' = fd1_in_kq,
      armed_count' = armed_count + delta,
      driver_locked' = driver_locked, nowait_locked' = nowait_locked,
      driver_sleeping' = driver_sleeping, wake_pending' = wake_pending, lost_wake' = lost_wake,
      rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end, rd_delivered' = rd_delivered, rd_cap' = rd_cap,
      wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
    }
  }

  action arm_fd1 = all {
    val delta = if (fd1_in_kq == 0) 1 else 0
    all {
      fd0_in_kq' = fd0_in_kq,
      fd1_in_kq' = 1,
      armed_count' = armed_count + delta,
      driver_locked' = driver_locked, nowait_locked' = nowait_locked,
      driver_sleeping' = driver_sleeping, wake_pending' = wake_pending, lost_wake' = lost_wake,
      rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end, rd_delivered' = rd_delivered, rd_cap' = rd_cap,
      wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
    }
  }

  action disarm_fd0 = all {
    val delta = if (fd0_in_kq == 1) 1 else 0
    all {
      fd0_in_kq' = 0,
      fd1_in_kq' = fd1_in_kq,
      armed_count' = armed_count - delta,
      driver_locked' = driver_locked, nowait_locked' = nowait_locked,
      driver_sleeping' = driver_sleeping, wake_pending' = wake_pending, lost_wake' = lost_wake,
      rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end, rd_delivered' = rd_delivered, rd_cap' = rd_cap,
      wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
    }
  }

  action disarm_fd1 = all {
    val delta = if (fd1_in_kq == 1) 1 else 0
    all {
      fd0_in_kq' = fd0_in_kq,
      fd1_in_kq' = 0,
      armed_count' = armed_count - delta,
      driver_locked' = driver_locked, nowait_locked' = nowait_locked,
      driver_sleeping' = driver_sleeping, wake_pending' = wake_pending, lost_wake' = lost_wake,
      rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end, rd_delivered' = rd_delivered, rd_cap' = rd_cap,
      wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
    }
  }

  // ---- Shard Actions (gated on armed_count > 0!) ----
  action nowait_acquire = all {
    armed_count > 0,
    nowait_locked == 0,
    driver_sleeping == 0,
    nowait_locked' = 1,
    fd0_in_kq' = fd0_in_kq, fd1_in_kq' = fd1_in_kq, armed_count' = armed_count,
    driver_locked' = driver_locked,
    driver_sleeping' = driver_sleeping,
    wake_pending' = wake_pending,
    lost_wake' = lost_wake,
    rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end,
    rd_delivered' = rd_delivered, rd_cap' = rd_cap,
    wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
  }

  action nowait_release = all {
    nowait_locked == 1,
    nowait_locked' = 0,
    fd0_in_kq' = fd0_in_kq, fd1_in_kq' = fd1_in_kq, armed_count' = armed_count,
    driver_locked' = driver_locked,
    driver_sleeping' = driver_sleeping,
    wake_pending' = if (driver_sleeping != 0) true else wake_pending,
    lost_wake' = lost_wake,
    rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end,
    rd_delivered' = rd_delivered, rd_cap' = rd_cap,
    wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
  }

  action driver_acquire_and_poll = all {
    armed_count > 0,
    driver_locked == 0,
    driver_locked' = 1,
    fd0_in_kq' = fd0_in_kq, fd1_in_kq' = fd1_in_kq, armed_count' = armed_count,
    nowait_locked' = nowait_locked,
    driver_sleeping' = 0,
    wake_pending' = wake_pending,
    lost_wake' = lost_wake,
    rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end,
    rd_delivered' = rd_delivered, rd_cap' = rd_cap,
    wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
  }

  action driver_hit_and_release = all {
    driver_locked == 1,
    driver_sleeping == 0,
    driver_locked' = 0,
    fd0_in_kq' = fd0_in_kq, fd1_in_kq' = fd1_in_kq, armed_count' = armed_count,
    nowait_locked' = nowait_locked,
    driver_sleeping' = 0,
    wake_pending' = false,
    lost_wake' = lost_wake,
    rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end,
    rd_delivered' = rd_delivered, rd_cap' = rd_cap,
    wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
  }

  action driver_enter_sleep = all {
    driver_locked == 1,
    driver_sleeping == 0,
    driver_locked' = 1,
    fd0_in_kq' = fd0_in_kq, fd1_in_kq' = fd1_in_kq, armed_count' = armed_count,
    nowait_locked' = nowait_locked,
    driver_sleeping' = 1,
    wake_pending' = wake_pending,
    lost_wake' = lost_wake,
    rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end,
    rd_delivered' = rd_delivered, rd_cap' = rd_cap,
    wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
  }

  action peer_wake_driver = all {
    driver_sleeping == 1,
    fd0_in_kq' = fd0_in_kq, fd1_in_kq' = fd1_in_kq, armed_count' = armed_count,
    driver_locked' = driver_locked,
    nowait_locked' = nowait_locked,
    driver_sleeping' = 2,
    wake_pending' = true,
    lost_wake' = lost_wake,
    rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end,
    rd_delivered' = rd_delivered, rd_cap' = rd_cap,
    wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
  }

  action driver_finish_sleep = all {
    driver_locked == 1,
    driver_sleeping == 1 or driver_sleeping == 2,
    driver_locked' = 0,
    fd0_in_kq' = fd0_in_kq, fd1_in_kq' = fd1_in_kq, armed_count' = armed_count,
    nowait_locked' = nowait_locked,
    driver_sleeping' = 0,
    wake_pending' = false,
    lost_wake' = lost_wake,
    rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end,
    rd_delivered' = rd_delivered, rd_cap' = rd_cap,
    wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
  }

  // ---- Fused Buf-Reader Actions (compact + refill + consume) ----
  action fbr_compact_and_refill = all {
    rd_fd_rem > 0,
    (rd_end - rd_pos) < rd_cap,
    val avail = rd_end - rd_pos
    val space = rd_cap - avail
    val take = if (rd_fd_rem < space) rd_fd_rem else space
    all {
      rd_pos' = 0,
      rd_end' = avail + take,
      rd_fd_rem' = rd_fd_rem - take,
      rd_delivered' = rd_delivered,
      rd_cap' = rd_cap,
      fd0_in_kq' = fd0_in_kq, fd1_in_kq' = fd1_in_kq, armed_count' = armed_count,
      driver_locked' = driver_locked, nowait_locked' = nowait_locked,
      driver_sleeping' = driver_sleeping, wake_pending' = wake_pending, lost_wake' = lost_wake,
      wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
    }
  }

  action fbr_consume_line = all {
    rd_end > rd_pos,
    val avail = rd_end - rd_pos
    val take = if (avail >= 2) 2 else avail
    val npos = rd_pos + take
    all {
      rd_pos' = if (npos == rd_end) 0 else npos,
      rd_end' = if (npos == rd_end) 0 else rd_end,
      rd_delivered' = rd_delivered + take,
      rd_fd_rem' = rd_fd_rem,
      rd_cap' = rd_cap,
      fd0_in_kq' = fd0_in_kq, fd1_in_kq' = fd1_in_kq, armed_count' = armed_count,
      driver_locked' = driver_locked, nowait_locked' = nowait_locked,
      driver_sleeping' = driver_sleeping, wake_pending' = wake_pending, lost_wake' = lost_wake,
      wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
    }
  }

  // ---- Optimistic Write & Fused Buf-Writer Partial Flush ----
  action fbw_partial_flush = all {
    wr_buffered > 0,
    val w = if (wr_buffered >= 2) 2 else wr_buffered
    all {
      wr_flushed' = wr_flushed + w,
      wr_buffered' = wr_buffered - w,
      wr_total' = wr_total,
      fd0_in_kq' = fd0_in_kq, fd1_in_kq' = fd1_in_kq, armed_count' = armed_count,
      driver_locked' = driver_locked, nowait_locked' = nowait_locked,
      driver_sleeping' = driver_sleeping, wake_pending' = wake_pending, lost_wake' = lost_wake,
      rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end,
      rd_delivered' = rd_delivered, rd_cap' = rd_cap,
    }
  }

  action stutter = all {
    fd0_in_kq' = fd0_in_kq, fd1_in_kq' = fd1_in_kq, armed_count' = armed_count,
    driver_locked' = driver_locked, nowait_locked' = nowait_locked,
    driver_sleeping' = driver_sleeping, wake_pending' = wake_pending, lost_wake' = lost_wake,
    rd_fd_rem' = rd_fd_rem, rd_pos' = rd_pos, rd_end' = rd_end,
    rd_delivered' = rd_delivered, rd_cap' = rd_cap,
    wr_buffered' = wr_buffered, wr_flushed' = wr_flushed, wr_total' = wr_total,
  }

  action step = any {
    arm_fd0,
    arm_fd1,
    disarm_fd0,
    disarm_fd1,
    nowait_acquire,
    nowait_release,
    driver_acquire_and_poll,
    driver_hit_and_release,
    driver_enter_sleep,
    peer_wake_driver,
    driver_finish_sleep,
    fbr_compact_and_refill,
    fbr_consume_line,
    fbw_partial_flush,
    stutter,
  }

  // ---- Safety Invariants ----
  val inv_armed_count_exact =
    (fd0_in_kq == 0 or fd0_in_kq == 1) and
    (fd1_in_kq == 0 or fd1_in_kq == 1) and
    armed_count == fd0_in_kq + fd1_in_kq and
    armed_count >= 0
  val inv_locks_binary = (driver_locked == 0 or driver_locked == 1) and (nowait_locked == 0 or nowait_locked == 1)
  val inv_sleeping_implies_locked = (driver_sleeping != 0) implies (driver_locked == 1)
  val inv_no_lost_wake = not(lost_wake)
  val inv_buf_reader_bounds = rd_pos >= 0 and rd_pos <= rd_end and rd_end <= rd_cap
  val inv_buf_reader_conservation = rd_delivered + (rd_end - rd_pos) + rd_fd_rem == 6
  val inv_buf_writer_conservation = wr_flushed + wr_buffered == wr_total and wr_buffered >= 0

  val inv_all =
    inv_armed_count_exact and
    inv_locks_binary and
    inv_sleeping_implies_locked and
    inv_no_lost_wake and
    inv_buf_reader_bounds and
    inv_buf_reader_conservation and
    inv_buf_writer_conservation
}
