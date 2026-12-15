// Program P53 (Stage M101 / Phase C154):
// Formal SMP Model for Single-Fiber Bidirectional Stream Copy (1:1 Tokio
// CopyBidirectional Architecture) + Full-Duplex 2-FD 4-State Dekker Wait.
module fiber_p53_single_fiber_bidir_2fd_smp {
  // Stream A -> B (total 3 bytes available before EOF)
  // Stream B -> A (total 3 bytes available before EOF)
  // 2-FD 4-state wait entry:
  //   est: 0 = REGISTERING, 1 = PARKED, 2 = CLAIMED (woken), 3 = EARLY_SIGNAL
  // Fiber phases:
  //   0 = RUNNING (copy step / polling)
  //   1 = REG_FD1 (registered on FD1, about to register on FD2)
  //   2 = REG_BOTH (registered on both FD1 & FD2, about to CAS 0->1)
  //   3 = PARKED (waiting for FD1 or FD2 event to CAS 1->2)
  //   4 = DONE (both directions reached EOF & flushed)

  var a_src_rem: int
  var ab_buf: int
  var b_dst_written: int
  var ab_done: bool
  var b_shut_wr: bool

  var b_src_rem: int
  var ba_buf: int
  var a_dst_written: int
  var ba_done: bool
  var a_shut_wr: bool

  var gen1: int
  var gen2: int
  var seen1: int
  var seen2: int
  var hw1: bool
  var hw2: bool
  var linked1: bool
  var linked2: bool
  var est: int
  var phase: int
  var wake_cnt: int
  var step_cnt: int

  action init = all {
    a_src_rem' = 3,
    ab_buf' = 0,
    b_dst_written' = 0,
    ab_done' = false,
    b_shut_wr' = false,
    b_src_rem' = 3,
    ba_buf' = 0,
    a_dst_written' = 0,
    ba_done' = false,
    a_shut_wr' = false,
    gen1' = 0,
    gen2' = 0,
    seen1' = 0,
    seen2' = 0,
    hw1' = false,
    hw2' = false,
    linked1' = false,
    linked2' = false,
    est' = 0,
    phase' = 0,
    wake_cnt' = 0,
    step_cnt' = 0,
  }

  // Copy A -> B: read 1 byte into ab_buf when empty
  action ab_read_byte = all {
    phase == 0,
    not(ab_done),
    ab_buf == 0,
    a_src_rem > 0,
    a_src_rem' = a_src_rem - 1,
    ab_buf' = 1,
    b_dst_written' = b_dst_written, ab_done' = ab_done, b_shut_wr' = b_shut_wr,
    b_src_rem' = b_src_rem, ba_buf' = ba_buf, a_dst_written' = a_dst_written,
    ba_done' = ba_done, a_shut_wr' = a_shut_wr,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2,
    hw1' = hw1, hw2' = hw2, linked1' = linked1, linked2' = linked2,
    est' = est, phase' = phase, wake_cnt' = wake_cnt, step_cnt' = step_cnt + 1,
  }

  // Copy A -> B: write 1 byte from ab_buf to B
  action ab_write_byte = all {
    phase == 0,
    ab_buf > 0,
    ab_buf' = ab_buf - 1,
    b_dst_written' = b_dst_written + 1,
    a_src_rem' = a_src_rem, ab_done' = ab_done, b_shut_wr' = b_shut_wr,
    b_src_rem' = b_src_rem, ba_buf' = ba_buf, a_dst_written' = a_dst_written,
    ba_done' = ba_done, a_shut_wr' = a_shut_wr,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2,
    hw1' = hw1, hw2' = hw2, linked1' = linked1, linked2' = linked2,
    est' = est, phase' = phase, wake_cnt' = wake_cnt, step_cnt' = step_cnt + 1,
  }

  // Copy A -> B: hit EOF when a_src_rem == 0 & ab_buf == 0 -> shutdown(B, SHUT_WR)
  action ab_eof = all {
    phase == 0,
    not(ab_done),
    a_src_rem == 0,
    ab_buf == 0,
    ab_done' = true,
    b_shut_wr' = true,
    phase' = if (ba_done) 4 else 0,
    a_src_rem' = a_src_rem, ab_buf' = ab_buf, b_dst_written' = b_dst_written,
    b_src_rem' = b_src_rem, ba_buf' = ba_buf, a_dst_written' = a_dst_written,
    ba_done' = ba_done, a_shut_wr' = a_shut_wr,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2,
    hw1' = hw1, hw2' = hw2, linked1' = linked1, linked2' = linked2,
    est' = est, wake_cnt' = wake_cnt, step_cnt' = step_cnt + 1,
  }

  // Copy B -> A: read 1 byte into ba_buf when empty
  action ba_read_byte = all {
    phase == 0,
    not(ba_done),
    ba_buf == 0,
    b_src_rem > 0,
    b_src_rem' = b_src_rem - 1,
    ba_buf' = 1,
    a_src_rem' = a_src_rem, ab_buf' = ab_buf, b_dst_written' = b_dst_written,
    ab_done' = ab_done, b_shut_wr' = b_shut_wr,
    a_dst_written' = a_dst_written, ba_done' = ba_done, a_shut_wr' = a_shut_wr,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2,
    hw1' = hw1, hw2' = hw2, linked1' = linked1, linked2' = linked2,
    est' = est, phase' = phase, wake_cnt' = wake_cnt, step_cnt' = step_cnt + 1,
  }

  // Copy B -> A: write 1 byte from ba_buf to A
  action ba_write_byte = all {
    phase == 0,
    ba_buf > 0,
    ba_buf' = ba_buf - 1,
    a_dst_written' = a_dst_written + 1,
    a_src_rem' = a_src_rem, ab_buf' = ab_buf, b_dst_written' = b_dst_written,
    ab_done' = ab_done, b_shut_wr' = b_shut_wr,
    b_src_rem' = b_src_rem, ba_done' = ba_done, a_shut_wr' = a_shut_wr,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2,
    hw1' = hw1, hw2' = hw2, linked1' = linked1, linked2' = linked2,
    est' = est, phase' = phase, wake_cnt' = wake_cnt, step_cnt' = step_cnt + 1,
  }

  // Copy B -> A: hit EOF when b_src_rem == 0 & ba_buf == 0 -> shutdown(A, SHUT_WR)
  action ba_eof = all {
    phase == 0,
    not(ba_done),
    b_src_rem == 0,
    ba_buf == 0,
    ba_done' = true,
    a_shut_wr' = true,
    phase' = if (ab_done) 4 else 0,
    a_src_rem' = a_src_rem, ab_buf' = ab_buf, b_dst_written' = b_dst_written,
    ab_done' = ab_done, b_shut_wr' = b_shut_wr,
    b_src_rem' = b_src_rem, ba_buf' = ba_buf, a_dst_written' = a_dst_written,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2,
    hw1' = hw1, hw2' = hw2, linked1' = linked1, linked2' = linked2,
    est' = est, wake_cnt' = wake_cnt, step_cnt' = step_cnt + 1,
  }

  // Both directions hit EAGAIN: start 2-FD Dekker wait (register FD1 first)
  action start_2fd_reg1 = all {
    phase == 0,
    not(ab_done),
    not(ba_done),
    seen1' = gen1,
    seen2' = gen2,
    hw1' = true,
    linked1' = true,
    est' = 0,
    wake_cnt' = 0,
    phase' = 1,
    a_src_rem' = a_src_rem, ab_buf' = ab_buf, b_dst_written' = b_dst_written,
    ab_done' = ab_done, b_shut_wr' = b_shut_wr,
    b_src_rem' = b_src_rem, ba_buf' = ba_buf, a_dst_written' = a_dst_written,
    ba_done' = ba_done, a_shut_wr' = a_shut_wr,
    gen1' = gen1, gen2' = gen2, hw2' = hw2, linked2' = linked2,
    step_cnt' = step_cnt + 1,
  }

  // Register FD2 (Dekker check vs seen2; rollback FD1 if gen2 advanced!)
  action reg_fd2 = all {
    phase == 1,
    if (gen2 != seen2) all {
      // Abort & rollback FD1 cleanly
      linked1' = false,
      hw1' = false,
      linked2' = false,
      hw2' = false,
      phase' = 0,
    } else all {
      hw2' = true,
      linked2' = true,
      linked1' = linked1,
      hw1' = hw1,
      phase' = 2,
    },
    a_src_rem' = a_src_rem, ab_buf' = ab_buf, b_dst_written' = b_dst_written,
    ab_done' = ab_done, b_shut_wr' = b_shut_wr,
    b_src_rem' = b_src_rem, ba_buf' = ba_buf, a_dst_written' = a_dst_written,
    ba_done' = ba_done, a_shut_wr' = a_shut_wr,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2,
    est' = est, wake_cnt' = wake_cnt, step_cnt' = step_cnt + 1,
  }

  // Commit park: CAS(est: 0 -> 1); if already 3 (EARLY_SIGNAL), unregister & retry
  action commit_2fd_park = all {
    phase == 2,
    if (est == 0) all {
      est' = 1,
      phase' = 3,
      linked1' = linked1, linked2' = linked2, hw1' = hw1, hw2' = hw2,
    } else all {
      // Early signal observed -> unlink both and resume running
      est' = est,
      phase' = 0,
      linked1' = false, linked2' = false, hw1' = false, hw2' = false,
    },
    a_src_rem' = a_src_rem, ab_buf' = ab_buf, b_dst_written' = b_dst_written,
    ab_done' = ab_done, b_shut_wr' = b_shut_wr,
    b_src_rem' = b_src_rem, ba_buf' = ba_buf, a_dst_written' = a_dst_written,
    ba_done' = ba_done, a_shut_wr' = a_shut_wr,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2,
    wake_cnt' = wake_cnt, step_cnt' = step_cnt + 1,
  }

  // Kernel event on FD1: bump gen1; if linked1, unlink & claim (1->2 wakes, 0->3 early)
  action kevent_fd1 = all {
    gen1 < 10,
    gen1' = gen1 + 1,
    linked1' = false,
    hw1' = false,
    if (linked1 and est == 1) all {
      est' = 2,
      wake_cnt' = wake_cnt + 1,
    } else if (linked1 and est == 0) all {
      est' = 3,
      wake_cnt' = wake_cnt,
    } else all {
      est' = est,
      wake_cnt' = wake_cnt,
    },
    a_src_rem' = a_src_rem, ab_buf' = ab_buf, b_dst_written' = b_dst_written,
    ab_done' = ab_done, b_shut_wr' = b_shut_wr,
    b_src_rem' = b_src_rem, ba_buf' = ba_buf, a_dst_written' = a_dst_written,
    ba_done' = ba_done, a_shut_wr' = a_shut_wr,
    gen2' = gen2, seen1' = seen1, seen2' = seen2,
    hw2' = hw2, linked2' = linked2, phase' = phase, step_cnt' = step_cnt + 1,
  }

  // Kernel event on FD2: bump gen2; if linked2, unlink & claim (1->2 wakes, 0->3 early)
  action kevent_fd2 = all {
    gen2 < 10,
    gen2' = gen2 + 1,
    linked2' = false,
    hw2' = false,
    if (linked2 and est == 1) all {
      est' = 2,
      wake_cnt' = wake_cnt + 1,
    } else if (linked2 and est == 0) all {
      est' = 3,
      wake_cnt' = wake_cnt,
    } else all {
      est' = est,
      wake_cnt' = wake_cnt,
    },
    a_src_rem' = a_src_rem, ab_buf' = ab_buf, b_dst_written' = b_dst_written,
    ab_done' = ab_done, b_shut_wr' = b_shut_wr,
    b_src_rem' = b_src_rem, ba_buf' = ba_buf, a_dst_written' = a_dst_written,
    ba_done' = ba_done, a_shut_wr' = a_shut_wr,
    gen1' = gen1, seen1' = seen1, seen2' = seen2,
    hw1' = hw1, linked1' = linked1, phase' = phase, step_cnt' = step_cnt + 1,
  }

  // Woken fiber resumes from PARKED (est == 2), unlinks any surviving slot, returns to RUNNING
  action resume_2fd = all {
    phase == 3,
    est == 2,
    phase' = 0,
    linked1' = false,
    linked2' = false,
    hw1' = false,
    hw2' = false,
    a_src_rem' = a_src_rem, ab_buf' = ab_buf, b_dst_written' = b_dst_written,
    ab_done' = ab_done, b_shut_wr' = b_shut_wr,
    b_src_rem' = b_src_rem, ba_buf' = ba_buf, a_dst_written' = a_dst_written,
    ba_done' = ba_done, a_shut_wr' = a_shut_wr,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2,
    est' = est, wake_cnt' = wake_cnt, step_cnt' = step_cnt + 1,
  }

  action step = any {
    ab_read_byte, ab_write_byte, ab_eof,
    ba_read_byte, ba_write_byte, ba_eof,
    start_2fd_reg1, reg_fd2, commit_2fd_park,
    kevent_fd1, kevent_fd2, resume_2fd,
  }

  // Invariant 1: Exact byte conservation in BOTH directions (zero loss, zero duplication)
  val inv_byte_conservation: bool =
    (a_src_rem + ab_buf + b_dst_written == 3) and
    (b_src_rem + ba_buf + a_dst_written == 3)

  // Invariant 2: Asymmetric EOF shutdown only after source EOF & buffer empty
  val inv_asymmetric_eof: bool =
    (b_shut_wr implies (a_src_rem == 0 and ab_buf == 0 and ab_done)) and
    (a_shut_wr implies (b_src_rem == 0 and ba_buf == 0 and ba_done)) and
    ((phase == 4) implies (ab_done and ba_done and b_dst_written == 3 and a_dst_written == 3))

  // Invariant 3: 2-FD wait wakes AT MOST ONCE per park cycle
  val inv_2fd_exact_once: bool =
    wake_cnt <= 1 and (wake_cnt == 1 implies est == 2)

  // Invariant 4: While PARKED (est == 1), BOTH FDs remain armed & linked (no lost wakeup!)
  val inv_no_lost_2fd_wake: bool =
    (phase == 3 and est == 1) implies (linked1 and hw1 and linked2 and hw2)

  // Invariant 5: While RUNNING or DONE, no dangling registrations remain
  val inv_no_dangling_links: bool =
    ((phase == 0 or phase == 4) implies (not(linked1) and not(linked2)))

  val inv_all: bool =
    inv_byte_conservation and inv_asymmetric_eof and
    inv_2fd_exact_once and inv_no_lost_2fd_wake and inv_no_dangling_links
}
