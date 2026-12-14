// Finite-state interleaving model for:
// 1. OS database leaf mutexes (lib/os_setup.c: host/service/protocol/user/group)
//    vs concurrent stop-the-world GC triggered by *_to_SCMOBJ / ___make_pair.
//    Verifies that copying libc static results to C-heap and unlocking BEFORE
//    Scheme object allocation eliminates the SMP ABBA mutex-vs-STW-GC deadlock.
// 2. ___device_cleanup and ___device_group_cleanup error-path resource lifecycle
//    (lib/os_io.c): once device_remove_from_group_once claims a device, both
//    RD and WR close directions are attempted and ___device_release is ALWAYS
//    invoked even when RD/WR close returns a non-EAGAIN error, and
//    ___device_group_cleanup drains every device without leaving dangling group
//    pointers.
//
// Red-team mutant toggles:
//   val unlock_before_scm_alloc = true
//   val always_release_on_close_err = true
//   val drain_all_group_devices_on_err = true

module os_db_leaf_mutex_and_device_cleanup {
  import architecture_traits.* from "../../common/quint/architecture_traits"
  val unlock_before_scm_alloc = true
  val always_release_on_close_err = true
  val drain_all_group_devices_on_err = true

  // --- Subsystem 1: OS DB Leaf Mutex vs STW GC (2 processors) ---
  // pc: "idle" | "in_c_snap" | "in_scm_alloc" | "in_gc_wait" | "wait_mutex" | "done"
  var p0_pc: str
  var p1_pc: str
  var db_mut_owner: str // "none" | "p0" | "p1"
  var abba_deadlock: bool

  // --- Subsystem 2: Device Cleanup Error Path & Group Drain (2 devices) ---
  var grp_d0_in: bool
  var grp_d1_in: bool
  var d0_rd_closed: bool
  var d0_wr_closed: bool
  var d0_released: bool
  var d1_rd_closed: bool
  var d1_wr_closed: bool
  var d1_released: bool
  var group_freed: bool
  // dev_pc: "start" | "d0_removed" | "d0_rd_err" | "d0_wr_done" | "d0_done"
  //       | "d1_removed" | "d1_done" | "grp_freed"
  var dev_pc: str

  action init = all {
    p0_pc' = "idle",
    p1_pc' = "idle",
    db_mut_owner' = "none",
    abba_deadlock' = false,
    grp_d0_in' = true,
    grp_d1_in' = true,
    d0_rd_closed' = false,
    d0_wr_closed' = false,
    d0_released' = false,
    d1_rd_closed' = false,
    d1_wr_closed' = false,
    d1_released' = false,
    group_freed' = false,
    dev_pc' = "start",
  }

  // P0 acquires os_db_locks.<db>_mut and copies libc struct into C-heap snapshot
  action p0_acquire_and_snap = all {
    p0_pc == "idle",
    db_mut_owner == "none",
    db_mut_owner' = "p0",
    p0_pc' = "in_c_snap",
    p1_pc' = p1_pc,
    abba_deadlock' = abba_deadlock,
    grp_d0_in' = grp_d0_in, grp_d1_in' = grp_d1_in,
    d0_rd_closed' = d0_rd_closed, d0_wr_closed' = d0_wr_closed, d0_released' = d0_released,
    d1_rd_closed' = d1_rd_closed, d1_wr_closed' = d1_wr_closed, d1_released' = d1_released,
    group_freed' = group_freed, dev_pc' = dev_pc,
  }

  // P0 finishes C-heap snapshot: fixed unlocks before Scheme allocation; mutant keeps lock
  action p0_begin_scm_alloc = all {
    p0_pc == "in_c_snap",
    db_mut_owner' = if (unlock_before_scm_alloc) "none" else "p0",
    p0_pc' = "in_scm_alloc",
    p1_pc' = p1_pc,
    abba_deadlock' = abba_deadlock,
    grp_d0_in' = grp_d0_in, grp_d1_in' = grp_d1_in,
    d0_rd_closed' = d0_rd_closed, d0_wr_closed' = d0_wr_closed, d0_released' = d0_released,
    d1_rd_closed' = d1_rd_closed, d1_wr_closed' = d1_wr_closed, d1_released' = d1_released,
    group_freed' = group_freed, dev_pc' = dev_pc,
  }

  // P0 triggers STW GC inside ___alloc_scmobj; waits for P1 to reach safepoint
  action p0_trigger_gc = all {
    p0_pc == "in_scm_alloc",
    p0_pc' = "in_gc_wait",
    // If P0 still holds db_mut_owner while P1 is blocked in wait_mutex, permanent ABBA deadlock!
    abba_deadlock' = (abba_deadlock or (db_mut_owner == "p0" and p1_pc == "wait_mutex")),
    p1_pc' = p1_pc,
    db_mut_owner' = db_mut_owner,
    grp_d0_in' = grp_d0_in, grp_d1_in' = grp_d1_in,
    d0_rd_closed' = d0_rd_closed, d0_wr_closed' = d0_wr_closed, d0_released' = d0_released,
    d1_rd_closed' = d1_rd_closed, d1_wr_closed' = d1_wr_closed, d1_released' = d1_released,
    group_freed' = group_freed, dev_pc' = dev_pc,
  }

  // P1 enters os_db lookup and tries to acquire db_mut
  action p1_try_lock = all {
    p1_pc == "idle",
    if (db_mut_owner == "none") all {
      db_mut_owner' = "p1",
      p1_pc' = "in_c_snap",
      abba_deadlock' = abba_deadlock,
    } else all {
      db_mut_owner' = db_mut_owner,
      p1_pc' = "wait_mutex",
      abba_deadlock' = (abba_deadlock or (p0_pc == "in_gc_wait" and db_mut_owner == "p0")),
    },
    p0_pc' = p0_pc,
    grp_d0_in' = grp_d0_in, grp_d1_in' = grp_d1_in,
    d0_rd_closed' = d0_rd_closed, d0_wr_closed' = d0_wr_closed, d0_released' = d0_released,
    d1_rd_closed' = d1_rd_closed, d1_wr_closed' = d1_wr_closed, d1_released' = d1_released,
    group_freed' = group_freed, dev_pc' = dev_pc,
  }

  // P1 finishes C-heap snapshot and unlocks db_mut, reaching a GC safepoint
  action p1_unlock_and_finish = all {
    p1_pc == "in_c_snap",
    db_mut_owner == "p1",
    db_mut_owner' = "none",
    p1_pc' = "done",
    p0_pc' = p0_pc,
    abba_deadlock' = abba_deadlock,
    grp_d0_in' = grp_d0_in, grp_d1_in' = grp_d1_in,
    d0_rd_closed' = d0_rd_closed, d0_wr_closed' = d0_wr_closed, d0_released' = d0_released,
    d1_rd_closed' = d1_rd_closed, d1_wr_closed' = d1_wr_closed, d1_released' = d1_released,
    group_freed' = group_freed, dev_pc' = dev_pc,
  }

  // P0 completes GC barrier once P1 is at a safepoint ("idle" or "done")
  action p0_finish_gc = all {
    p0_pc == "in_gc_wait",
    (p1_pc == "idle" or p1_pc == "done"),
    p0_pc' = "done",
    db_mut_owner' = if (db_mut_owner == "p0") "none" else db_mut_owner,
    p1_pc' = p1_pc,
    abba_deadlock' = abba_deadlock,
    grp_d0_in' = grp_d0_in, grp_d1_in' = grp_d1_in,
    d0_rd_closed' = d0_rd_closed, d0_wr_closed' = d0_wr_closed, d0_released' = d0_released,
    d1_rd_closed' = d1_rd_closed, d1_wr_closed' = d1_wr_closed, d1_released' = d1_released,
    group_freed' = group_freed, dev_pc' = dev_pc,
  }

  // --- Subsystem 2: Device Cleanup & Group Drain under RD Close Error ---
  action dev_remove_d0 = all {
    dev_pc == "start",
    grp_d0_in' = false,
    dev_pc' = "d0_removed",
    p0_pc' = p0_pc, p1_pc' = p1_pc, db_mut_owner' = db_mut_owner, abba_deadlock' = abba_deadlock,
    grp_d1_in' = grp_d1_in,
    d0_rd_closed' = d0_rd_closed, d0_wr_closed' = d0_wr_closed, d0_released' = d0_released,
    d1_rd_closed' = d1_rd_closed, d1_wr_closed' = d1_wr_closed, d1_released' = d1_released,
    group_freed' = group_freed,
  }

  // d0 RD close returns a non-EAGAIN error (e.g., EBADF / ECONNRESET)
  action dev_d0_rd_fails = all {
    dev_pc == "d0_removed",
    d0_rd_closed' = true,
    if (always_release_on_close_err) all {
      dev_pc' = "d0_rd_err",
      d0_wr_closed' = d0_wr_closed,
      d0_released' = d0_released,
    } else all {
      // Mutant: early `return e;` skips WR close AND ___device_release!
      dev_pc' = "d0_done",
      d0_wr_closed' = false,
      d0_released' = false,
    },
    p0_pc' = p0_pc, p1_pc' = p1_pc, db_mut_owner' = db_mut_owner, abba_deadlock' = abba_deadlock,
    grp_d0_in' = grp_d0_in, grp_d1_in' = grp_d1_in,
    d1_rd_closed' = d1_rd_closed, d1_wr_closed' = d1_wr_closed, d1_released' = d1_released,
    group_freed' = group_freed,
  }

  // Fixed: still attempts WR close and unconditionally releases d0
  action dev_d0_wr_and_release = all {
    dev_pc == "d0_rd_err",
    d0_wr_closed' = true,
    d0_released' = true,
    dev_pc' = "d0_done",
    p0_pc' = p0_pc, p1_pc' = p1_pc, db_mut_owner' = db_mut_owner, abba_deadlock' = abba_deadlock,
    grp_d0_in' = grp_d0_in, grp_d1_in' = grp_d1_in,
    d0_rd_closed' = d0_rd_closed,
    d1_rd_closed' = d1_rd_closed, d1_wr_closed' = d1_wr_closed, d1_released' = d1_released,
    group_freed' = group_freed,
  }

  // ___device_group_cleanup after d0 returned non-NO_ERR
  action dev_group_after_d0_err = all {
    dev_pc == "d0_done",
    if (drain_all_group_devices_on_err) all {
      // Fixed: continues draining d1 instead of breaking on d0 error
      grp_d1_in' = false,
      d1_rd_closed' = true,
      d1_wr_closed' = true,
      d1_released' = true,
      group_freed' = true,
      dev_pc' = "grp_freed",
    } else all {
      // Mutant: `if (___device_cleanup(dev) != NO_ERR) break;` frees dgroup while d1 still attached!
      grp_d1_in' = grp_d1_in,
      d1_rd_closed' = d1_rd_closed,
      d1_wr_closed' = d1_wr_closed,
      d1_released' = d1_released,
      group_freed' = true,
      dev_pc' = "grp_freed",
    },
    p0_pc' = p0_pc, p1_pc' = p1_pc, db_mut_owner' = db_mut_owner, abba_deadlock' = abba_deadlock,
    grp_d0_in' = grp_d0_in,
    d0_rd_closed' = d0_rd_closed, d0_wr_closed' = d0_wr_closed, d0_released' = d0_released,
  }

  action stutter = all {
    p0_pc == "done",
    p1_pc == "done",
    dev_pc == "grp_freed",
    p0_pc' = p0_pc, p1_pc' = p1_pc, db_mut_owner' = db_mut_owner, abba_deadlock' = abba_deadlock,
    grp_d0_in' = grp_d0_in, grp_d1_in' = grp_d1_in,
    d0_rd_closed' = d0_rd_closed, d0_wr_closed' = d0_wr_closed, d0_released' = d0_released,
    d1_rd_closed' = d1_rd_closed, d1_wr_closed' = d1_wr_closed, d1_released' = d1_released,
    group_freed' = group_freed, dev_pc' = dev_pc,
  }

  action step = any {
    p0_acquire_and_snap,
    p0_begin_scm_alloc,
    p0_trigger_gc,
    p1_try_lock,
    p1_unlock_and_finish,
    p0_finish_gc,
    dev_remove_d0,
    dev_d0_rd_fails,
    dev_d0_wr_and_release,
    dev_group_after_d0_err,
    stutter,
  }

  // Invariant 1: No C leaf mutex is ever held across a GC-capable Scheme allocation
  val inv_no_mutex_gc_abba_deadlock =
    safepoint_lock_inv(
      if (db_mut_owner == "p0") 1 else 0,
      p0_pc == "in_scm_alloc" or p0_pc == "in_gc_wait",
      abba_deadlock
    )

  // Invariant 2: Once d0 cleanup finishes, both directions were attempted and refcount released
  val inv_no_device_fd_or_ref_leak =
    (dev_pc == "d0_done" or dev_pc == "grp_freed") implies
      (d0_rd_closed and d0_wr_closed and d0_released)

  // Invariant 3: When ___device_group_cleanup frees dgroup, zero devices remain attached
  val inv_group_drain_no_dangling_ptr =
    group_freed implies (not(grp_d0_in) and not(grp_d1_in) and d0_released and d1_released)

  val inv_all = all {
    inv_no_mutex_gc_abba_deadlock,
    inv_no_device_fd_or_ref_leak,
    inv_group_drain_no_dangling_ptr,
  }
}
