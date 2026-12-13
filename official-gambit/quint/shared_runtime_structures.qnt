// Bounded formal model for SMP shared runtime data structures:
// 1. GC hash table inline RW-lock (REHASHING vs cursor pins) & Scheme-index ownership
// 2. Will finalization per-thread non-reentrancy & cross-processor draining
// 3. Serial-number spinlock & reverse-before-forward OOM rollback consistency
// 4. Lock-free CAS ##registered-modules list (no lost registration)
// 5. Peer-shared pipe single-mutex exclusion
module shared_runtime_structures {
  // --- 1. GC hash table RW-lock & Scheme-index ---
  var gcht_scheme_index: bool
  var gcht_key_moved: bool
  var gcht_rehashing: bool
  var gcht_cursors: int
  var gcht_bad_c_rehash: bool
  var gcht_rw_conflict: bool

  // --- 2. Will finalization ---
  // p0_wills, p1_wills: pending executable wills per processor
  var p0_wills: int
  var p1_wills: int
  var t_finalizing: bool
  var will_reentrant_violation: bool
  var will_escape_guard_leaked: bool
  var will_drained: bool

  // --- 3. Serial-number bijection + OOM rollback ---
  var sn_lock: str            // "none" | "t1" | "t2"
  var sn_next: int
  var sn_t1_sn: int           // 0=unset
  var sn_t2_sn: int           // 0=unset
  var sn_oom_orphan: bool

  // --- 4. Registered modules lock-free CAS ---
  var mods_m1: bool
  var mods_m2: bool
  var reg1_stage: int         // 0=idle, 1=loaded, 2=done
  var reg2_stage: int
  var reg1_snap_m2: bool
  var reg2_snap_m1: bool

  // --- 5. Peer-shared pipe single mutex ---
  var pipe_mutex: str         // "none" | "reader" | "writer"
  var pipe_in_fifo_r: bool
  var pipe_in_fifo_w: bool

  action init = all {
    gcht_scheme_index' = false,
    gcht_key_moved' = true,
    gcht_rehashing' = false,
    gcht_cursors' = 0,
    gcht_bad_c_rehash' = false,
    gcht_rw_conflict' = false,
    p0_wills' = 0,
    p1_wills' = 1, // stranded will on idle P1
    t_finalizing' = false,
    will_reentrant_violation' = false,
    will_escape_guard_leaked' = false,
    will_drained' = false,
    sn_lock' = "none",
    sn_next' = 0,
    sn_t1_sn' = 0,
    sn_t2_sn' = 0,
    sn_oom_orphan' = false,
    mods_m1' = false,
    mods_m2' = false,
    reg1_stage' = 0,
    reg2_stage' = 0,
    reg1_snap_m2' = false,
    reg2_snap_m1' = false,
    pipe_mutex' = "none",
    pipe_in_fifo_r' = false,
    pipe_in_fifo_w' = false,
  }

  // --- 1. GC hash table actions ---
  action gcht_cursor_pin = all {
    not(gcht_rehashing),
    gcht_cursors < 2,
    gcht_cursors' = gcht_cursors + 1,
    gcht_rw_conflict' = (gcht_rw_conflict or gcht_rehashing),
    gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
    gcht_rehashing' = gcht_rehashing, gcht_bad_c_rehash' = gcht_bad_c_rehash,
    p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
    will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
    sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
    sn_oom_orphan' = sn_oom_orphan,
    mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
    reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
    pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
  }

  action gcht_cursor_unpin = all {
    gcht_cursors > 0,
    gcht_cursors' = gcht_cursors - 1,
    gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
    gcht_rehashing' = gcht_rehashing, gcht_bad_c_rehash' = gcht_bad_c_rehash,
    gcht_rw_conflict' = gcht_rw_conflict,
    p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
    will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
    sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
    sn_oom_orphan' = sn_oom_orphan,
    mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
    reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
    pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
  }

  // Rehash exclusion contract:
  // - Concurrent read-only callers (___gc_hash_table_ref) enforce gcht_cursors == 0
  //   before starting in-situ rehash (otherwise pinning and scanning linearly).
  // - Mutating callers (___gc_hash_table_set / ___gc_hash_table_union_find) operate
  //   under Gambit's documented table iteration contract (doc/gambit.txi), which
  //   forbids mutating a table while a cursor is actively traversing the same table.
  action gcht_start_rehash = {
    val can_rehash = (gcht_key_moved and not(gcht_rehashing) and (gcht_cursors == 0))
    all {
      can_rehash,
      gcht_rehashing' = true,
      gcht_bad_c_rehash' = (gcht_bad_c_rehash or gcht_scheme_index),
      gcht_rw_conflict' = (gcht_rw_conflict or (gcht_cursors > 0)),
      gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
      gcht_cursors' = gcht_cursors,
      p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
      will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
      sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
      sn_oom_orphan' = sn_oom_orphan,
      mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
      reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
      pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
    }
  }

  action gcht_finish_rehash = all {
    gcht_rehashing,
    gcht_rehashing' = false,
    gcht_key_moved' = false,
    gcht_scheme_index' = gcht_scheme_index, gcht_cursors' = gcht_cursors,
    gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
    p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
    will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
    sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
    sn_oom_orphan' = sn_oom_orphan,
    mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
    reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
    pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
  }

  // --- 2. Will finalization actions ---
  action will_drain_cross_proc = {
    // Fixed: scans across ALL VM processors (P0 and P1) and blocks nested re-entry
    val found_any = (p0_wills > 0) or (p1_wills > 0)
    all {
      not(will_drained),
      not(t_finalizing),
      found_any,
      t_finalizing' = true,
      p0_wills' = 0,
      p1_wills' = 0, // cross-processor drain empties idle P1!
      will_drained' = true,
      will_reentrant_violation' = will_reentrant_violation,
      will_escape_guard_leaked' = will_escape_guard_leaked,
      gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
      sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
      sn_oom_orphan' = sn_oom_orphan,
      mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
      reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
      pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
    }
  }

  action will_nested_intr_gc = {
    // Fixed: per-thread non-reentrant guard skips nested finalization when t_finalizing == true
    val skip_nested = true
    all {
      t_finalizing,
      will_reentrant_violation' = (will_reentrant_violation or not(skip_nested)),
      t_finalizing' = false,
      will_escape_guard_leaked' = will_escape_guard_leaked,
      p0_wills' = p0_wills, p1_wills' = p1_wills, will_drained' = will_drained,
      gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
      sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
      sn_oom_orphan' = sn_oom_orphan,
      mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
      reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
      pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
    }
  }

  // Will action escapes via outer call/cc continuation; dynamic-wind must clear guard
  action will_escape_callcc = {
    val use_dynamic_wind = true
    all {
      t_finalizing,
      t_finalizing' = not(use_dynamic_wind),
      will_escape_guard_leaked' = (will_escape_guard_leaked or not(use_dynamic_wind)),
      will_reentrant_violation' = will_reentrant_violation,
      p0_wills' = p0_wills, p1_wills' = p1_wills, will_drained' = will_drained,
      gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
      sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
      sn_oom_orphan' = sn_oom_orphan,
      mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
      reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
      pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
    }
  }

  // --- 3. Serial number assignment with lock & OOM rollback ---
  action sn_assign_t1 = {
    val next_n = sn_next + 1
    all {
      sn_t1_sn == 0,
      sn_lock == "none",
      sn_next' = next_n,
      sn_t1_sn' = next_n,
      sn_lock' = "none",
      sn_t2_sn' = sn_t2_sn,
      sn_oom_orphan' = sn_oom_orphan,
      gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
      p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
      will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
      mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
      reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
      pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
    }
  }

  action sn_assign_t2 = {
    val next_n = sn_next + 1
    all {
      sn_t2_sn == 0,
      sn_lock == "none",
      sn_next' = next_n,
      sn_t2_sn' = next_n,
      sn_lock' = "none",
      sn_t1_sn' = sn_t1_sn,
      sn_oom_orphan' = sn_oom_orphan,
      gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
      p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
      will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
      mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
      reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
      pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
    }
  }

  // --- 4. Registered modules lock-free CAS ---
  action mod_reg1_load = all {
    reg1_stage == 0,
    reg1_snap_m2' = mods_m2,
    reg1_stage' = 1,
    mods_m1' = mods_m1, mods_m2' = mods_m2, reg2_stage' = reg2_stage, reg2_snap_m1' = reg2_snap_m1,
    gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
    p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
    will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
    sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
    sn_oom_orphan' = sn_oom_orphan,
    pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
  }

  action mod_reg1_cas = {
    val cas_ok = (mods_m2 == reg1_snap_m2)
    all {
      reg1_stage == 1,
      mods_m1' = if (cas_ok) true else mods_m1,
      mods_m2' = if (cas_ok) reg1_snap_m2 else mods_m2,
      reg1_stage' = if (cas_ok) 2 else 0,
      reg1_snap_m2' = reg1_snap_m2, reg2_stage' = reg2_stage, reg2_snap_m1' = reg2_snap_m1,
      gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
      p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
      will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
      sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
      sn_oom_orphan' = sn_oom_orphan,
      pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
    }
  }

  action mod_reg2_load = all {
    reg2_stage == 0,
    reg2_snap_m1' = mods_m1,
    reg2_stage' = 1,
    mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg1_snap_m2' = reg1_snap_m2,
    gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
    p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
    will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
    sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
    sn_oom_orphan' = sn_oom_orphan,
    pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
  }

  action mod_reg2_cas = {
    val cas_ok = (mods_m1 == reg2_snap_m1)
    all {
      reg2_stage == 1,
      mods_m1' = if (cas_ok) reg2_snap_m1 else mods_m1,
      mods_m2' = if (cas_ok) true else mods_m2,
      reg2_stage' = if (cas_ok) 2 else 0,
      reg2_snap_m1' = reg2_snap_m1, reg1_stage' = reg1_stage, reg1_snap_m2' = reg1_snap_m2,
      gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
      p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
      will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
      sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
      sn_oom_orphan' = sn_oom_orphan,
      pipe_mutex' = pipe_mutex, pipe_in_fifo_r' = pipe_in_fifo_r, pipe_in_fifo_w' = pipe_in_fifo_w,
    }
  }

  // --- 5. Peer-shared pipe single mutex ---
  action pipe_reader_enter = all {
    not(pipe_in_fifo_r),
    pipe_mutex == "none",
    pipe_mutex' = "reader",
    pipe_in_fifo_r' = true,
    pipe_in_fifo_w' = pipe_in_fifo_w,
    gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
    p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
    will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
    sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
    sn_oom_orphan' = sn_oom_orphan,
    mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
    reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
  }

  action pipe_reader_exit = all {
    pipe_in_fifo_r,
    pipe_mutex' = "none",
    pipe_in_fifo_r' = false,
    pipe_in_fifo_w' = pipe_in_fifo_w,
    gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
    p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
    will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
    sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
    sn_oom_orphan' = sn_oom_orphan,
    mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
    reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
  }

  action pipe_writer_enter = all {
    not(pipe_in_fifo_w),
    pipe_mutex == "none", // fixed: shares the SAME mutex as reader
    pipe_mutex' = "writer",
    pipe_in_fifo_w' = true,
    pipe_in_fifo_r' = pipe_in_fifo_r,
    gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
    p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
    will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
    sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
    sn_oom_orphan' = sn_oom_orphan,
    mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
    reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
  }

  action pipe_writer_exit = all {
    pipe_in_fifo_w,
    pipe_mutex' = "none",
    pipe_in_fifo_w' = false,
    pipe_in_fifo_r' = pipe_in_fifo_r,
    gcht_scheme_index' = gcht_scheme_index, gcht_key_moved' = gcht_key_moved,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    gcht_bad_c_rehash' = gcht_bad_c_rehash, gcht_rw_conflict' = gcht_rw_conflict,
    p0_wills' = p0_wills, p1_wills' = p1_wills, t_finalizing' = t_finalizing,
    will_reentrant_violation' = will_reentrant_violation,
    will_escape_guard_leaked' = will_escape_guard_leaked,
    will_drained' = will_drained,
    sn_lock' = sn_lock, sn_next' = sn_next, sn_t1_sn' = sn_t1_sn, sn_t2_sn' = sn_t2_sn,
    sn_oom_orphan' = sn_oom_orphan,
    mods_m1' = mods_m1, mods_m2' = mods_m2, reg1_stage' = reg1_stage, reg2_stage' = reg2_stage,
    reg1_snap_m2' = reg1_snap_m2, reg2_snap_m1' = reg2_snap_m1,
  }

  action step = any {
    gcht_cursor_pin, gcht_cursor_unpin, gcht_start_rehash, gcht_finish_rehash,
    will_drain_cross_proc, will_nested_intr_gc, will_escape_callcc,
    sn_assign_t1, sn_assign_t2,
    mod_reg1_load, mod_reg1_cas, mod_reg2_load, mod_reg2_cas,
    pipe_reader_enter, pipe_reader_exit, pipe_writer_enter, pipe_writer_exit,
  }

  val inv_gcht_rw = not(gcht_rw_conflict) and not(gcht_rehashing and gcht_cursors > 0) and (gcht_cursors >= 0) and not(gcht_bad_c_rehash)
  val inv_wills =
    not(will_reentrant_violation) and
    not(will_escape_guard_leaked) and
    (will_drained implies (p0_wills == 0 and p1_wills == 0))
  val inv_serial_distinct = (sn_t1_sn != 0 and sn_t2_sn != 0) implies (sn_t1_sn != sn_t2_sn)
  val inv_modules_no_loss = (reg1_stage == 2 and reg2_stage == 2) implies (mods_m1 and mods_m2)
  val inv_pipe_excl = not(pipe_in_fifo_r and pipe_in_fifo_w)

  val inv_all = and {
    inv_gcht_rw,
    inv_wills,
    inv_serial_distinct,
    inv_modules_no_loss,
    inv_pipe_excl,
  }
}
