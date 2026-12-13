// Multi-actor concurrent interleaving model for:
//   1. Asymmetric GC handshake (Coordinator + 2 Mutators racing on FFI safe-state
//      claim vs self-handshake without per-write mutator barriers).
//   2. 3-state parallel evacuation forwarding CAS (2 GC workers racing on an
//      unforwarded object: Unforwarded(0) -> Busy(1) -> Forwarded(2)).
// Unbounded `∀ Proc Obj` closure & exclusivity laws live in `lean/AsymmetricHandshakeLaws.lean`.

module asymmetric_handshake_interleaving {
  // Asymmetric handshake: 0=running, 1=ffi_safe, 2=self_handshake, 3=coord_scanning, 4=done
  var m1_mode: int
  var m2_mode: int
  var scan_race: bool

  // 3-state forwarding CAS: 0=unforwarded, 1=busy, 2=forwarded
  var fwd_state: int
  var fwd_winner: int      // 0=none, 1=gc1, 2=gc2
  var fwd_addr: int        // 0=unset, 10=gc1_addr, 20=gc2_addr
  var double_forward: bool

  action init = all {
    m1_mode' = 0,
    m2_mode' = 0,
    scan_race' = false,
    fwd_state' = 0,
    fwd_winner' = 0,
    fwd_addr' = 0,
    double_forward' = false,
  }

  // Mutator 1 transitions
  action m1_enter_ffi = all {
    m1_mode == 0,
    m1_mode' = 1,
    m2_mode' = m2_mode, scan_race' = scan_race,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  action m1_exit_ffi = all {
    m1_mode == 1,
    m1_mode' = 0,
    m2_mode' = m2_mode, scan_race' = scan_race,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  action m1_self_handshake = all {
    m1_mode == 0,
    m1_mode' = 4,
    m2_mode' = m2_mode, scan_race' = scan_race,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  // Coordinator CAS-claims M1 only when m1_mode == 1 (in FFI safe state)
  action coord_claim_m1 = all {
    m1_mode == 1,
    m1_mode' = 3,
    m2_mode' = m2_mode, scan_race' = scan_race,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  action coord_finish_m1 = all {
    m1_mode == 3,
    m1_mode' = 4,
    m2_mode' = m2_mode, scan_race' = scan_race,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  // Mutator 2 transitions
  action m2_enter_ffi = all {
    m2_mode == 0,
    m2_mode' = 1,
    m1_mode' = m1_mode, scan_race' = scan_race,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  action m2_self_handshake = all {
    m2_mode == 0,
    m2_mode' = 4,
    m1_mode' = m1_mode, scan_race' = scan_race,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  action coord_claim_m2 = all {
    m2_mode == 1,
    m2_mode' = 3,
    m1_mode' = m1_mode, scan_race' = scan_race,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  action coord_finish_m2 = all {
    m2_mode == 3,
    m2_mode' = 4,
    m1_mode' = m1_mode, scan_race' = scan_race,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  // 3-state forwarding CAS: GC worker 1 & 2 race Unforwarded(0) -> Busy(1) -> Forwarded(2)
  action gc1_cas_busy = all {
    fwd_state == 0,
    fwd_state' = 1,
    fwd_winner' = 1,
    fwd_addr' = fwd_addr, double_forward' = double_forward,
    m1_mode' = m1_mode, m2_mode' = m2_mode, scan_race' = scan_race,
  }

  action gc2_cas_busy = all {
    fwd_state == 0,
    fwd_state' = 1,
    fwd_winner' = 2,
    fwd_addr' = fwd_addr, double_forward' = double_forward,
    m1_mode' = m1_mode, m2_mode' = m2_mode, scan_race' = scan_race,
  }

  action gc_release_publish = all {
    fwd_state == 1,
    fwd_state' = 2,
    fwd_addr' = if (fwd_winner == 1) 10 else 20,
    fwd_winner' = fwd_winner, double_forward' = double_forward,
    m1_mode' = m1_mode, m2_mode' = m2_mode, scan_race' = scan_race,
  }

  action stutter_done = all {
    m1_mode == 4, m2_mode == 4, fwd_state == 2,
    m1_mode' = m1_mode, m2_mode' = m2_mode, scan_race' = scan_race,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  action step = any {
    m1_enter_ffi, m1_exit_ffi, m1_self_handshake, coord_claim_m1, coord_finish_m1,
    m2_enter_ffi, m2_self_handshake, coord_claim_m2, coord_finish_m2,
    gc1_cas_busy, gc2_cas_busy, gc_release_publish, stutter_done,
  }

  val inv_no_scan_race = not(scan_race)
  val inv_fwd_linearizable =
    not(double_forward) and
    (fwd_state == 2 implies ((fwd_winner == 1 and fwd_addr == 10) or (fwd_winner == 2 and fwd_addr == 20)))
  val inv_all = inv_no_scan_race and inv_fwd_linearizable

  // Red-team mutants
  action mutant_coord_scans_running_mutator = all {
    m1_mode == 0,
    m1_mode' = 3,
    scan_race' = true,
    m2_mode' = m2_mode,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  action mutant_mutator_exits_ffi_during_coord_scan = all {
    m1_mode == 3,
    m1_mode' = 0,
    scan_race' = true,
    m2_mode' = m2_mode,
    fwd_state' = fwd_state, fwd_winner' = fwd_winner, fwd_addr' = fwd_addr, double_forward' = double_forward,
  }

  action mutant_fwd_overwrite_busy = all {
    fwd_state == 1,
    fwd_winner == 1,
    fwd_winner' = 2,
    double_forward' = true,
    fwd_state' = fwd_state, fwd_addr' = fwd_addr,
    m1_mode' = m1_mode, m2_mode' = m2_mode, scan_race' = scan_race,
  }

  action step_mutant_coord_running = any { step, mutant_coord_scans_running_mutator }
  action step_mutant_ffi_exit_race = any { step, mutant_mutator_exits_ffi_during_coord_scan }
  action step_mutant_fwd_overwrite = any { step, mutant_fwd_overwrite_busy }
}
