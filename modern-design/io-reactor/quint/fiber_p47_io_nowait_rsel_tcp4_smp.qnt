// P47-v2 Formal Model: Fused C r-sel-fast 4-State Batch Dispatch + Fused C
// 1..4 TCP Select Registration/Unregistration with Prefix Rollback & Co-Resident
// has_waiter Preservation + Close-vs-Register Stripe Serialization.
module fiber_p47_io_nowait_rsel_tcp4_smp {
  // Two TCP FDs (0 and 1) being multiplexed by one select fiber,
  // plus a co-resident direct reader (r-fast) optionally parked on FD 0.
  var r_gen0: int
  var r_gen1: int
  var seen0: int
  var seen1: int
  var closed0: bool
  var closed1: bool
  var rfast0: bool       // co-resident direct reader in slot0[6]
  var rsel0: bool        // select entry linked in slot0[8]
  var rsel1: bool        // select entry linked in slot1[8]
  var has_waiter0: bool  // C-slab has_waiter bit 0 for FD 0
  var has_waiter1: bool  // C-slab has_waiter bit 0 for FD 1

  // Select fiber 4-state protocol: 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL
  var sel_state: int
  // Select phase: 0=idle/poll, 1=reg0_done, 2=reg_all_done, 3=parked, 4=aborted_done, 5=woken_done
  var sel_phase: int
  var sel_woken_cnt: int

  // Producer / kernel readiness flags
  var ev0_pending: bool
  var ev1_pending: bool

  action init = all {
    r_gen0' = 0,
    r_gen1' = 0,
    seen0' = 0,
    seen1' = 0,
    closed0' = false,
    closed1' = false,
    rfast0' = true,       // co-resident direct reader active on FD 0!
    rsel0' = false,
    rsel1' = false,
    has_waiter0' = true,
    has_waiter1' = false,
    sel_state' = 0,
    sel_phase' = 0,
    sel_woken_cnt' = 0,
    ev0_pending' = false,
    ev1_pending' = false,
  }

  // Producer makes FD 0 readable (increments r_gen0; sets ev0_pending if has_waiter0)
  action prod_fd0 = all {
    not(ev0_pending),
    not(closed0),
    r_gen0 < 2,
    r_gen0' = r_gen0 + 1,
    ev0_pending' = has_waiter0,
    r_gen1' = r_gen1, seen0' = seen0, seen1' = seen1,
    closed0' = closed0, closed1' = closed1,
    rfast0' = rfast0, rsel0' = rsel0, rsel1' = rsel1,
    has_waiter0' = has_waiter0, has_waiter1' = has_waiter1,
    sel_state' = sel_state, sel_phase' = sel_phase,
    sel_woken_cnt' = sel_woken_cnt, ev1_pending' = ev1_pending,
  }

  // Producer makes FD 1 readable (increments r_gen1; sets ev1_pending if has_waiter1)
  action prod_fd1 = all {
    not(ev1_pending),
    not(closed1),
    r_gen1 < 2,
    r_gen1' = r_gen1 + 1,
    ev1_pending' = has_waiter1,
    r_gen0' = r_gen0, seen0' = seen0, seen1' = seen1,
    closed0' = closed0, closed1' = closed1,
    rfast0' = rfast0, rsel0' = rsel0, rsel1' = rsel1,
    has_waiter0' = has_waiter0, has_waiter1' = has_waiter1,
    sel_state' = sel_state, sel_phase' = sel_phase,
    sel_woken_cnt' = sel_woken_cnt, ev0_pending' = ev0_pending,
  }

  // Fused C %io-sel-reg-tcp4-c! step 0: register FD 0 under stripe lock
  action sel_reg_fd0 = all {
    sel_phase == 0,
    if (closed0 or r_gen0 != seen0) {
      // Early abort before linking FD 0; co-resident rfast0 keeps has_waiter0 true!
      all {
        sel_phase' = 4,
        sel_state' = 3,
        rsel0' = false,
        has_waiter0' = rfast0,
      }
    } else {
      all {
        sel_phase' = 1,
        sel_state' = sel_state,
        rsel0' = true,
        has_waiter0' = true,
      }
    },
    r_gen0' = r_gen0, r_gen1' = r_gen1, seen0' = seen0, seen1' = seen1,
    closed0' = closed0, closed1' = closed1, rfast0' = rfast0, rsel1' = rsel1,
    has_waiter1' = has_waiter1, sel_woken_cnt' = sel_woken_cnt,
    ev0_pending' = ev0_pending, ev1_pending' = ev1_pending,
  }

  // Fused C %io-sel-reg-tcp4-c! step 1: register FD 1 under stripe lock (or rollback FD 0!)
  action sel_reg_fd1 = all {
    sel_phase == 1,
    if (closed1 or r_gen1 != seen1) {
      // Early abort on FD 1: roll back prefix FD 0 while preserving co-resident rfast0!
      all {
        sel_phase' = 4,
        sel_state' = if (sel_state == 0) 3 else sel_state,
        rsel0' = false,
        rsel1' = false,
        has_waiter0' = rfast0,
        has_waiter1' = false,
      }
    } else {
      all {
        sel_phase' = 2,
        sel_state' = sel_state,
        rsel0' = rsel0,
        rsel1' = true,
        has_waiter0' = has_waiter0,
        has_waiter1' = true,
      }
    },
    r_gen0' = r_gen0, r_gen1' = r_gen1, seen0' = seen0, seen1' = seen1,
    closed0' = closed0, closed1' = closed1, rfast0' = rfast0,
    sel_woken_cnt' = sel_woken_cnt,
    ev0_pending' = ev0_pending, ev1_pending' = ev1_pending,
  }

  // Select fiber CAS(0 -> 1) to commit park, or abort & fused C unregister on EARLY_SIGNAL (3)
  action sel_commit_park = all {
    sel_phase == 2,
    if (sel_state == 0) {
      all {
        sel_state' = 1,
        sel_phase' = 3,
        rsel0' = rsel0,
        rsel1' = rsel1,
        has_waiter0' = has_waiter0,
        has_waiter1' = has_waiter1,
      }
    } else {
      // Early signal observed -> fused C unreg clears rsel0/rsel1, preserves rfast0!
      all {
        sel_state' = sel_state,
        sel_phase' = 4,
        rsel0' = false,
        rsel1' = false,
        has_waiter0' = rfast0,
        has_waiter1' = false,
      }
    },
    r_gen0' = r_gen0, r_gen1' = r_gen1, seen0' = seen0, seen1' = seen1,
    closed0' = closed0, closed1' = closed1, rfast0' = rfast0,
    sel_woken_cnt' = sel_woken_cnt,
    ev0_pending' = ev0_pending, ev1_pending' = ev1_pending,
  }

  // Fused C %io-dispatch-batch-fast-c! dispatches FD 0 (pops rfast0 + rsel0, claims 4-state)
  action dispatch_fd0 = all {
    ev0_pending,
    ev0_pending' = false,
    rfast0' = false,
    rsel0' = false,
    has_waiter0' = false,
    sel_state' = if (rsel0) (if (sel_state == 1) 2 else if (sel_state == 0) 3 else sel_state) else sel_state,
    sel_woken_cnt' = if (rsel0 and sel_state == 1) sel_woken_cnt + 1 else sel_woken_cnt,
    sel_phase' = if (rsel0 and sel_state == 1) 5 else sel_phase,
    r_gen0' = r_gen0, r_gen1' = r_gen1, seen0' = seen0, seen1' = seen1,
    closed0' = closed0, closed1' = closed1, rsel1' = rsel1,
    has_waiter1' = has_waiter1, ev1_pending' = ev1_pending,
  }

  // Fused C %io-dispatch-batch-fast-c! dispatches FD 1 (pops rsel1, claims 4-state)
  action dispatch_fd1 = all {
    ev1_pending,
    ev1_pending' = false,
    rsel1' = false,
    has_waiter1' = false,
    sel_state' = if (rsel1) (if (sel_state == 1) 2 else if (sel_state == 0) 3 else sel_state) else sel_state,
    sel_woken_cnt' = if (rsel1 and sel_state == 1) sel_woken_cnt + 1 else sel_woken_cnt,
    sel_phase' = if (rsel1 and sel_state == 1) 5 else sel_phase,
    r_gen0' = r_gen0, r_gen1' = r_gen1, seen0' = seen0, seen1' = seen1,
    closed0' = closed0, closed1' = closed1, rfast0' = rfast0, rsel0' = rsel0,
    has_waiter0' = has_waiter0, ev0_pending' = ev0_pending,
  }

  // Concurrent close on FD 1 under stripe lock drains rsel1 and claims 4-state
  action close_fd1 = all {
    not(closed1),
    closed1' = true,
    rsel1' = false,
    has_waiter1' = false,
    ev1_pending' = false,
    sel_state' = if (rsel1) (if (sel_state == 1) 2 else if (sel_state == 0) 3 else sel_state) else sel_state,
    sel_woken_cnt' = if (rsel1 and sel_state == 1) sel_woken_cnt + 1 else sel_woken_cnt,
    sel_phase' = if (rsel1 and sel_state == 1) 5 else sel_phase,
    r_gen0' = r_gen0, r_gen1' = r_gen1, seen0' = seen0, seen1' = seen1,
    closed0' = closed0, rfast0' = rfast0, rsel0' = rsel0,
    has_waiter0' = has_waiter0, ev0_pending' = ev0_pending,
  }

  // Post-wake fused C %io-sel-unreg-tcp4-c! cleans remaining linked FDs preserving rfast0
  action sel_post_wake_unreg = all {
    sel_phase == 5,
    rsel0 or rsel1,
    rsel0' = false,
    rsel1' = false,
    has_waiter0' = rfast0,
    has_waiter1' = false,
    r_gen0' = r_gen0, r_gen1' = r_gen1, seen0' = seen0, seen1' = seen1,
    closed0' = closed0, closed1' = closed1, rfast0' = rfast0,
    sel_state' = sel_state, sel_phase' = sel_phase,
    sel_woken_cnt' = sel_woken_cnt,
    ev0_pending' = ev0_pending, ev1_pending' = ev1_pending,
  }

  action stutter = all {
    r_gen0' = r_gen0, r_gen1' = r_gen1, seen0' = seen0, seen1' = seen1,
    closed0' = closed0, closed1' = closed1, rfast0' = rfast0,
    rsel0' = rsel0, rsel1' = rsel1,
    has_waiter0' = has_waiter0, has_waiter1' = has_waiter1,
    sel_state' = sel_state, sel_phase' = sel_phase,
    sel_woken_cnt' = sel_woken_cnt,
    ev0_pending' = ev0_pending, ev1_pending' = ev1_pending,
  }

  action step = any {
    prod_fd0,
    prod_fd1,
    sel_reg_fd0,
    sel_reg_fd1,
    sel_commit_park,
    dispatch_fd0,
    dispatch_fd1,
    close_fd1,
    sel_post_wake_unreg,
    stutter,
  }

  // I1: Select fiber woken at most once (zero double-wake across FD0, FD1, close)
  val inv_exact_once_wake = sel_woken_cnt <= 1

  // I2: Co-resident rfast0 ALWAYS retains has_waiter0 = true (never cleared by select rollback/unreg)
  val inv_coresident_waiter_preserved = rfast0 implies has_waiter0

  // I3: Every linked rsel slot implies its has_waiter bit is set
  val inv_linked_implies_has_waiter = (rsel0 implies has_waiter0) and (rsel1 implies has_waiter1)

  // I4: No lost wakeup: if select is PARKED (phase=3, state=1) and either FD became ready or closed,
  //     a pending dispatch event MUST exist to wake it
  val inv_no_lost_wake =
    (sel_phase == 3 and sel_state == 1) implies (
      (r_gen0 > seen0 implies ev0_pending) and
      (r_gen1 > seen1 implies ev1_pending) and
      not(closed0) and not(closed1)
    )

  // I5: Valid 4-state domain
  val inv_state_domain = sel_state >= 0 and sel_state <= 3

  val inv_all = and {
    inv_exact_once_wake,
    inv_coresident_waiter_preserved,
    inv_linked_implies_has_waiter,
    inv_no_lost_wake,
    inv_state_domain,
  }
}
