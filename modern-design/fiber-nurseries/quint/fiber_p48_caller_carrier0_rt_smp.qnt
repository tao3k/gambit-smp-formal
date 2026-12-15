// Program P48 Formal Model: Zero-Oversubscription Caller-Borrows-Carrier-0
// Persistent fiber-runtime (Tokio block_on / Rayon join / 1:1 M:N pinning):
//   - W >= 2 runtime runs (W - 1) background carriers + 1 caller-borrowable slot 0
//   - Lock-free rt_admit = (in_flight << 1) | closed pins runtime lifetime while
//     Caller 0 is active (zero UAF vs concurrent fiber-runtime-shutdown!)
//   - SEQ_CST Dekker between Worker k (done := 1; wake_all) and Caller 0
//     (park_armed := 1; check done) guarantees zero lost wakeups
//   - Detach flushes lifo0 -> dq0 before releasing caller_slot (zero orphans)
module fiber_p48_caller_carrier0_rt_smp {
  // Runtime lifecycle & admission state
  var rt_closed: bool
  var in_flight: int        // active block-on / spawn admissions
  var bg_carriers: int      // W - 1 = 3 background workers (for W = 4)
  var caller_slot: int      // 0=FREE, 1=BORROWED (by caller 1)
  var shutdown_phase: int   // 0=OPEN, 1=SEALED, 2=DRAINED, 3=DESTROYED

  // Caller 1 (borrows Carrier 0) + root thunk execution state
  var c1_phase: int         // 0=IDLE, 1=ADMITTED, 2=RUNNING, 3=PARKED, 4=DETACHING, 5=DONE
  var c1_done: int          // 0=PENDING, 1=OK
  var c1_wake_all: bool     // parker_wake_all sent after c1_done=1
  var lifo0: int            // tasks in wctx[0].lifo
  var dq0: int              // tasks in deques[0]

  // Concurrent Caller 2 (falls back to global-q when caller_slot == 1)
  var c2_phase: int         // 0=IDLE, 1=ADMITTED_FALLBACK, 2=DONE

  action init = all {
    rt_closed' = false,
    in_flight' = 0,
    bg_carriers' = 3,
    caller_slot' = 0,
    shutdown_phase' = 0,
    c1_phase' = 0,
    c1_done' = 0,
    c1_wake_all' = false,
    lifo0' = 0,
    dq0' = 0,
    c2_phase' = 0,
  }

  // Caller 1 admits (rt_admit += 2 if !closed) and CAS borrows caller_slot 0 -> 1
  action c1_admit_and_borrow = all {
    c1_phase == 0,
    not(rt_closed),
    caller_slot == 0,
    in_flight' = in_flight + 1,
    caller_slot' = 1,
    c1_phase' = 2,
    c1_done' = 0,
    c1_wake_all' = false,
    lifo0' = 1, // spawns 1 local child into lifo0
    rt_closed' = rt_closed, bg_carriers' = bg_carriers,
    shutdown_phase' = shutdown_phase, dq0' = dq0, c2_phase' = c2_phase,
  }

  // Caller 1 enters park (Dekker: checks c1_done after arming park)
  action c1_try_park = all {
    c1_phase == 2,
    if (c1_done != 0) {
      c1_phase' = 4
    } else {
      c1_phase' = 3
    },
    rt_closed' = rt_closed, in_flight' = in_flight, bg_carriers' = bg_carriers,
    caller_slot' = caller_slot, shutdown_phase' = shutdown_phase,
    c1_done' = c1_done, c1_wake_all' = c1_wake_all,
    lifo0' = lifo0, dq0' = dq0, c2_phase' = c2_phase,
  }

  // Worker k completes c1's root thunk (migrated via work-stealing): sets c1_done=1 + wake_all
  action worker_finish_c1_thunk = all {
    (c1_phase == 2 or c1_phase == 3),
    c1_done == 0,
    c1_done' = 1,
    c1_wake_all' = true,
    rt_closed' = rt_closed, in_flight' = in_flight, bg_carriers' = bg_carriers,
    caller_slot' = caller_slot, shutdown_phase' = shutdown_phase,
    c1_phase' = c1_phase, lifo0' = lifo0, dq0' = dq0, c2_phase' = c2_phase,
  }

  // Caller 1 wakes from park on c1_wake_all and transitions to DETACHING
  action c1_wake_from_park = all {
    c1_phase == 3,
    c1_wake_all,
    c1_phase' = 4,
    rt_closed' = rt_closed, in_flight' = in_flight, bg_carriers' = bg_carriers,
    caller_slot' = caller_slot, shutdown_phase' = shutdown_phase,
    c1_done' = c1_done, c1_wake_all' = c1_wake_all,
    lifo0' = lifo0, dq0' = dq0, c2_phase' = c2_phase,
  }

  // Caller 1 detaches: flushes lifo0 -> dq0, releases caller_slot 1 -> 0, decrements in_flight
  action c1_detach = all {
    c1_phase == 4,
    dq0' = dq0 + lifo0,
    lifo0' = 0,
    caller_slot' = 0,
    in_flight' = in_flight - 1,
    c1_phase' = 5,
    rt_closed' = rt_closed, bg_carriers' = bg_carriers,
    shutdown_phase' = shutdown_phase, c1_done' = c1_done,
    c1_wake_all' = c1_wake_all, c2_phase' = c2_phase,
  }

  // Concurrent Caller 2 sees caller_slot == 1 -> admits via safe global-q fallback (never touches slot 0)
  action c2_admit_fallback = all {
    c2_phase == 0,
    not(rt_closed),
    caller_slot == 1,
    in_flight' = in_flight + 1,
    c2_phase' = 1,
    rt_closed' = rt_closed, bg_carriers' = bg_carriers,
    caller_slot' = caller_slot, shutdown_phase' = shutdown_phase,
    c1_phase' = c1_phase, c1_done' = c1_done, c1_wake_all' = c1_wake_all,
    lifo0' = lifo0, dq0' = dq0,
  }

  action c2_finish_fallback = all {
    c2_phase == 1,
    in_flight' = in_flight - 1,
    c2_phase' = 2,
    rt_closed' = rt_closed, bg_carriers' = bg_carriers,
    caller_slot' = caller_slot, shutdown_phase' = shutdown_phase,
    c1_phase' = c1_phase, c1_done' = c1_done, c1_wake_all' = c1_wake_all,
    lifo0' = lifo0, dq0' = dq0,
  }

  // Background worker steals remaining task from dq0
  action bg_steal_dq0 = all {
    dq0 > 0,
    shutdown_phase < 3,
    dq0' = dq0 - 1,
    rt_closed' = rt_closed, in_flight' = in_flight, bg_carriers' = bg_carriers,
    caller_slot' = caller_slot, shutdown_phase' = shutdown_phase,
    c1_phase' = c1_phase, c1_done' = c1_done, c1_wake_all' = c1_wake_all,
    lifo0' = lifo0, c2_phase' = c2_phase,
  }

  // Shutdown Step 1: seal rt_closed = true
  action shutdown_seal = all {
    shutdown_phase == 0,
    rt_closed' = true,
    shutdown_phase' = 1,
    in_flight' = in_flight, bg_carriers' = bg_carriers,
    caller_slot' = caller_slot, c1_phase' = c1_phase, c1_done' = c1_done,
    c1_wake_all' = c1_wake_all, lifo0' = lifo0, dq0' = dq0, c2_phase' = c2_phase,
  }

  // Shutdown Step 2: wait until in_flight == 0 (implies caller_slot == 0!) and dq0 == 0
  action shutdown_drain_and_destroy = all {
    shutdown_phase == 1,
    in_flight == 0,
    dq0 == 0,
    shutdown_phase' = 3,
    bg_carriers' = 0,
    rt_closed' = rt_closed, in_flight' = in_flight,
    caller_slot' = caller_slot, c1_phase' = c1_phase, c1_done' = c1_done,
    c1_wake_all' = c1_wake_all, lifo0' = lifo0, dq0' = dq0, c2_phase' = c2_phase,
  }

  action stutter = all {
    rt_closed' = rt_closed, in_flight' = in_flight, bg_carriers' = bg_carriers,
    caller_slot' = caller_slot, shutdown_phase' = shutdown_phase,
    c1_phase' = c1_phase, c1_done' = c1_done, c1_wake_all' = c1_wake_all,
    lifo0' = lifo0, dq0' = dq0, c2_phase' = c2_phase,
  }

  action step = any {
    c1_admit_and_borrow,
    c1_try_park,
    worker_finish_c1_thunk,
    c1_wake_from_park,
    c1_detach,
    c2_admit_fallback,
    c2_finish_fallback,
    bg_steal_dq0,
    shutdown_seal,
    shutdown_drain_and_destroy,
    stutter,
  }

  // I1: Zero oversubscription: total active carriers <= W (4) at every state!
  val inv_no_oversub = (bg_carriers + caller_slot) <= 4

  // I2: Zero UAF on shutdown: runtime NEVER destroyed while caller_slot borrowed or in_flight > 0
  val inv_no_uaf_shutdown =
    (shutdown_phase == 3) implies (caller_slot == 0 and in_flight == 0 and lifo0 == 0 and dq0 == 0)

  // I3: Active caller_slot always pinned by in_flight >= 1
  val inv_admit_pins_caller = (caller_slot == 1) implies (in_flight >= 1)

  // I4: Zero lost caller wakeup: if Caller 0 is parked and done != 0, wake_all MUST be set
  val inv_no_lost_caller_wake =
    (c1_phase == 3 and c1_done != 0) implies c1_wake_all

  // I5: Zero orphaned tasks on detach: caller_slot == 0 implies lifo0 == 0
  val inv_no_orphaned_lifo = (caller_slot == 0) implies (lifo0 == 0)

  val inv_all = and {
    inv_no_oversub,
    inv_no_uaf_shutdown,
    inv_admit_pins_caller,
    inv_no_lost_caller_wake,
    inv_no_orphaned_lifo,
  }
}
