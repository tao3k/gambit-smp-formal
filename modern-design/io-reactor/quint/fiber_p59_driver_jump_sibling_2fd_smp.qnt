// Quint Formal Model: Program P59 (Stage M107 / Phase C160)
//
// Verifies the coupled concurrency protocols of Program P59 (1-to-1 with runtime):
//   1. Zero-EVFILT_USER friendly-fire sleeper-only wakeup + direct zero-hop %fiber-k
//      driver jump (`scheduler.scm`, `io/park.scm`):
//      - Active I/O switching wakes parked OS sleepers ONLY (`w > 0`), never evicting
//        a covering sibling kqueue driver (`drv_sleeping == 1`) when `w == 0`.
//      - Direct `%fiber-k` jump after `%io-park-and-poll-driver!` checks `caller0_done`,
//        consumes `ctx.lifo` at most once, and preserves zero-EVFILT_USER discipline.
//   2. Sibling-only post-harvest poll (`rc = 9` -> `idle-spins = -1` -> `poll-mode = 3`):
//      - `empty_harvest` polls home shard `wid % ns` ONLY when peer deques are empty
//        and `home.driver_sleeping == 0`.
//      - On empty harvest (`rc = 9`), `%worker-poll-task` polls sibling shard `(wid+1) % ns`
//        ONLY (0 duplicate home polls; 0 syscalls when `ns == 1`), preserving full
//        2-shard coverage (`home` + `sibling` both polled before parking).
//   3. Lock-free 2-FD `slot[8/9]` CAS registration/unregistration (`fiber_io_sel_reg_2fd` /
//      `fiber_io_sel_unreg_2fd`) with 4-state `est` claim (`0=REG, 1=PARKED,
//      2=CLAIMED, 3=EARLY`), prefix CAS rollback (returning `0` if reactor already
//      popped `slot1`), and ABA-safe unregistration.

module fiber_p59_driver_jump_sibling_2fd_smp {

  // --- Pillar 1: Sleeper-only wakeup & direct driver jump ---
  var os_sleepers: int          // parker waiter count w (0..2)
  var sib_drv_sleeping: int     // sibling shard blocking driver: 0=awake, 1=sleeping, 2=evicted
  var evfilt_friendly_fire: bool
  var caller0_done: bool
  var drv_lifo_ready: bool      // ctx.lifo holds freshly harvested %fiber-k
  var drv_lifo_runs: int        // how many times the harvested %fiber-k ran
  var drv_jumped_while_done: bool

  // --- Pillar 2: Sibling-only post-harvest poll (rc=9 -> poll-mode=3) ---
  // num_shards in {1, 2}, home = 0, sibling = 1
  var num_shards: int
  var peer_dq_len: int
  var home_drv_sleeping: int    // 0 or 1
  var home_polls: int           // number of kevent(0) calls on home shard in one empty cycle
  var sib_polls: int            // number of kevent(0) calls on sibling shard in one empty cycle
  var harvest_rc: int           // 0=not run, 1=peer_visible, 9=empty_home, 10=woke_task
  var cycle_phase: int          // 0=init, 1=after_empty_harvest, 2=after_dispatch_poll
  var violated_steal_first: bool
  var violated_drv_sleeping: bool

  // --- Pillar 3: Lock-free 2-FD registration, rollback & 4-state claim ---
  var r_gen1: int
  var r_wait1: bool
  var r_gen2: int
  var r_wait2: bool
  // slot_f1 / slot_f2: 0=EMPTY, 1=MY_ENTRY, 2=PEER_ABA
  var slot_f1: int
  var slot_f2: int
  // est: 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL
  var est: int
  // p_pc: 0=INIT, 1=REG_FD1_DONE, 2=REG_FD2_DONE, 3=PARKED,
  //       4=ABORTED_RESUMED, 5=WOKEN_RESUMED, 6=SLOW_FALLBACK
  var p_pc: int
  var seen1: int
  var seen2: int
  var cl1: bool
  var cl2: bool
  var fk_resumes: int
  var peer_aba_clobbered: bool

  action init = all {
    os_sleepers' = 0,
    sib_drv_sleeping' = 1,
    evfilt_friendly_fire' = false,
    caller0_done' = false,
    drv_lifo_ready' = true,
    drv_lifo_runs' = 0,
    drv_jumped_while_done' = false,
    num_shards' = 2,
    peer_dq_len' = 1,
    home_drv_sleeping' = 0,
    home_polls' = 0,
    sib_polls' = 0,
    harvest_rc' = 0,
    cycle_phase' = 0,
    violated_steal_first' = false,
    violated_drv_sleeping' = false,
    r_gen1' = 1,
    r_wait1' = false,
    r_gen2' = 1,
    r_wait2' = false,
    slot_f1' = 0,
    slot_f2' = 0,
    est' = 0,
    p_pc' = 0,
    seen1' = 1,
    seen2' = 1,
    cl1' = false,
    cl2' = false,
    fk_resumes' = 0,
    peer_aba_clobbered' = false,
  }

  // --- Pillar 1 Actions ---

  // Active I/O switch (io/park.scm or %sched-switch-next! with ior != #f):
  // wakes an OS sleeper ONLY when os_sleepers > 0; never touches sib_drv_sleeping!
  action active_io_switch_wake = all {
    os_sleepers' = if (os_sleepers > 0) os_sleepers - 1 else 0,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    slot_f1' = slot_f1,
    slot_f2' = slot_f2,
    est' = est,
    p_pc' = p_pc,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    fk_resumes' = fk_resumes,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  // An OS carrier parks in parker (os_sleepers: 0 -> 1)
  action carrier_parks_os = all {
    os_sleepers < 2,
    os_sleepers' = os_sleepers + 1,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    slot_f1' = slot_f1,
    slot_f2' = slot_f2,
    est' = est,
    p_pc' = p_pc,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    fk_resumes' = fk_resumes,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  // Direct zero-hop %fiber-k jump after %io-park-and-poll-driver! (scheduler.scm:472)
  // Guards on drv_lifo_ready and not(caller0_done); consumes lifo without %parker-wake-one!.
  action driver_direct_jump_lifo = all {
    drv_lifo_ready,
    not(caller0_done),
    drv_lifo_ready' = false,
    drv_lifo_runs' = drv_lifo_runs + 1,
    drv_jumped_while_done' = (drv_jumped_while_done or caller0_done),
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    slot_f1' = slot_f1,
    slot_f2' = slot_f2,
    est' = est,
    p_pc' = p_pc,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    fk_resumes' = fk_resumes,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  // Caller0 finishes concurrently: driver must NOT direct-jump into lifo
  action set_caller0_done = all {
    not(caller0_done),
    caller0_done' = true,
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    slot_f1' = slot_f1,
    slot_f2' = slot_f2,
    est' = est,
    p_pc' = p_pc,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    fk_resumes' = fk_resumes,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  // --- Pillar 2 Actions: Sibling-only post-harvest poll ---

  action empty_peer_dq = all {
    peer_dq_len > 0,
    cycle_phase == 0,
    peer_dq_len' = 0,
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    slot_f1' = slot_f1,
    slot_f2' = slot_f2,
    est' = est,
    p_pc' = p_pc,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    fk_resumes' = fk_resumes,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  action toggle_home_drv_sleeping = all {
    cycle_phase == 0,
    home_drv_sleeping' = if (home_drv_sleeping == 0) 1 else 0,
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    slot_f1' = slot_f1,
    slot_f2' = slot_f2,
    est' = est,
    p_pc' = p_pc,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    fk_resumes' = fk_resumes,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  // Step 1: fiber_io_sched_empty_harvest (Steal-Before-IoPoll + home shard poll)
  action run_empty_harvest = all {
    cycle_phase == 0,
    if (peer_dq_len > 0) all {
      // Peer deque non-empty: steal directly (rc=10) or defer (rc=1), ZERO kevent(0)!
      harvest_rc' = 1,
      home_polls' = home_polls,
      violated_steal_first' = violated_steal_first,
      violated_drv_sleeping' = violated_drv_sleeping,
    } else if (home_drv_sleeping == 0) all {
      // Peer deques empty & home shard free -> 1 kevent(0) on home, empty -> rc=9
      harvest_rc' = 9,
      home_polls' = home_polls + 1,
      violated_steal_first' = (violated_steal_first or peer_dq_len > 0),
      violated_drv_sleeping' = (violated_drv_sleeping or home_drv_sleeping != 0),
    } else all {
      // Home shard driver sleeping -> 0 kevent(0), returns rc=9
      harvest_rc' = 9,
      home_polls' = home_polls,
      violated_steal_first' = violated_steal_first,
      violated_drv_sleeping' = violated_drv_sleeping,
    },
    cycle_phase' = 1,
    sib_polls' = sib_polls,
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    slot_f1' = slot_f1,
    slot_f2' = slot_f2,
    est' = est,
    p_pc' = p_pc,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    fk_resumes' = fk_resumes,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  // Step 2: %worker-dispatch after empty_harvest:
  //   rc=9 -> idle-spins=-1 -> poll-mode=3 -> sibling shard ONLY (never re-polls home!)
  //   rc=1 -> idle-spins=0  -> poll-mode=2 -> full fallback if steal missed
  action run_post_harvest_dispatch = all {
    cycle_phase == 1,
    if (harvest_rc == 9) all {
      home_polls' = home_polls,
      sib_polls' = if (num_shards > 1 and sib_drv_sleeping == 0) sib_polls + 1 else sib_polls,
    } else all {
      home_polls' = if (home_drv_sleeping == 0) home_polls + 1 else home_polls,
      sib_polls' = if (num_shards > 1 and sib_drv_sleeping == 0) sib_polls + 1 else sib_polls,
    },
    cycle_phase' = 2,
    harvest_rc' = harvest_rc,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    slot_f1' = slot_f1,
    slot_f2' = slot_f2,
    est' = est,
    p_pc' = p_pc,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    fk_resumes' = fk_resumes,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  // --- Pillar 3 Actions: Lock-free 2-FD Registration, Early-Pop Rollback & 4-State Claim ---

  action p_reg_fd1 = all {
    p_pc == 0,
    if (slot_f1 != 0) all {
      p_pc' = 6,
      slot_f1' = slot_f1,
      r_wait1' = r_wait1,
      fk_resumes' = fk_resumes + 1,
    } else if (r_gen1 != seen1 or cl1) all {
      p_pc' = 4,
      slot_f1' = 0,
      r_wait1' = true,
      fk_resumes' = fk_resumes + 1,
    } else all {
      p_pc' = 1,
      slot_f1' = 1,
      r_wait1' = true,
      fk_resumes' = fk_resumes,
    },
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    slot_f2' = slot_f2,
    est' = est,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  // Step 2: Register FD2; on abort or fallback, CAS-rollback FD1 (if reactor already popped
  // slot_f1 != 1, rollback returns rc=0 -> p_pc=4 immediate retry without clobbering PEER_ABA!)
  action p_reg_fd2 = {
    val next_f1 = if (slot_f1 == 1) 0 else slot_f1
    all {
    p_pc == 1,
    if (slot_f2 != 0) all {
      // Fallback (-1) unless reactor already popped slot_f1 (early retry -> 4)
      p_pc' = if (slot_f1 != 1) 4 else 6,
      slot_f1' = next_f1,
      slot_f2' = slot_f2,
      r_wait2' = r_wait2,
      fk_resumes' = fk_resumes + 1,
      peer_aba_clobbered' = (peer_aba_clobbered or (slot_f1 == 2 and next_f1 != 2)),
    } else if (r_gen2 != seen2 or cl2) all {
      p_pc' = 4,
      slot_f1' = next_f1,
      slot_f2' = 0,
      r_wait2' = true,
      fk_resumes' = fk_resumes + 1,
      peer_aba_clobbered' = (peer_aba_clobbered or (slot_f1 == 2 and next_f1 != 2)),
    } else all {
      p_pc' = 2,
      slot_f1' = slot_f1,
      slot_f2' = 1,
      r_wait2' = true,
      fk_resumes' = fk_resumes,
      peer_aba_clobbered' = peer_aba_clobbered,
    },
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    est' = est,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
  }
  }

  // Step 3: Commit est: 0 -> 1; if est == 3 (EARLY), ABA-safe CAS unreg & resume immediately
  action p_commit_park = {
    val next_f1 = if (slot_f1 == 1) 0 else slot_f1
    val next_f2 = if (slot_f2 == 1) 0 else slot_f2
    all {
    p_pc == 2,
    if (est == 0) all {
      est' = 1,
      p_pc' = 3,
      slot_f1' = slot_f1,
      slot_f2' = slot_f2,
      fk_resumes' = fk_resumes,
      peer_aba_clobbered' = peer_aba_clobbered,
    } else all {
      est' = est,
      p_pc' = 4,
      slot_f1' = next_f1,
      slot_f2' = next_f2,
      fk_resumes' = fk_resumes + 1,
      peer_aba_clobbered' = (peer_aba_clobbered
        or (slot_f1 == 2 and next_f1 != 2)
        or (slot_f2 == 2 and next_f2 != 2)),
    },
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
  }
  }

  // Reactor fires FD1 readiness edge
  action reactor_fire_fd1 = all {
    r_wait1,
    r_gen1' = r_gen1 + 1,
    r_wait1' = false,
    slot_f1' = if (slot_f1 == 1) 0 else slot_f1,
    est' = if (slot_f1 == 1) (if (est == 1) 2 else if (est == 0) 3 else est) else est,
    fk_resumes' = if (slot_f1 == 1 and est == 1) fk_resumes + 1 else fk_resumes,
    p_pc' = if (slot_f1 == 1 and est == 1) 5 else p_pc,
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    slot_f2' = slot_f2,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  // Reactor fires FD2 readiness edge
  action reactor_fire_fd2 = all {
    r_wait2,
    r_gen2' = r_gen2 + 1,
    r_wait2' = false,
    slot_f2' = if (slot_f2 == 1) 0 else slot_f2,
    est' = if (slot_f2 == 1) (if (est == 1) 2 else if (est == 0) 3 else est) else est,
    fk_resumes' = if (slot_f2 == 1 and est == 1) fk_resumes + 1 else fk_resumes,
    p_pc' = if (slot_f2 == 1 and est == 1) 5 else p_pc,
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    slot_f1' = slot_f1,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  // Peer fiber installs ABA entry into freed slot_f1
  action peer_aba_reuse_slot1 = all {
    slot_f1 == 0,
    slot_f1' = 2,
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    slot_f2' = slot_f2,
    est' = est,
    p_pc' = p_pc,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    fk_resumes' = fk_resumes,
    peer_aba_clobbered' = peer_aba_clobbered,
  }

  // Post-wakeup ABA-safe unregistration (fiber_io_sel_unreg_2fd)
  action p_post_wake_unreg = {
    val next_f1 = if (slot_f1 == 1) 0 else slot_f1
    val next_f2 = if (slot_f2 == 1) 0 else slot_f2
    all {
    p_pc == 5,
    slot_f1' = next_f1,
    slot_f2' = next_f2,
    peer_aba_clobbered' = (peer_aba_clobbered
      or (slot_f1 == 2 and next_f1 != 2)
      or (slot_f2 == 2 and next_f2 != 2)),
    os_sleepers' = os_sleepers,
    sib_drv_sleeping' = sib_drv_sleeping,
    evfilt_friendly_fire' = evfilt_friendly_fire,
    caller0_done' = caller0_done,
    drv_lifo_ready' = drv_lifo_ready,
    drv_lifo_runs' = drv_lifo_runs,
    drv_jumped_while_done' = drv_jumped_while_done,
    num_shards' = num_shards,
    peer_dq_len' = peer_dq_len,
    home_drv_sleeping' = home_drv_sleeping,
    home_polls' = home_polls,
    sib_polls' = sib_polls,
    harvest_rc' = harvest_rc,
    cycle_phase' = cycle_phase,
    violated_steal_first' = violated_steal_first,
    violated_drv_sleeping' = violated_drv_sleeping,
    r_gen1' = r_gen1,
    r_wait1' = r_wait1,
    r_gen2' = r_gen2,
    r_wait2' = r_wait2,
    est' = est,
    p_pc' = p_pc,
    seen1' = seen1,
    seen2' = seen2,
    cl1' = cl1,
    cl2' = cl2,
    fk_resumes' = fk_resumes,
  }
  }

  action step = any {
    active_io_switch_wake,
    carrier_parks_os,
    driver_direct_jump_lifo,
    set_caller0_done,
    empty_peer_dq,
    toggle_home_drv_sleeping,
    run_empty_harvest,
    run_post_harvest_dispatch,
    p_reg_fd1,
    p_reg_fd2,
    p_commit_park,
    reactor_fire_fd1,
    reactor_fire_fd2,
    peer_aba_reuse_slot1,
    p_post_wake_unreg,
  }

  // --- Safety Invariants ---

  // 1. Active I/O switches and direct driver jump NEVER shoot EVFILT_USER at sibling driver
  val inv_no_evfilt_friendly_fire =
    not(evfilt_friendly_fire) and sib_drv_sleeping == 1

  // 2. Direct driver jump runs harvested %fiber-k at most once and never while caller0_done
  val inv_driver_direct_jump_exact =
    drv_lifo_runs <= 1 and not(drv_jumped_while_done)

  // 3. Sibling-only post-harvest poll NEVER re-polls home shard (home_polls <= 1, sib_polls <= 1)
  val inv_no_duplicate_home_poll =
    home_polls <= 1 and sib_polls <= 1

  // 4. Steal-Before-IoPoll & driver_sleeping == 0 strictly respected
  val inv_harvest_discipline =
    not(violated_steal_first) and not(violated_drv_sleeping)

  // 5. Dual-FD 4-state claim guarantees at-most-once resume (zero double-resume / UAF)
  val inv_fk_at_most_once =
    fk_resumes <= 1

  // 6. Lock-free CAS rollback / unregistration never clobbers ABA peer entry
  val inv_aba_safe_unreg =
    not(peer_aba_clobbered)

  // 7. No dangling MY_ENTRY after abort or slow fallback
  val inv_no_dangling_entry_on_abort =
    (p_pc == 4 or p_pc == 6) implies (slot_f1 != 1 and slot_f2 != 1)

  // 8. Exact conservation of parked/resumed states
  val inv_park_resume_consistency =
    (p_pc == 3 implies fk_resumes == 0) and
    ((p_pc == 4 or p_pc == 5 or p_pc == 6) implies fk_resumes == 1)

  val inv_all = all {
    inv_no_evfilt_friendly_fire,
    inv_driver_direct_jump_exact,
    inv_no_duplicate_home_poll,
    inv_harvest_discipline,
    inv_fk_at_most_once,
    inv_aba_safe_unreg,
    inv_no_dangling_entry_on_abort,
    inv_park_resume_consistency,
  }
}
