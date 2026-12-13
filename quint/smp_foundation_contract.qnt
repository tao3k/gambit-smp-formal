// Bounded formal model for SMP configuration contract, multi-VM global cell
// binding (3 VMs), thread pstate attach/detach safety (4 processors), and
// 3-thread concurrent atomic debug_settings CAS RMW (disjoint bits 1, 2, 4).
module smp_foundation_contract {
  // --- 1. Configure flag contract ---
  var smp_opt: str
  var mtv_opt: str
  var decided: bool
  var accepted: bool
  var threaded_vm: bool
  var max_processors: int

  // --- 2. Thread pstate attach/detach & affinity safety (0=NULL, 1..4=valid) ---
  var tls_pstate: int
  var null_deref: bool

  // --- 3. Multi-VM global cell supply ownership (VMs 1, 2, 3) ---
  var vm_cell: int -> int
  var active_vm: int
  var wrong_vm_write: bool

  // --- 4. Concurrent 3-thread debug_settings atomic CAS RMW (bits 1, 2, 4) ---
  var dbg_settings: int
  var t1_done: bool
  var t2_done: bool
  var t3_done: bool
  var t1_read: int
  var t2_read: int
  var t3_read: int
  var t1_stage: int
  var t2_stage: int
  var t3_stage: int

  action init = all {
    smp_opt' = "default",
    mtv_opt' = "default",
    decided' = false,
    accepted' = false,
    threaded_vm' = false,
    max_processors' = 1,
    tls_pstate' = 0,
    null_deref' = false,
    vm_cell' = Map(1 -> 0, 2 -> 0, 3 -> 0),
    active_vm' = 1,
    wrong_vm_write' = false,
    dbg_settings' = 0,
    t1_done' = false,
    t2_done' = false,
    t3_done' = false,
    t1_read' = 0,
    t2_read' = 0,
    t3_read' = 0,
    t1_stage' = 0,
    t2_stage' = 0,
    t3_stage' = 0,
  }

  action configure_step = {
    nondet s = Set("default", "enable", "disable").oneOf()
    nondet m = Set("default", "enable", "disable").oneOf()
    val reject = (s == "enable" and m == "disable")
    val tv = (m == "enable") or (s == "enable" and m == "default")
    all {
      not(decided),
      smp_opt' = s, mtv_opt' = m, decided' = true, accepted' = not(reject),
      threaded_vm' = if (reject) false else tv,
      max_processors' = if (reject or not(tv)) 1 else 64,
      tls_pstate' = tls_pstate, null_deref' = null_deref,
      vm_cell' = vm_cell, active_vm' = active_vm, wrong_vm_write' = wrong_vm_write,
      dbg_settings' = dbg_settings,
      t1_done' = t1_done, t2_done' = t2_done, t3_done' = t3_done,
      t1_read' = t1_read, t2_read' = t2_read, t3_read' = t3_read,
      t1_stage' = t1_stage, t2_stage' = t2_stage, t3_stage' = t3_stage,
    }
  }

  action thread_set_pstate_step = {
    nondet ps = Set(0, 1, 2, 3, 4).oneOf()
    all {
      tls_pstate' = ps,
      null_deref' = null_deref,
      smp_opt' = smp_opt, mtv_opt' = mtv_opt, decided' = decided, accepted' = accepted,
      threaded_vm' = threaded_vm, max_processors' = max_processors,
      vm_cell' = vm_cell, active_vm' = active_vm, wrong_vm_write' = wrong_vm_write,
      dbg_settings' = dbg_settings,
      t1_done' = t1_done, t2_done' = t2_done, t3_done' = t3_done,
      t1_read' = t1_read, t2_read' = t2_read, t3_read' = t3_read,
      t1_stage' = t1_stage, t2_stage' = t2_stage, t3_stage' = t3_stage,
    }
  }

  action make_global_supply_step = {
    nondet v = Set(1, 2, 3).oneOf()
    val cur = vm_cell.get(v)
    all {
      active_vm' = v,
      vm_cell' = if (cur == 0) vm_cell.set(v, 1) else vm_cell,
      wrong_vm_write' = wrong_vm_write,
      smp_opt' = smp_opt, mtv_opt' = mtv_opt, decided' = decided, accepted' = accepted,
      threaded_vm' = threaded_vm, max_processors' = max_processors,
      tls_pstate' = tls_pstate, null_deref' = null_deref,
      dbg_settings' = dbg_settings,
      t1_done' = t1_done, t2_done' = t2_done, t3_done' = t3_done,
      t1_read' = t1_read, t2_read' = t2_read, t3_read' = t3_read,
      t1_stage' = t1_stage, t2_stage' = t2_stage, t3_stage' = t3_stage,
    }
  }

  // Thread 1 CAS loop setting bit 1
  action t1_load = all {
    t1_stage == 0,
    t1_read' = dbg_settings, t1_stage' = 1,
    t1_done' = t1_done, t2_done' = t2_done, t3_done' = t3_done,
    t2_read' = t2_read, t3_read' = t3_read, t2_stage' = t2_stage, t3_stage' = t3_stage,
    dbg_settings' = dbg_settings,
    smp_opt' = smp_opt, mtv_opt' = mtv_opt, decided' = decided, accepted' = accepted,
    threaded_vm' = threaded_vm, max_processors' = max_processors,
    tls_pstate' = tls_pstate, null_deref' = null_deref,
    vm_cell' = vm_cell, active_vm' = active_vm, wrong_vm_write' = wrong_vm_write,
  }

  action t1_cas = {
    val next_val = if (t1_read % 2 == 0) t1_read + 1 else t1_read
    val ok = (dbg_settings == t1_read)
    all {
      t1_stage == 1,
      dbg_settings' = if (ok) next_val else dbg_settings,
      t1_stage' = if (ok) 2 else 0,
      t1_done' = if (ok) true else t1_done,
      t1_read' = t1_read,
      t2_done' = t2_done, t3_done' = t3_done, t2_read' = t2_read, t3_read' = t3_read,
      t2_stage' = t2_stage, t3_stage' = t3_stage,
      smp_opt' = smp_opt, mtv_opt' = mtv_opt, decided' = decided, accepted' = accepted,
      threaded_vm' = threaded_vm, max_processors' = max_processors,
      tls_pstate' = tls_pstate, null_deref' = null_deref,
      vm_cell' = vm_cell, active_vm' = active_vm, wrong_vm_write' = wrong_vm_write,
    }
  }

  // Thread 2 CAS loop setting bit 2
  action t2_load = all {
    t2_stage == 0,
    t2_read' = dbg_settings, t2_stage' = 1,
    t1_done' = t1_done, t2_done' = t2_done, t3_done' = t3_done,
    t1_read' = t1_read, t3_read' = t3_read, t1_stage' = t1_stage, t3_stage' = t3_stage,
    dbg_settings' = dbg_settings,
    smp_opt' = smp_opt, mtv_opt' = mtv_opt, decided' = decided, accepted' = accepted,
    threaded_vm' = threaded_vm, max_processors' = max_processors,
    tls_pstate' = tls_pstate, null_deref' = null_deref,
    vm_cell' = vm_cell, active_vm' = active_vm, wrong_vm_write' = wrong_vm_write,
  }

  action t2_cas = {
    val next_val = if ((t2_read / 2) % 2 == 0) t2_read + 2 else t2_read
    val ok = (dbg_settings == t2_read)
    all {
      t2_stage == 1,
      dbg_settings' = if (ok) next_val else dbg_settings,
      t2_stage' = if (ok) 2 else 0,
      t2_done' = if (ok) true else t2_done,
      t2_read' = t2_read,
      t1_done' = t1_done, t3_done' = t3_done, t1_read' = t1_read, t3_read' = t3_read,
      t1_stage' = t1_stage, t3_stage' = t3_stage,
      smp_opt' = smp_opt, mtv_opt' = mtv_opt, decided' = decided, accepted' = accepted,
      threaded_vm' = threaded_vm, max_processors' = max_processors,
      tls_pstate' = tls_pstate, null_deref' = null_deref,
      vm_cell' = vm_cell, active_vm' = active_vm, wrong_vm_write' = wrong_vm_write,
    }
  }

  // Thread 3 CAS loop setting bit 4
  action t3_load = all {
    t3_stage == 0,
    t3_read' = dbg_settings, t3_stage' = 1,
    t1_done' = t1_done, t2_done' = t2_done, t3_done' = t3_done,
    t1_read' = t1_read, t2_read' = t2_read, t1_stage' = t1_stage, t2_stage' = t2_stage,
    dbg_settings' = dbg_settings,
    smp_opt' = smp_opt, mtv_opt' = mtv_opt, decided' = decided, accepted' = accepted,
    threaded_vm' = threaded_vm, max_processors' = max_processors,
    tls_pstate' = tls_pstate, null_deref' = null_deref,
    vm_cell' = vm_cell, active_vm' = active_vm, wrong_vm_write' = wrong_vm_write,
  }

  action t3_cas = {
    val next_val = if ((t3_read / 4) % 2 == 0) t3_read + 4 else t3_read
    val ok = (dbg_settings == t3_read)
    all {
      t3_stage == 1,
      dbg_settings' = if (ok) next_val else dbg_settings,
      t3_stage' = if (ok) 2 else 0,
      t3_done' = if (ok) true else t3_done,
      t3_read' = t3_read,
      t1_done' = t1_done, t2_done' = t2_done, t1_read' = t1_read, t2_read' = t2_read,
      t1_stage' = t1_stage, t2_stage' = t2_stage,
      smp_opt' = smp_opt, mtv_opt' = mtv_opt, decided' = decided, accepted' = accepted,
      threaded_vm' = threaded_vm, max_processors' = max_processors,
      tls_pstate' = tls_pstate, null_deref' = null_deref,
      vm_cell' = vm_cell, active_vm' = active_vm, wrong_vm_write' = wrong_vm_write,
    }
  }

  action step = any {
    configure_step,
    thread_set_pstate_step,
    make_global_supply_step,
    t1_load,
    t1_cas,
    t2_load,
    t2_cas,
    t3_load,
    t3_cas,
  }

  val inv_configure_consistency =
    (decided and accepted and smp_opt == "enable") implies (threaded_vm and max_processors > 1)

  val inv_configure_contradiction_rejected =
    (decided and smp_opt == "enable" and mtv_opt == "disable") implies not(accepted)

  val inv_no_null_pstate_deref = not(null_deref)
  val inv_vm_isolation = not(wrong_vm_write)
  val inv_no_lost_debug_bits =
    (t1_done and t2_done and t3_done) implies (dbg_settings == 7)

  val inv_all = and {
    inv_configure_consistency,
    inv_configure_contradiction_rejected,
    inv_no_null_pstate_deref,
    inv_vm_isolation,
    inv_no_lost_debug_bits,
  }
}
