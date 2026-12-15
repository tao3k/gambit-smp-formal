// -*- mode: quint -*-
// Program P67 (Stage M115 / Phase C168) 1-to-1 SMP Concurrency Model:
//   1. Pillar 1 — Dual-Tier Heterogeneous OS Parker (atomics.scm + scheduler.scm):
//      P-cores (wid < pcores) park on tier 0 (p_state/p_seq) with exact timer
//      wait_us; E-cores (wid >= pcores) park on tier 1 (e_state/e_seq) and defer
//      timer polling (10ms sleep) ONLY when tier 0 already has a parked P-core
//      (p_w > 0), while automatically covering exact timer deadlines when all
//      P-cores are busy (p_w == 0). All wakeups drain tier 0 FIRST and overflow
//      to tier 1 ONLY when demand exceeds sleeping P-cores; wake_all / evict
//      always wake BOTH tiers; k <= w holds independently on both tiers.
//   2. Pillar 2 — Bounded E-Core Steal Cap (deque.scm):
//      P-cores steal min((avail+1)/2, 16) (1 when avail <= 12); E-cores cap
//      batch steals to min((avail+1)/2, 8), never hoarding full 16-task batches
//      onto slower efficiency cores while avoiding saturation steal storms.

module fiber_p67_hetero_dual_tier_parker_steal_smp {
  // === Pillar 1: Dual-Tier Parker State ===
  var p_w: int                // sleeping P-core waiters (0..4)
  var p_k: int                // waking P-cores (0..p_w)
  var e_w: int                // sleeping E-core waiters (0..4)
  var e_k: int                // waking E-cores (0..e_w)
  var p_seq: int
  var e_seq: int
  var io_driver_woken: bool
  var last_wake_demand: int
  var e_woke_while_p_idle: bool // must stay false when demand <= p_w!

  // === Pillar 2: Heterogeneous Steal Cap State ===
  var st_avail: int           // 1..64
  var st_is_ecore: bool
  var st_claimed: int

  pure def min2(a: int, b: int): int = if (a < b) a else b
  pure def max2(a: int, b: int): int = if (a > b) a else b

  pure def steal_count(avail: int, is_ecore: bool): int =
    if (avail <= 0) 0
    else if (avail <= 12) 1
    else min2(if (is_ecore) 8 else 16, (avail + 1) / 2)

  pure def ecore_timer_wait_us(pw: int, timer_rem: int): int =
    if (pw > 0) 10000 else timer_rem

  action init = all {
    p_w' = 0, p_k' = 0,
    e_w' = 0, e_k' = 0,
    p_seq' = 0, e_seq' = 0,
    io_driver_woken' = false,
    last_wake_demand' = 0,
    e_woke_while_p_idle' = false,
    st_avail' = 1, st_is_ecore' = false, st_claimed' = 1,
  }

  // Carrier enters wait on tier 0 (P-core) or tier 1 (E-core)
  action p1_begin_wait = all {
    nondet tier = oneOf(Set(0, 1))
    all {
      if (tier == 0) p_w < 4 else e_w < 4,
      p_w' = if (tier == 0) p_w + 1 else p_w,
      e_w' = if (tier == 1) e_w + 1 else e_w,
      p_k' = p_k, e_k' = e_k,
      p_seq' = p_seq, e_seq' = e_seq,
      io_driver_woken' = io_driver_woken,
      last_wake_demand' = last_wake_demand,
      e_woke_while_p_idle' = false,
      st_avail' = st_avail, st_is_ecore' = st_is_ecore, st_claimed' = st_claimed,
    }
  }

  // Carrier aborts or finishes wait on tier 0 or tier 1
  action p1_leave_wait = all {
    nondet tier = oneOf(Set(0, 1))
    val ok = if (tier == 0) p_w > 0 else e_w > 0
    val npw = if (tier == 0) p_w - 1 else p_w
    val npk = if (tier == 0) min2(npw, if (p_k > 0) p_k - 1 else 0) else p_k
    val new_ew = if (tier == 1) e_w - 1 else e_w
    val new_ek = if (tier == 1) min2(new_ew, if (e_k > 0) e_k - 1 else 0) else e_k
    all {
      ok,
      p_w' = npw, p_k' = npk,
      e_w' = new_ew, e_k' = new_ek,
      p_seq' = p_seq, e_seq' = e_seq,
      io_driver_woken' = io_driver_woken,
      last_wake_demand' = last_wake_demand,
      e_woke_while_p_idle' = false,
      st_avail' = st_avail, st_is_ecore' = st_is_ecore, st_claimed' = st_claimed,
    }
  }

  // P-core-first wake_n / wake_sleepers_io (overflows to E-core tier 1 ONLY if want > p_w)
  action p1_wake_n = all {
    nondet want = oneOf(Set(1, 2, 3, 6))
    val p_target = min2(want, p_w)
    val p_new_k = max2(p_k, p_target)
    val p_woke_delta = if (p_target > p_k) p_target - p_k else 0
    val rem = if (want > p_w) want - p_w else 0
    val e_target = min2(rem, e_w)
    val e_new_k = max2(e_k, e_target)
    val e_woke_delta = if (e_target > e_k) e_target - e_k else 0
    all {
      p_w' = p_w, p_k' = p_new_k,
      e_w' = e_w, e_k' = e_new_k,
      p_seq' = if (p_woke_delta > 0) p_seq + 1 else p_seq,
      e_seq' = if (e_woke_delta > 0) e_seq + 1 else e_seq,
      io_driver_woken' = (p_w == 0 and e_w == 0),
      last_wake_demand' = want,
      // Strict heterogeneous priority: NEVER wake an E-core if P-core tier could satisfy demand
      e_woke_while_p_idle' = (e_woke_delta > 0 and want <= p_w),
      st_avail' = st_avail, st_is_ecore' = st_is_ecore, st_claimed' = st_claimed,
    }
  }

  // Wake all (shutdown / quiescence / evict): wakes BOTH tier 0 and tier 1
  action p1_wake_all = all {
    p_w' = p_w, p_k' = p_w,
    e_w' = e_w, e_k' = e_w,
    p_seq' = p_seq + 1,
    e_seq' = e_seq + 1,
    io_driver_woken' = true,
    last_wake_demand' = p_w + e_w,
    e_woke_while_p_idle' = false,
    st_avail' = st_avail, st_is_ecore' = st_is_ecore, st_claimed' = st_claimed,
  }

  // Pillar 2: Heterogeneous batch steal evaluation
  action p2_steal_eval = all {
    nondet av = oneOf(Set(1, 8, 12, 13, 16, 20, 32, 64))
    nondet ec = oneOf(Set(false, true))
    all {
      st_avail' = av,
      st_is_ecore' = ec,
      st_claimed' = steal_count(av, ec),
      p_w' = p_w, p_k' = p_k, e_w' = e_w, e_k' = e_k,
      p_seq' = p_seq, e_seq' = e_seq, io_driver_woken' = io_driver_woken,
      last_wake_demand' = last_wake_demand, e_woke_while_p_idle' = false,
    }
  }

  action step = any {
    p1_begin_wait,
    p1_leave_wait,
    p1_wake_n,
    p1_wake_all,
    p2_steal_eval,
  }

  // === Safety & Heterogeneous Priority Invariants ===
  val inv_p1_tier0_bounds = (0 <= p_k) and (p_k <= p_w)
  val inv_p1_tier1_bounds = (0 <= e_k) and (e_k <= e_w)
  val inv_p1_pcore_first_priority = not(e_woke_while_p_idle)
  val inv_p1_conditional_ecore_timer =
    ((p_w == 0) implies (ecore_timer_wait_us(p_w, 300) == 300)) and
    ((p_w > 0) implies (ecore_timer_wait_us(p_w, 300) == 10000))
  val inv_p2_steal_progress_and_bounds =
    (st_claimed >= 1) and
    (st_claimed <= st_avail) and
    (st_is_ecore implies (st_claimed <= 8)) and
    (not(st_is_ecore) implies (st_claimed <= 16))

  val inv_all = all {
    inv_p1_tier0_bounds,
    inv_p1_tier1_bounds,
    inv_p1_pcore_first_priority,
    inv_p1_conditional_ecore_timer,
    inv_p2_steal_progress_and_bounds,
  }
}
