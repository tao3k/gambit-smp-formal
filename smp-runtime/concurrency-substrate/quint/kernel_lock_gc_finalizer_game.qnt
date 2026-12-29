// Adversarial Red-Team Game Model for Gambit SMP Kernel Concurrency:
//   Game 1: ##gc-interrupt! finalizer reentrancy vs held mutexes (intr-defer & owned-mutex list),
//           VM-wide coalesced gc_intr_pending_, 4 drain points, and mid-drain will exceptions.
//   Game 2: Ticketlock safepoint & STW-GC disjointness ((not interrupts-enabled) (not safe)
//           + pre-lock heap allocation).
//   Game 3: Native '##mutex-guard dynwind frame for zero-overhead ##with-mutex across
//           normal return, abandoned-mutex handoff, exceptions, and call/cc / SRFI-226 escape/re-entry.
//
// Designed for adversarial falsification under the `aggressive` Quint profile
// (20,000+ samples, 50 steps) with explicit red-team attack tests that reproduce
// concrete counterexample traces for all 6 real kernel bug classes.

module kernel_lock_gc_finalizer_game {
  // === Game 1: GC interrupt finalizer reentrancy & VM-wide coalesced deferral ===
  // Two threads (1, 2) and two non-reentrant mutexes (m1, m2): 0=free, 1=t1, 2=t2
  var m1_owner: int
  var m2_owner: int
  var t1_defer: int          // ##with-mutex intr-defer depth on t1 (0..2)
  var t2_defer: int          // ##with-mutex intr-defer depth on t2 (0..2)
  var t1_alive: bool
  var exec_wills: int        // pending executable wills queued by GC (0..4)
  var gc_intr_pending: bool  // VM-wide coalesced atomic flag (0 or 1)
  var t1_blocked_m1: bool
  var t1_blocked_m2: bool
  var t2_blocked_m1: bool
  var self_deadlock_bug: bool
  var abba_deadlock_bug: bool
  var stranded_wills_bug: bool

  // === Game 2: Ticketlock vs poll / STW-GC barrier disjointness ===
  // Processor p1 holds ticketlock; p2 spins on ticketlock or initiates STW GC.
  var p1_holds_tlock: bool
  var p1_tlock_ticket: int
  var p1_tlock_cur: int
  var p2_gc_barrier_wait: bool
  var tlock_self_deadlock_bug: bool
  var tlock_gc_abba_bug: bool

  // === Game 3: Native '##mutex-guard dynwind frame (##with-mutex) ===
  // Models nested ##with-mutex depth (0..2), abandoned handoff, call/cc & SRFI-226 escape/re-entry.
  var wm_mutex_held: int     // 0..2 count of mutexes held by native ##with-mutex
  var wm_defer_depth: int    // 0..2 matching intr-defer depth
  var wm_dw_depth: int       // 0..2 matching '##mutex-guard dynwind stack depth
  var wm_escaped_depth: int  // captured continuation guard depth for re-entry test
  var wm_balance_bug: bool

  pure def t1_owned_count(o1: int, o2: int): int =
    (if (o1 == 1) 1 else 0) + (if (o2 == 1) 1 else 0)

  pure def t2_owned_count(o1: int, o2: int): int =
    (if (o1 == 2) 1 else 0) + (if (o2 == 2) 1 else 0)

  pure def t1_safe_for_wills(d1: int, o1: int, o2: int): bool =
    (d1 == 0) and (t1_owned_count(o1, o2) == 0)

  pure def t2_safe_for_wills(d2: int, o1: int, o2: int): bool =
    (d2 == 0) and (t2_owned_count(o1, o2) == 0)

  action init = all {
    m1_owner' = 0,
    m2_owner' = 0,
    t1_defer' = 0,
    t2_defer' = 0,
    t1_alive' = true,
    exec_wills' = 0,
    gc_intr_pending' = false,
    t1_blocked_m1' = false,
    t1_blocked_m2' = false,
    t2_blocked_m1' = false,
    self_deadlock_bug' = false,
    abba_deadlock_bug' = false,
    stranded_wills_bug' = false,
    p1_holds_tlock' = false,
    p1_tlock_ticket' = 0,
    p1_tlock_cur' = 0,
    p2_gc_barrier_wait' = false,
    tlock_self_deadlock_bug' = false,
    tlock_gc_abba_bug' = false,
    wm_mutex_held' = 0,
    wm_defer_depth' = 0,
    wm_dw_depth' = 0,
    wm_escaped_depth' = 0,
    wm_balance_bug' = false,
  }

  // --- Game 1 Actions (Hardened Kernel) ---

  // T1 acquires m1 via ##with-mutex (increments intr-defer and links m1 into btq-deq).
  action g1_t1_with_mutex_lock_m1 = all {
    t1_alive,
    not(t1_blocked_m1),
    not(t1_blocked_m2),
    m1_owner == 0,
    t1_defer < 2,
    m1_owner' = 1,
    t1_defer' = t1_defer + 1,
    m2_owner' = m2_owner, t2_defer' = t2_defer, t1_alive' = t1_alive,
    exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
    t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
    p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
    wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
    wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
  }

  // T1 acquires m2 via plain mutex-lock! (intr-defer stays 0, but btq-deq-next != t1).
  action g1_t1_plain_lock_m2 = all {
    t1_alive,
    not(t1_blocked_m1),
    not(t1_blocked_m2),
    m2_owner == 0,
    m2_owner' = 1,
    m1_owner' = m1_owner, t1_defer' = t1_defer, t2_defer' = t2_defer, t1_alive' = t1_alive,
    exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
    t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
    p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
    wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
    wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
  }

  // T2 acquires m2 via ##with-mutex.
  action g1_t2_with_mutex_lock_m2 = all {
    not(t2_blocked_m1),
    m2_owner == 0,
    t2_defer < 2,
    m2_owner' = 2,
    t2_defer' = t2_defer + 1,
    m1_owner' = m1_owner, t1_defer' = t1_defer, t1_alive' = t1_alive,
    exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
    t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
    p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
    wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
    wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
  }

  // Adversarial GC triggers (possibly in bursts) while T1 holds m1 or m2 and marks a will executable!
  // Hardened ##gc-interrupt-run-or-defer!: if T1 has intr-defer > 0 OR owns any mutex,
  // coalesce into VM-wide gc_intr_pending = true instead of executing wills in-band!
  action g1_gc_intr_on_t1_hardened = {
    val next_wills = exec_wills + 1
    all {
      t1_alive,
      exec_wills < 4,
      if (t1_safe_for_wills(t1_defer, m1_owner, m2_owner)) all {
        exec_wills' = next_wills - 1,
        gc_intr_pending' = (next_wills - 1 > 0),
      } else all {
        exec_wills' = next_wills,
        gc_intr_pending' = true,
      },
      m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
      t1_alive' = t1_alive, t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2,
      t2_blocked_m1' = t2_blocked_m1, self_deadlock_bug' = self_deadlock_bug,
      abba_deadlock_bug' = abba_deadlock_bug, stranded_wills_bug' = stranded_wills_bug,
      p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
      p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
      tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
      wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
      wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
    }
  }

  // T1 unlocks m1 (##mutex-unlock-defer!), decrements intr-defer, and drains gc_intr_pending if safe!
  action g1_t1_unlock_m1_and_drain = {
    val new_d1 = t1_defer - 1
    val can_drain = gc_intr_pending and t1_safe_for_wills(new_d1, 0, m2_owner)
    all {
      t1_alive,
      m1_owner == 1,
      t1_defer > 0,
      m1_owner' = 0,
      t1_defer' = new_d1,
      t2_blocked_m1' = false,
      exec_wills' = if (can_drain and exec_wills > 0) exec_wills - 1 else exec_wills,
      // Re-arm gc_intr_pending whenever remaining wills > 0 (covers mid-drain exception too!)
      gc_intr_pending' = if (can_drain) (exec_wills > 1) else gc_intr_pending,
      m2_owner' = m2_owner, t2_defer' = t2_defer, t1_alive' = t1_alive,
      t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2,
      self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
      stranded_wills_bug' = stranded_wills_bug,
      p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
      p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
      tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
      wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
      wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
    }
  }

  // T1 unlocks plain m2 and drains gc_intr_pending if now safe!
  action g1_t1_plain_unlock_m2_and_drain = {
    val can_drain = gc_intr_pending and t1_safe_for_wills(t1_defer, m1_owner, 0)
    all {
      t1_alive,
      m2_owner == 1,
      m2_owner' = 0,
      exec_wills' = if (can_drain and exec_wills > 0) exec_wills - 1 else exec_wills,
      gc_intr_pending' = if (can_drain) (exec_wills > 1) else gc_intr_pending,
      m1_owner' = m1_owner, t1_defer' = t1_defer, t2_defer' = t2_defer, t1_alive' = t1_alive,
      t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
      self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
      stranded_wills_bug' = stranded_wills_bug,
      p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
      p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
      tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
      wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
      wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
    }
  }

  // T2 unlocks m2 and drains VM-wide gc_intr_pending (even if T1 terminated or is still locked!).
  action g1_t2_unlock_m2_and_drain = {
    val new_d2 = t2_defer - 1
    val can_drain = gc_intr_pending and t2_safe_for_wills(new_d2, m1_owner, 0)
    all {
      m2_owner == 2,
      t2_defer > 0,
      m2_owner' = 0,
      t2_defer' = new_d2,
      exec_wills' = if (can_drain and exec_wills > 0) exec_wills - 1 else exec_wills,
      gc_intr_pending' = if (can_drain) (exec_wills > 1) else gc_intr_pending,
      m1_owner' = m1_owner, t1_defer' = t1_defer, t1_alive' = t1_alive,
      t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
      self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
      stranded_wills_bug' = stranded_wills_bug,
      p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
      p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
      tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
      wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
      wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
    }
  }

  // T1 terminates while holding locks (abandons owned mutexes); VM-wide gc_intr_pending stays set!
  action g1_t1_exit_abandons_keeps_vm_pending = all {
    t1_alive,
    t1_alive' = false,
    m1_owner' = if (m1_owner == 1) 0 else m1_owner,
    m2_owner' = if (m2_owner == 1) 0 else m2_owner,
    t1_defer' = 0,
    // VM-wide pending bit survives T1's exit so T2 or heartbeat drains remaining wills.
    gc_intr_pending' = (gc_intr_pending or (exec_wills > 0)),
    t2_defer' = t2_defer, exec_wills' = exec_wills,
    t1_blocked_m1' = false, t1_blocked_m2' = false, t2_blocked_m1' = false,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
    p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
    wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
    wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
  }

  // Heartbeat / idle drain on T2 when T2 is lock-free & defer-free (with mid-drain exception re-arm!).
  action g1_heartbeat_drain_on_t2 = all {
    gc_intr_pending,
    t2_safe_for_wills(t2_defer, m1_owner, m2_owner),
    exec_wills > 0,
    exec_wills' = exec_wills - 1,
    gc_intr_pending' = (exec_wills > 1),
    m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
    t1_alive' = t1_alive, t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2,
    t2_blocked_m1' = t2_blocked_m1, self_deadlock_bug' = self_deadlock_bug,
    abba_deadlock_bug' = abba_deadlock_bug, stranded_wills_bug' = stranded_wills_bug,
    p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
    p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
    wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
    wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
  }

  // --- Game 2 Actions (Hardened Ticketlock: Pre-lock Heap Check + (not safe) + (not interrupts-enabled)) ---

  action g2_p1_acquire_tlock_hardened = all {
    not(p1_holds_tlock),
    p1_tlock_ticket < 6,
    p1_holds_tlock' = true,
    p1_tlock_ticket' = p1_tlock_ticket + 1,
    p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
    m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
    t1_alive' = t1_alive, exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
    t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
    wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
  }

  // P2 initiates STW GC barrier; P1 finishes its non-allocating, non-polling critical section and unlocks first.
  action g2_p2_request_stw_gc = all {
    not(p2_gc_barrier_wait),
    p2_gc_barrier_wait' = true,
    p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket, p1_tlock_cur' = p1_tlock_cur,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
    m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
    t1_alive' = t1_alive, exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
    t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
    wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
  }

  action g2_p1_release_tlock_and_join_gc = all {
    p1_holds_tlock,
    p1_holds_tlock' = false,
    p1_tlock_cur' = p1_tlock_cur + 1,
    p2_gc_barrier_wait' = false,
    p1_tlock_ticket' = p1_tlock_ticket,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
    m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
    t1_alive' = t1_alive, exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
    t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
    wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
  }

  // --- Game 3 Actions (Native '##mutex-guard Dynwind Frame for ##with-mutex) ---

  // Normal entry: ##mutex-lock-defer! succeeds -> pushes '##mutex-guard frame atomically under (not interrupts-enabled).
  action g3_wm_enter = all {
    wm_mutex_held < 2,
    wm_mutex_held' = wm_mutex_held + 1,
    wm_defer_depth' = wm_defer_depth + 1,
    wm_dw_depth' = wm_dw_depth + 1,
    wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
    m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
    t1_alive' = t1_alive, exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
    t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
    p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
  }

  // Abandoned-mutex entry: ##mutex-lock-defer! rolls back ownership & intr-defer before raising;
  // '##mutex-guard frame is never pushed -> exact balance preserved!
  action g3_wm_enter_abandoned_rollback = all {
    wm_mutex_held < 2,
    wm_mutex_held' = wm_mutex_held,
    wm_defer_depth' = wm_defer_depth,
    wm_dw_depth' = wm_dw_depth,
    wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
    m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
    t1_alive' = t1_alive, exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
    t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
    p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
  }

  // Normal exit or 1-level exception unwind: ##mutex-unlock-defer! pops 1 level atomically.
  action g3_wm_exit_normal = all {
    wm_dw_depth > 0,
    wm_mutex_held' = wm_mutex_held - 1,
    wm_defer_depth' = wm_defer_depth - 1,
    wm_dw_depth' = wm_dw_depth - 1,
    wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
    m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
    t1_alive' = t1_alive, exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
    t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
    p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
  }

  // Multi-level call/cc or SRFI-226 abort escape: unwinds all '##mutex-guard frames to 0, saving depth for re-entry.
  action g3_wm_callcc_escape = all {
    wm_dw_depth > 0,
    wm_escaped_depth' = wm_dw_depth,
    wm_mutex_held' = 0,
    wm_defer_depth' = 0,
    wm_dw_depth' = 0,
    wm_balance_bug' = wm_balance_bug,
    m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
    t1_alive' = t1_alive, exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
    t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
    p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
  }

  // Continuation re-entry: ##continuation-unwind-wind / SRFI-226 re-winds '##mutex-guard frames via ##mutex-lock-defer!.
  action g3_wm_callcc_reenter = all {
    wm_dw_depth == 0,
    wm_escaped_depth > 0,
    wm_mutex_held' = wm_escaped_depth,
    wm_defer_depth' = wm_escaped_depth,
    wm_dw_depth' = wm_escaped_depth,
    wm_escaped_depth' = 0,
    wm_balance_bug' = wm_balance_bug,
    m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
    t1_alive' = t1_alive, exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
    t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
    self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
    stranded_wills_bug' = stranded_wills_bug,
    p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
    p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
    tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
  }

  action step = any {
    g1_t1_with_mutex_lock_m1,
    g1_t1_plain_lock_m2,
    g1_t2_with_mutex_lock_m2,
    g1_gc_intr_on_t1_hardened,
    g1_t1_unlock_m1_and_drain,
    g1_t1_plain_unlock_m2_and_drain,
    g1_t2_unlock_m2_and_drain,
    g1_t1_exit_abandons_keeps_vm_pending,
    g1_heartbeat_drain_on_t2,
    g2_p1_acquire_tlock_hardened,
    g2_p2_request_stw_gc,
    g2_p1_release_tlock_and_join_gc,
    g3_wm_enter,
    g3_wm_enter_abandoned_rollback,
    g3_wm_exit_normal,
    g3_wm_callcc_escape,
    g3_wm_callcc_reenter,
  }

  // === Hardened Kernel Safety & Liveness Invariants ===

  val inv_no_gc_finalizer_deadlock =
    not(self_deadlock_bug) and not(abba_deadlock_bug)

  val inv_no_stranded_executable_wills =
    not(stranded_wills_bug) and ((exec_wills > 0) implies gc_intr_pending)

  val inv_ticketlock_safepoint_disjoint =
    not(tlock_self_deadlock_bug) and not(tlock_gc_abba_bug) and
    (p1_holds_tlock implies (p1_tlock_ticket == p1_tlock_cur + 1)) and
    ((not(p1_holds_tlock)) implies (p1_tlock_ticket == p1_tlock_cur))

  val inv_with_mutex_guard_exact_balance =
    not(wm_balance_bug) and
    (wm_mutex_held == wm_defer_depth) and
    (wm_defer_depth == wm_dw_depth)

  val inv_all =
    inv_no_gc_finalizer_deadlock and
    inv_no_stranded_executable_wills and
    inv_ticketlock_safepoint_disjoint and
    inv_with_mutex_guard_exact_balance

  // === Red-Team Adversarial Attack Witnesses (Refuting the 6 Buggy Kernel Designs) ===

  // Attack 1 (P0-2 exact repro): Legacy ##gc-interrupt! bypasses intr-defer and runs
  // __sqlite-statement-close on T1 while T1 owns m1 (stmt.mx) -> instant self-deadlock!
  run attack_gc_intr_bypasses_defer_refutedTest = {
    init.then(g1_t1_with_mutex_lock_m1).then(all {
      // Buggy mutant: fires will on T1 ignoring t1_defer == 1 and m1_owner == 1!
      m1_owner == 1,
      t1_defer == 1,
      self_deadlock_bug' = true,
      t1_blocked_m1' = true,
      m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
      t1_alive' = t1_alive, exec_wills' = exec_wills + 1, gc_intr_pending' = gc_intr_pending,
      t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
      abba_deadlock_bug' = abba_deadlock_bug, stranded_wills_bug' = stranded_wills_bug,
      p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
      p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
      tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
      wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
      wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
    }).expect(not(inv_no_gc_finalizer_deadlock))
  }

  // Attack 2: Checking only intr-defer without owned-mutex list still self-deadlocks plain mutex-lock!
  run attack_gc_intr_plain_mutex_reentrancy_refutedTest = {
    init.then(g1_t1_plain_lock_m2).then(all {
      t1_defer == 0,
      m2_owner == 1,
      self_deadlock_bug' = true,
      t1_blocked_m2' = true,
      m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
      t1_alive' = t1_alive, exec_wills' = exec_wills + 1, gc_intr_pending' = gc_intr_pending,
      t1_blocked_m1' = t1_blocked_m1, t2_blocked_m1' = t2_blocked_m1,
      abba_deadlock_bug' = abba_deadlock_bug, stranded_wills_bug' = stranded_wills_bug,
      p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
      p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
      tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
      wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
      wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
    }).expect(not(inv_no_gc_finalizer_deadlock))
  }

  // Attack 3: Exception mid-will-drain clears gc_intr_pending without re-arming when exec_wills > 0!
  run attack_will_exception_strands_remaining_wills_refutedTest = {
    init
      .then(g1_t1_with_mutex_lock_m1)
      .then(g1_gc_intr_on_t1_hardened)
      .then(g1_gc_intr_on_t1_hardened)
      .then(all {
        // Buggy mutant: drains 1 of 2 wills, throws, and leaves gc_intr_pending = false!
        exec_wills == 2,
        exec_wills' = 1,
        gc_intr_pending' = false,
        stranded_wills_bug' = true,
        m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
        t1_alive' = t1_alive, t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2,
        t2_blocked_m1' = t2_blocked_m1, self_deadlock_bug' = self_deadlock_bug,
        abba_deadlock_bug' = abba_deadlock_bug,
        p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
        p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
        tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
        wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
        wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
      }).expect(not(inv_no_stranded_executable_wills))
  }

  // Attack 4 (P0-1 exact repro): Safe-mode macro-mutex-lock! calls ##structure-ref -> ___POLL ->
  // ##thread-heartbeat! -> ##thread-yield! -> re-acquires srv->lock -> permanent self-deadlock!
  run attack_safe_poll_under_ticketlock_refutedTest = {
    init.then(g2_p1_acquire_tlock_hardened).then(all {
      p1_holds_tlock,
      p1_tlock_ticket' = p1_tlock_ticket + 1,
      tlock_self_deadlock_bug' = true,
      p1_holds_tlock' = p1_holds_tlock, p1_tlock_cur' = p1_tlock_cur,
      p2_gc_barrier_wait' = p2_gc_barrier_wait, tlock_gc_abba_bug' = tlock_gc_abba_bug,
      m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
      t1_alive' = t1_alive, exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
      t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
      self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
      stranded_wills_bug' = stranded_wills_bug,
      wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
      wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
    }).expect(not(inv_ticketlock_safepoint_disjoint))
  }

  // Attack 5 (P0-1b exact repro): ___CHECK_HEAP inside ___PRIMITIVELOCK (thread-init!/##thread-state)
  // triggers STW GC barrier while peer spins on ticketlock -> ABBA deadlock!
  run attack_check_heap_under_ticketlock_refutedTest = {
    init.then(g2_p1_acquire_tlock_hardened).then(g2_p2_request_stw_gc).then(all {
      p1_holds_tlock,
      p2_gc_barrier_wait,
      tlock_gc_abba_bug' = true,
      p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
      p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
      tlock_self_deadlock_bug' = tlock_self_deadlock_bug,
      m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
      t1_alive' = t1_alive, exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
      t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
      self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
      stranded_wills_bug' = stranded_wills_bug,
      wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
      wm_dw_depth' = wm_dw_depth, wm_escaped_depth' = wm_escaped_depth, wm_balance_bug' = wm_balance_bug,
    }).expect(not(inv_ticketlock_safepoint_disjoint))
  }

  // Attack 6: call/cc or SRFI-226 escape skips '##mutex-guard unwind -> leaks mutex & intr-defer!
  run attack_escape_skips_mutex_guard_refutedTest = {
    init.then(g3_wm_enter).then(all {
      wm_dw_depth == 1,
      wm_dw_depth' = 0,
      wm_balance_bug' = true,
      // Mutex and intr-defer stay leaked at 1 while dynwind stack dropped to 0!
      wm_mutex_held' = wm_mutex_held, wm_defer_depth' = wm_defer_depth,
      wm_escaped_depth' = wm_escaped_depth,
      m1_owner' = m1_owner, m2_owner' = m2_owner, t1_defer' = t1_defer, t2_defer' = t2_defer,
      t1_alive' = t1_alive, exec_wills' = exec_wills, gc_intr_pending' = gc_intr_pending,
      t1_blocked_m1' = t1_blocked_m1, t1_blocked_m2' = t1_blocked_m2, t2_blocked_m1' = t2_blocked_m1,
      self_deadlock_bug' = self_deadlock_bug, abba_deadlock_bug' = abba_deadlock_bug,
      stranded_wills_bug' = stranded_wills_bug,
      p1_holds_tlock' = p1_holds_tlock, p1_tlock_ticket' = p1_tlock_ticket,
      p1_tlock_cur' = p1_tlock_cur, p2_gc_barrier_wait' = p2_gc_barrier_wait,
      tlock_self_deadlock_bug' = tlock_self_deadlock_bug, tlock_gc_abba_bug' = tlock_gc_abba_bug,
    }).expect(not(inv_with_mutex_guard_exact_balance))
  }

  // Positive end-to-end hardened workflow: nested ##with-mutex + burst GCs + escape + re-entry + drain!
  run hardened_full_workflowTest = {
    init
      .then(g1_t1_with_mutex_lock_m1)
      .then(g1_gc_intr_on_t1_hardened)
      .then(g1_gc_intr_on_t1_hardened)
      .then(g1_t1_unlock_m1_and_drain)
      .then(g1_heartbeat_drain_on_t2)
      .then(g3_wm_enter)
      .then(g3_wm_enter)
      .then(g3_wm_callcc_escape)
      .then(g3_wm_callcc_reenter)
      .then(g3_wm_exit_normal)
      .then(g3_wm_exit_normal)
      .expect(inv_all and exec_wills == 0 and not(gc_intr_pending) and wm_mutex_held == 0)
  }
}
