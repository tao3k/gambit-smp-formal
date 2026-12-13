// Formal interleaving model for Gambit's intrusive `vm.processor-deq` ring
// (`define-deq` in `lib/_thread#.scm`), `##wait!` / `##wait-abort!` /
// `##wake-up-one-processor` / `##add-thread-to-run-queue-of-some-processor`,
// and `##thread-start-on!` (`lib/_thread.scm`).
//
// Models the concrete 4-node circular doubly-linked list (0 = vm sentinel,
// 1 = P1, 2 = P2, 3 = P3) via `deq_next` and `deq_prev` maps.
//
// Red-team mutants verified to fail (`[NEG-CAUGHT]`):
//   1. `reset_links_on_remove = false` -> stale `prev`/`next` links on an
//      already-removed processor silently wipe/corrupt other sleeping
//      processors in `vm.processor-deq` on post-select `##wait!` or `##wait-abort!`.
//   2. `atomic_pop_in_wakeup_one = false` -> two concurrent `##wake-up-one-processor`
//      callers peek the same idle head before unlocking VM and double-wake one
//      sleeping core during the same sleep cycle.
//   3. `lock_processor_in_start_on = false` -> `##thread-start-on!` mutates target
//      processor's `btq` run queue concurrently with scheduler without holding
//      `macro-lock-processor! p`.

module processor_deq_and_start_on_interleaving {
  val reset_links_on_remove = true
  val atomic_pop_in_wakeup_one = true
  val lock_processor_in_start_on = true

  val VM = 0
  val PROCS = Set(1, 2, 3)
  val ALL_NODES = Set(0, 1, 2, 3)

  // Concrete intrusive circular doubly-linked ring pointers
  var deq_next: int -> int
  var deq_prev: int -> int

  // Processor wait lifecycle: "running" | "sleeping_in_deq" | "woken_pending_exit"
  var proc_state: int -> str

  // Tracks whether a processor's current sleep cycle has already been claimed by
  // `##wake-up-one-processor` (reset when the processor enters a new sleep cycle).
  var sleep_claimed_by_wakeup: int -> bool
  var dup_wake_fault: bool

  // Target processor P1 run-queue lock & concurrent `##thread-start-on!` race check
  var p1_btq_lock: bool
  var p1_sched_in_btq: bool
  var btq_race_fault: bool

  pure def ring_contains(nxt: int -> int, target: int): bool = {
    val n1 = nxt.get(VM)
    val n2 = nxt.get(n1)
    val n3 = nxt.get(n2)
    (n1 == target) or
    (n1 != VM and n2 == target) or
    (n1 != VM and n2 != VM and n3 == target)
  }

  pure def remove_next(nxt: int -> int, prv: int -> int, x: int): int -> int = {
    val nx = nxt.get(x)
    val pv = prv.get(x)
    val m1 = nxt.set(pv, nx)
    if (reset_links_on_remove) m1.set(x, x) else m1
  }

  pure def remove_prev(nxt: int -> int, prv: int -> int, x: int): int -> int = {
    val nx = nxt.get(x)
    val pv = prv.get(x)
    val m1 = prv.set(nx, pv)
    if (reset_links_on_remove) m1.set(x, x) else m1
  }

  action init = all {
    deq_next' = Map(0 -> 0, 1 -> 1, 2 -> 2, 3 -> 3),
    deq_prev' = Map(0 -> 0, 1 -> 1, 2 -> 2, 3 -> 3),
    proc_state' = Map(1 -> "running", 2 -> "running", 3 -> "running"),
    sleep_claimed_by_wakeup' = Map(1 -> false, 2 -> false, 3 -> false),
    dup_wake_fault' = false,
    p1_btq_lock' = false,
    p1_sched_in_btq' = false,
    btq_race_fault' = false,
  }

  // Processor p enters `##wait!`: locks vm, inserts at tail of vm.processor-deq, unlocks vm
  action wait_enter(p: int): bool = all {
    proc_state.get(p) == "running",
    val last = deq_prev.get(VM)
    all {
      deq_next' = deq_next.set(last, p).set(p, VM),
      deq_prev' = deq_prev.set(VM, p).set(p, last),
      proc_state' = proc_state.set(p, "sleeping_in_deq"),
      sleep_claimed_by_wakeup' = sleep_claimed_by_wakeup.set(p, false),
      dup_wake_fault' = dup_wake_fault,
      p1_btq_lock' = p1_btq_lock,
      p1_sched_in_btq' = p1_sched_in_btq,
      btq_race_fault' = btq_race_fault,
    }
  }

  // `##add-thread-to-run-queue-of-some-processor` pops head of vm.processor-deq
  action claim_idle_head: bool = {
    val h = deq_next.get(VM)
    all {
      h != VM,
      deq_next' = remove_next(deq_next, deq_prev, h),
      deq_prev' = remove_prev(deq_next, deq_prev, h),
      proc_state' = if (proc_state.get(h) == "sleeping_in_deq")
                      proc_state.set(h, "woken_pending_exit")
                    else
                      proc_state,
      sleep_claimed_by_wakeup' = sleep_claimed_by_wakeup,
      dup_wake_fault' = dup_wake_fault,
      p1_btq_lock' = p1_btq_lock,
      p1_sched_in_btq' = p1_sched_in_btq,
      btq_race_fault' = btq_race_fault,
    }
  }

  // `##wait-abort!` called on ANY processor p (sleeping OR already running/detached)
  action wait_abort(p: int): bool = all {
    deq_next' = remove_next(deq_next, deq_prev, p),
    deq_prev' = remove_prev(deq_next, deq_prev, p),
    proc_state' = if (proc_state.get(p) == "sleeping_in_deq")
                    proc_state.set(p, "woken_pending_exit")
                  else
                    proc_state,
    sleep_claimed_by_wakeup' = sleep_claimed_by_wakeup,
    dup_wake_fault' = dup_wake_fault,
    p1_btq_lock' = p1_btq_lock,
    p1_sched_in_btq' = p1_sched_in_btq,
    btq_race_fault' = btq_race_fault,
  }

  // Processor p returns from `##os-condvar-select!` in `##wait!`:
  // unconditionally calls `(macro-processor-deq-remove! p)` under vm lock
  action wait_exit(p: int): bool = all {
    proc_state.get(p) == "sleeping_in_deq" or proc_state.get(p) == "woken_pending_exit",
    deq_next' = remove_next(deq_next, deq_prev, p),
    deq_prev' = remove_prev(deq_next, deq_prev, p),
    proc_state' = proc_state.set(p, "running"),
    sleep_claimed_by_wakeup' = sleep_claimed_by_wakeup,
    dup_wake_fault' = dup_wake_fault,
    p1_btq_lock' = p1_btq_lock,
    p1_sched_in_btq' = p1_sched_in_btq,
    btq_race_fault' = btq_race_fault,
  }

  // `##wake-up-one-processor`:
  // Fixed: pops head under VM lock so no second concurrent caller can pick the same
  // sleeping processor during the same sleep cycle.
  // Mutant (`atomic_pop_in_wakeup_one = false`): peeks head and unlocks VM before
  // calling `##wait-abort!`, allowing a second concurrent caller to peek the same core.
  action wakeup_one: bool = {
    val h = deq_next.get(VM)
    all {
      h != VM,
      if (atomic_pop_in_wakeup_one) all {
        deq_next' = remove_next(deq_next, deq_prev, h),
        deq_prev' = remove_prev(deq_next, deq_prev, h),
        proc_state' = if (proc_state.get(h) == "sleeping_in_deq")
                        proc_state.set(h, "woken_pending_exit")
                      else proc_state,
        dup_wake_fault' = (dup_wake_fault or sleep_claimed_by_wakeup.get(h)),
        sleep_claimed_by_wakeup' = sleep_claimed_by_wakeup.set(h, true),
      } else all {
        deq_next' = deq_next,
        deq_prev' = deq_prev,
        proc_state' = proc_state,
        dup_wake_fault' = (dup_wake_fault or sleep_claimed_by_wakeup.get(h)),
        sleep_claimed_by_wakeup' = sleep_claimed_by_wakeup.set(h, true),
      },
      p1_btq_lock' = p1_btq_lock,
      p1_sched_in_btq' = p1_sched_in_btq,
      btq_race_fault' = btq_race_fault,
    }
  }

  // P1 scheduler enters/leaves P1's run-queue btq critical section under p1_btq_lock
  action p1_sched_btq_enter: bool = all {
    not(p1_btq_lock),
    p1_btq_lock' = true,
    p1_sched_in_btq' = true,
    deq_next' = deq_next,
    deq_prev' = deq_prev,
    proc_state' = proc_state,
    sleep_claimed_by_wakeup' = sleep_claimed_by_wakeup,
    dup_wake_fault' = dup_wake_fault,
    btq_race_fault' = btq_race_fault,
  }

  action p1_sched_btq_exit: bool = all {
    p1_sched_in_btq,
    p1_btq_lock' = false,
    p1_sched_in_btq' = false,
    deq_next' = deq_next,
    deq_prev' = deq_prev,
    proc_state' = proc_state,
    sleep_claimed_by_wakeup' = sleep_claimed_by_wakeup,
    dup_wake_fault' = dup_wake_fault,
    btq_race_fault' = btq_race_fault,
  }

  // `##thread-start-on! 1 thread` inserts into P1's run-queue btq
  action thread_start_on_p1: bool = all {
    if (lock_processor_in_start_on) not(p1_btq_lock) else true,
    btq_race_fault' = (btq_race_fault or p1_sched_in_btq),
    deq_next' = deq_next,
    deq_prev' = deq_prev,
    proc_state' = proc_state,
    sleep_claimed_by_wakeup' = sleep_claimed_by_wakeup,
    dup_wake_fault' = dup_wake_fault,
    p1_btq_lock' = p1_btq_lock,
    p1_sched_in_btq' = p1_sched_in_btq,
  }

  action stutter: bool = all {
    deq_next' = deq_next,
    deq_prev' = deq_prev,
    proc_state' = proc_state,
    sleep_claimed_by_wakeup' = sleep_claimed_by_wakeup,
    dup_wake_fault' = dup_wake_fault,
    p1_btq_lock' = p1_btq_lock,
    p1_sched_in_btq' = p1_sched_in_btq,
    btq_race_fault' = btq_race_fault,
  }

  action step = any {
    nondet p = oneOf(PROCS)
    any {
      wait_enter(p),
      wait_abort(p),
      wait_exit(p),
    },
    claim_idle_head,
    wakeup_one,
    p1_sched_btq_enter,
    p1_sched_btq_exit,
    thread_start_on_p1,
    stutter,
  }

  // 1. Doubly-linked ring bijection holds across ALL nodes (0=vm, 1..3=procs)
  val inv_ring_bijection = ALL_NODES.forall(u =>
    deq_next.get(deq_prev.get(u)) == u and deq_prev.get(deq_next.get(u)) == u
  )

  // 2. Every sleeping-in-deq processor is reachable from VM (zero wiped/orphaned idle cores),
  //    and every non-sleeping processor is cleanly self-detached.
  val inv_waiting_exact = PROCS.forall(p =>
    if (proc_state.get(p) == "sleeping_in_deq")
      ring_contains(deq_next, p)
    else
      not(ring_contains(deq_next, p)) and deq_next.get(p) == p and deq_prev.get(p) == p
  )

  // 3. No duplicate wakeup claim of the same sleep cycle in `##wake-up-one-processor`
  val inv_no_duplicate_wake = not(dup_wake_fault)

  // 4. `##thread-start-on!` never races with target processor's run-queue btq
  val inv_no_btq_race = not(btq_race_fault)

  val inv_all = and {
    inv_ring_bijection,
    inv_waiting_exact,
    inv_no_duplicate_wake,
    inv_no_btq_race,
  }
}
