// Multi-actor concurrent interleaving model for the Heterogeneous Dekker Parker
// (Producer + Parker store-load fence protocol) and 2-thief searching permits.
// Unbounded arithmetic/budget laws live in `lean/HeterogeneousSchedulingLaws.lean`.

module dekker_parker_interleaving {
  // Dekker parker concurrent protocol (Producer actor vs Parker actor)
  var work_published: bool
  var park_intent: bool
  var parker_pc: int        // 0=running, 1=set_intent, 2=fenced_recheck, 3=sleeping
  var prod_pc: int          // 0=idle, 1=stored_work, 2=checked_intent
  var wake_signal: bool
  var lost_wakeup: bool

  // Two thieves racing on searching permit cap (max 1 of 2 workers)
  var t1_searching: bool
  var t2_searching: bool
  var searching_cnt: int

  val PERMIT_CAP = 1

  action init = all {
    work_published' = false,
    park_intent' = false,
    parker_pc' = 0,
    prod_pc' = 0,
    wake_signal' = false,
    lost_wakeup' = false,
    t1_searching' = false,
    t2_searching' = false,
    searching_cnt' = 0,
  }

  // Producer Step 1: store work_published = true, then SeqCst/Dekker fence
  action prod_store_work = all {
    prod_pc == 0,
    not(work_published),
    work_published' = true,
    prod_pc' = 1,
    park_intent' = park_intent,
    parker_pc' = parker_pc,
    wake_signal' = wake_signal,
    lost_wakeup' = lost_wakeup,
    t1_searching' = t1_searching,
    t2_searching' = t2_searching,
    searching_cnt' = searching_cnt,
  }

  // Producer Step 2 (after fence): read park_intent; if set, issue wake_signal
  action prod_check_and_wake = all {
    prod_pc == 1,
    prod_pc' = 2,
    wake_signal' = if (park_intent) true else wake_signal,
    work_published' = work_published,
    park_intent' = park_intent,
    parker_pc' = parker_pc,
    lost_wakeup' = lost_wakeup,
    t1_searching' = t1_searching,
    t2_searching' = t2_searching,
    searching_cnt' = searching_cnt,
  }

  // Parker Step 1: publish park_intent = true (with Dekker fence before load)
  action parker_set_intent = all {
    parker_pc == 0,
    park_intent' = true,
    parker_pc' = 1,
    work_published' = work_published,
    prod_pc' = prod_pc,
    wake_signal' = wake_signal,
    lost_wakeup' = lost_wakeup,
    t1_searching' = t1_searching,
    t2_searching' = t2_searching,
    searching_cnt' = searching_cnt,
  }

  // Parker Step 2 (after fence): recheck work_published; abort park if work exists
  action parker_recheck_and_decide = all {
    parker_pc == 1,
    if (work_published) all {
      park_intent' = false,
      parker_pc' = 0,
      work_published' = false,
      prod_pc' = if (prod_pc == 2) 0 else prod_pc,
      wake_signal' = wake_signal,
      lost_wakeup' = lost_wakeup,
      t1_searching' = t1_searching,
      t2_searching' = t2_searching,
      searching_cnt' = searching_cnt,
    } else all {
      parker_pc' = 3,
      park_intent' = park_intent,
      work_published' = work_published,
      prod_pc' = prod_pc,
      wake_signal' = wake_signal,
      lost_wakeup' = lost_wakeup,
      t1_searching' = t1_searching,
      t2_searching' = t2_searching,
      searching_cnt' = searching_cnt,
    },
  }

  // Parker wakes when wake_signal is delivered
  action parker_wake_and_drain = all {
    parker_pc == 3,
    wake_signal,
    parker_pc' = 0,
    park_intent' = false,
    wake_signal' = false,
    work_published' = false,
    prod_pc' = if (prod_pc == 2) 0 else prod_pc,
    lost_wakeup' = lost_wakeup,
    t1_searching' = t1_searching,
    t2_searching' = t2_searching,
    searching_cnt' = searching_cnt,
  }

  // Two thieves racing on searching permit CAS
  action thief1_acquire = all {
    not(t1_searching),
    searching_cnt < PERMIT_CAP,
    t1_searching' = true,
    searching_cnt' = searching_cnt + 1,
    t2_searching' = t2_searching,
    work_published' = work_published,
    park_intent' = park_intent,
    parker_pc' = parker_pc,
    prod_pc' = prod_pc,
    wake_signal' = wake_signal,
    lost_wakeup' = lost_wakeup,
  }

  action thief1_release = all {
    t1_searching,
    t1_searching' = false,
    searching_cnt' = searching_cnt - 1,
    t2_searching' = t2_searching,
    work_published' = work_published,
    park_intent' = park_intent,
    parker_pc' = parker_pc,
    prod_pc' = prod_pc,
    wake_signal' = wake_signal,
    lost_wakeup' = lost_wakeup,
  }

  action thief2_acquire = all {
    not(t2_searching),
    searching_cnt < PERMIT_CAP,
    t2_searching' = true,
    searching_cnt' = searching_cnt + 1,
    t1_searching' = t1_searching,
    work_published' = work_published,
    park_intent' = park_intent,
    parker_pc' = parker_pc,
    prod_pc' = prod_pc,
    wake_signal' = wake_signal,
    lost_wakeup' = lost_wakeup,
  }

  action thief2_release = all {
    t2_searching,
    t2_searching' = false,
    searching_cnt' = searching_cnt - 1,
    t1_searching' = t1_searching,
    work_published' = work_published,
    park_intent' = park_intent,
    parker_pc' = parker_pc,
    prod_pc' = prod_pc,
    wake_signal' = wake_signal,
    lost_wakeup' = lost_wakeup,
  }

  action step = any {
    prod_store_work,
    prod_check_and_wake,
    parker_set_intent,
    parker_recheck_and_decide,
    parker_wake_and_drain,
    thief1_acquire,
    thief1_release,
    thief2_acquire,
    thief2_release,
  }

  // If producer finished check (prod_pc == 2) with work published and parker is sleeping,
  // wake_signal MUST be true (zero lost wakeups).
  val inv_dekker_no_lost_wakeup =
    not(lost_wakeup) and
    ((parker_pc == 3 and work_published and prod_pc == 2) implies wake_signal)

  val inv_permit_exact =
    searching_cnt == (if (t1_searching) 1 else 0) + (if (t2_searching) 1 else 0) and
    searching_cnt <= PERMIT_CAP

  val inv_all = inv_dekker_no_lost_wakeup and inv_permit_exact

  // Red-team mutants
  // Mutant 1: Missing Dekker fence — parker sleeps reading stale work_published=false while producer already checked stale park_intent=false
  action mutant_missing_dekker_fence = all {
    parker_pc == 1,
    work_published,
    prod_pc == 2,
    not(wake_signal),
    parker_pc' = 3,
    lost_wakeup' = true,
    work_published' = work_published,
    park_intent' = park_intent,
    prod_pc' = prod_pc,
    wake_signal' = wake_signal,
    t1_searching' = t1_searching,
    t2_searching' = t2_searching,
    searching_cnt' = searching_cnt,
  }

  // Mutant 2: Non-atomic check-then-increment lets both thieves acquire permit simultaneously
  action mutant_permit_race = all {
    not(t1_searching),
    not(t2_searching),
    t1_searching' = true,
    t2_searching' = true,
    searching_cnt' = 2,
    work_published' = work_published,
    park_intent' = park_intent,
    parker_pc' = parker_pc,
    prod_pc' = prod_pc,
    wake_signal' = wake_signal,
    lost_wakeup' = lost_wakeup,
  }

  // Mutant 3: Producer skips wake_signal despite parker sleeping
  action mutant_skip_wake = all {
    prod_pc == 1,
    parker_pc == 3,
    prod_pc' = 2,
    wake_signal' = false,
    work_published' = work_published,
    park_intent' = park_intent,
    parker_pc' = parker_pc,
    lost_wakeup' = lost_wakeup,
    t1_searching' = t1_searching,
    t2_searching' = t2_searching,
    searching_cnt' = searching_cnt,
  }

  action step_mutant_dekker = any { step, mutant_missing_dekker_fence }
  action step_mutant_permit = any { step, mutant_permit_race }
  action step_mutant_wake   = any { step, mutant_skip_wake }
}
