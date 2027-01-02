// Auto-generated via LeanPoo.Business.SpinlockSafepoint (Scheme-MOP DeferredSafepointBlock -> Quint AST)

module smp_startup_safepoint_contracts {
  var pc: int
  var lockDepth: int
  var allocPending: bool
  var deadlockReached: bool

  action init = all {
    pc' = 0,
    lockDepth' = 1,
    allocPending' = false,
    deadlockReached' = false,
  }

  action step_0: bool = all {
    (pc == 0),
    pc' = 1,
    lockDepth' = lockDepth,
    allocPending' = allocPending,
    deadlockReached' = deadlockReached,
  }

  action step_1: bool = all {
    (pc == 1),
    pc' = 2,
    lockDepth' = (if ((lockDepth > 0)) (lockDepth - 1) else 0),
    allocPending' = allocPending,
    deadlockReached' = deadlockReached,
  }

  action step_2: bool = all {
    (pc == 2),
    pc' = 3,
    lockDepth' = lockDepth,
    allocPending' = true,
    deadlockReached' = deadlockReached,
  }

  action step_3: bool = all {
    (pc == 3),
    pc' = 4,
    lockDepth' = lockDepth,
    allocPending' = false,
    deadlockReached' = (deadlockReached or (allocPending and (lockDepth > 0))),
  }

  action step_4: bool = all {
    (pc == 4),
    pc' = 5,
    lockDepth' = (lockDepth + 1),
    allocPending' = allocPending,
    deadlockReached' = deadlockReached,
  }

  action step_5: bool = all {
    (pc == 5),
    pc' = 6,
    lockDepth' = lockDepth,
    allocPending' = allocPending,
    deadlockReached' = deadlockReached,
  }

  action step_6: bool = all {
    (pc == 6),
    pc' = 7,
    lockDepth' = lockDepth,
    allocPending' = false,
    deadlockReached' = (deadlockReached or (allocPending and (lockDepth > 0))),
  }

  action implicit_block_exit: bool = all {
    (pc == 7),
    pc' = 7,
    lockDepth' = lockDepth,
    allocPending' = false,
    deadlockReached' = (deadlockReached or (allocPending and (lockDepth > 0))),
  }

  action step = any {
    step_0,
    step_1,
    step_2,
    step_3,
    step_4,
    step_5,
    step_6,
    implicit_block_exit,
  }

  val no_spinlock_safepoint_deadlock = not(deadlockReached)
  val lock_depth_nonneg = (lockDepth >= 0)
  val pc_in_bounds = ((pc >= 0) and (pc <= 7))
  val alloc_pending_well_formed = (not(allocPending) or (pc <= 7))

  val invAll = all {
    no_spinlock_safepoint_deadlock,
    lock_depth_nonneg,
    pc_in_bounds,
    alloc_pending_well_formed,
  }
}

module smp_startup_safepoint_contracts_mutant_defer_past_relock {
  var pc: int
  var lockDepth: int
  var allocPending: bool
  var deadlockReached: bool

  action init = all {
    pc' = 0,
    lockDepth' = 1,
    allocPending' = false,
    deadlockReached' = false,
  }

  action step_0: bool = all {
    (pc == 0),
    pc' = 1,
    lockDepth' = lockDepth,
    allocPending' = allocPending,
    deadlockReached' = deadlockReached,
  }

  action step_1: bool = all {
    (pc == 1),
    pc' = 2,
    lockDepth' = (if ((lockDepth > 0)) (lockDepth - 1) else 0),
    allocPending' = allocPending,
    deadlockReached' = deadlockReached,
  }

  action step_2: bool = all {
    (pc == 2),
    pc' = 3,
    lockDepth' = lockDepth,
    allocPending' = true,
    deadlockReached' = deadlockReached,
  }

  action step_3: bool = all {
    (pc == 3),
    pc' = 4,
    lockDepth' = (lockDepth + 1),
    allocPending' = allocPending,
    deadlockReached' = deadlockReached,
  }

  action step_4: bool = all {
    (pc == 4),
    pc' = 5,
    lockDepth' = lockDepth,
    allocPending' = allocPending,
    deadlockReached' = deadlockReached,
  }

  action step_5: bool = all {
    (pc == 5),
    pc' = 6,
    lockDepth' = lockDepth,
    allocPending' = false,
    deadlockReached' = (deadlockReached or (allocPending and (lockDepth > 0))),
  }

  action implicit_block_exit: bool = all {
    (pc == 6),
    pc' = 6,
    lockDepth' = lockDepth,
    allocPending' = false,
    deadlockReached' = (deadlockReached or (allocPending and (lockDepth > 0))),
  }

  action step = any {
    step_0,
    step_1,
    step_2,
    step_3,
    step_4,
    step_5,
    implicit_block_exit,
  }

  val no_spinlock_safepoint_deadlock = not(deadlockReached)
  val lock_depth_nonneg = (lockDepth >= 0)
  val pc_in_bounds = ((pc >= 0) and (pc <= 6))
  val alloc_pending_well_formed = (not(allocPending) or (pc <= 6))

  val invAll = all {
    no_spinlock_safepoint_deadlock,
    lock_depth_nonneg,
    pc_in_bounds,
    alloc_pending_well_formed,
  }
}

module smp_startup_safepoint_contracts_mutant_missing_unlock {
  var pc: int
  var lockDepth: int
  var allocPending: bool
  var deadlockReached: bool

  action init = all {
    pc' = 0,
    lockDepth' = 1,
    allocPending' = false,
    deadlockReached' = false,
  }

  action step_0: bool = all {
    (pc == 0),
    pc' = 1,
    lockDepth' = lockDepth,
    allocPending' = allocPending,
    deadlockReached' = deadlockReached,
  }

  action step_1: bool = all {
    (pc == 1),
    pc' = 2,
    lockDepth' = lockDepth,
    allocPending' = true,
    deadlockReached' = deadlockReached,
  }

  action step_2: bool = all {
    (pc == 2),
    pc' = 3,
    lockDepth' = lockDepth,
    allocPending' = false,
    deadlockReached' = (deadlockReached or (allocPending and (lockDepth > 0))),
  }

  action step_3: bool = all {
    (pc == 3),
    pc' = 4,
    lockDepth' = (lockDepth + 1),
    allocPending' = allocPending,
    deadlockReached' = deadlockReached,
  }

  action step_4: bool = all {
    (pc == 4),
    pc' = 5,
    lockDepth' = lockDepth,
    allocPending' = allocPending,
    deadlockReached' = deadlockReached,
  }

  action step_5: bool = all {
    (pc == 5),
    pc' = 6,
    lockDepth' = lockDepth,
    allocPending' = false,
    deadlockReached' = (deadlockReached or (allocPending and (lockDepth > 0))),
  }

  action implicit_block_exit: bool = all {
    (pc == 6),
    pc' = 6,
    lockDepth' = lockDepth,
    allocPending' = false,
    deadlockReached' = (deadlockReached or (allocPending and (lockDepth > 0))),
  }

  action step = any {
    step_0,
    step_1,
    step_2,
    step_3,
    step_4,
    step_5,
    implicit_block_exit,
  }

  val no_spinlock_safepoint_deadlock = not(deadlockReached)
  val lock_depth_nonneg = (lockDepth >= 0)
  val pc_in_bounds = ((pc >= 0) and (pc <= 6))
  val alloc_pending_well_formed = (not(allocPending) or (pc <= 6))

  val invAll = all {
    no_spinlock_safepoint_deadlock,
    lock_depth_nonneg,
    pc_in_bounds,
    alloc_pending_well_formed,
  }
}
