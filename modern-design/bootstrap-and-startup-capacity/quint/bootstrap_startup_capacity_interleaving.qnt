// Multi-actor interleaving model for context startup section reservation
// and bootstrap cohort self-hosting promotion.

module bootstrap_startup_capacity_interleaving {
  val grant_checks_capacity = true
  val grant_blocks_while_unknown = true
  val self_build_requires_full_coverage = true

  var active: int
  var target: int
  var assigned: int
  var resume: int
  var capacity: int
  var granted: bool
  var unknown: bool
  var covered: int
  var self_built: bool

  pure def req_sections(asgn: int, act: int, tgt: int, res: int): int =
    asgn + 2 * (if (tgt > act) { tgt - act } else { 0 }) + res

  action init: bool = all {
    active' = 1,
    target' = 2,
    assigned' = 2,
    resume' = 1,
    capacity' = 4,
    granted' = false,
    unknown' = false,
    covered' = 0,
    self_built' = false,
  }

  action add_capacity: bool = all {
    capacity < 6,
    capacity' = capacity + 1,
    active' = active, target' = target, assigned' = assigned, resume' = resume,
    granted' = granted, unknown' = unknown, covered' = covered, self_built' = self_built,
  }

  action set_unknown: bool = all {
    not(granted),
    not(unknown),
    unknown' = true,
    active' = active, target' = target, assigned' = assigned, resume' = resume,
    capacity' = capacity, granted' = granted, covered' = covered, self_built' = self_built,
  }

  action clear_unknown: bool = all {
    unknown,
    unknown' = false,
    active' = active, target' = target, assigned' = assigned, resume' = resume,
    capacity' = capacity, granted' = granted, covered' = covered, self_built' = self_built,
  }

  action grant_plan: bool = all {
    not(granted),
    if (grant_blocks_while_unknown) { not(unknown) } else { true },
    if (grant_checks_capacity) {
      req_sections(assigned, active, target, resume) <= capacity
    } else {
      true
    },
    granted' = true,
    active' = active, target' = target, assigned' = assigned, resume' = resume,
    capacity' = capacity, unknown' = unknown, covered' = covered, self_built' = self_built,
  }

  action cover_class: bool = all {
    covered < 2,
    covered' = covered + 1,
    active' = active, target' = target, assigned' = assigned, resume' = resume,
    capacity' = capacity, granted' = granted, unknown' = unknown, self_built' = self_built,
  }

  action promote_self_built: bool = all {
    not(self_built),
    if (self_build_requires_full_coverage) { covered == 2 } else { true },
    self_built' = true,
    active' = active, target' = target, assigned' = assigned, resume' = resume,
    capacity' = capacity, granted' = granted, unknown' = unknown, covered' = covered,
  }

  action step: bool = any {
    add_capacity,
    set_unknown,
    clear_unknown,
    grant_plan,
    cover_class,
    promote_self_built,
  }

  val inv_all: bool = and {
    granted implies (req_sections(assigned, active, target, resume) <= capacity),
    granted implies not(unknown),
    self_built implies (covered == 2),
  }
}
