// AUTO-GENERATED from generational-gc/gc-business-logic/lean/GcStillSizingAndEscalationChallenge.lean
// Single-source LeanPoo.Challenge POO prototype + 4 oracle-preserving real-bug mutants.

module gc_still_sizing_and_escalation_contracts {
  var live_mat_secs: int
  var occ_still_secs: int
  var req_still_secs: int
  var movable_target_secs: int
  var smp_floor_secs: int
  var phantom_still_bloat: bool
  var idle_backoff: int
  var confirmed_still_mb: int
  var mat_still_mb: int
  var young_churn_mb: int
  var spurious_full_gc: bool
  var escalated_on_growth: bool
  var dead_still_leaked: bool

  action init = all {
    live_mat_secs' = 160,
    occ_still_secs' = 493,
    req_still_secs' = 16,
    movable_target_secs' = 192,
    smp_floor_secs' = 188,
    phantom_still_bloat' = false,
    idle_backoff' = 0,
    confirmed_still_mb' = 120,
    mat_still_mb' = 120,
    young_churn_mb' = 0,
    spurious_full_gc' = false,
    escalated_on_growth' = true,
    dead_still_leaked' = false,
  }

  action resize_with_large_live_still: bool = all {
    (occ_still_secs > 0),
    movable_target_secs' = (live_mat_secs + (req_still_secs + 16)),
    smp_floor_secs' = (live_mat_secs + (req_still_secs + 12)),
    phantom_still_bloat' = false,
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, mat_still_mb' = mat_still_mb,
    young_churn_mb' = young_churn_mb, spurious_full_gc' = spurious_full_gc, escalated_on_growth' = escalated_on_growth, dead_still_leaked' = dead_still_leaked,
  }

  action alloc_still_after_explicit_gc: bool = all {
    (idle_backoff == 0),
    (mat_still_mb <= (confirmed_still_mb + 30)),
    spurious_full_gc' = false,
    young_churn_mb' = (young_churn_mb + 16),
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, movable_target_secs' = movable_target_secs, smp_floor_secs' = smp_floor_secs, phantom_still_bloat' = phantom_still_bloat,
    idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, mat_still_mb' = mat_still_mb, escalated_on_growth' = escalated_on_growth, dead_still_leaked' = dead_still_leaked,
  }

  action promote_still_growth_over_25pct: bool = all {
    (mat_still_mb < 300),
    mat_still_mb' = (confirmed_still_mb + 50),
    escalated_on_growth' = true,
    dead_still_leaked' = false,
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, movable_target_secs' = movable_target_secs, smp_floor_secs' = smp_floor_secs, phantom_still_bloat' = phantom_still_bloat,
    idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, young_churn_mb' = young_churn_mb, spurious_full_gc' = spurious_full_gc,
  }

  action step = any {
    resize_with_large_live_still,
    alloc_still_after_explicit_gc,
    promote_still_growth_over_25pct,
  }

  val no_noPhantomMovableStillBloat = not(((phantom_still_bloat == true) or (movable_target_secs > (live_mat_secs + (req_still_secs + 64)))))
  val no_noSmpFloorStillBloat = not((smp_floor_secs > (live_mat_secs + (req_still_secs + 64))))
  val no_noSpuriousStillFullGcStorm = not((spurious_full_gc == true))
  val no_noDeadMatureStillLeak = not(((dead_still_leaked == true) or ((mat_still_mb > (confirmed_still_mb + 30)) and (escalated_on_growth == false))))

  val invAll = all {
    no_noPhantomMovableStillBloat,
    no_noSmpFloorStillBloat,
    no_noSpuriousStillFullGcStorm,
    no_noDeadMatureStillLeak,
  }

  run safeStillSizingAndEscalationLifecycleTest =
    init
      .then(resize_with_large_live_still)
      .then(alloc_still_after_explicit_gc)
      .then(promote_still_growth_over_25pct)
      .expect(invAll)
}

module neg_double_count_bound_target_still {
  var live_mat_secs: int
  var occ_still_secs: int
  var req_still_secs: int
  var movable_target_secs: int
  var smp_floor_secs: int
  var phantom_still_bloat: bool
  var idle_backoff: int
  var confirmed_still_mb: int
  var mat_still_mb: int
  var young_churn_mb: int
  var spurious_full_gc: bool
  var escalated_on_growth: bool
  var dead_still_leaked: bool

  action init = all {
    live_mat_secs' = 160,
    occ_still_secs' = 493,
    req_still_secs' = 16,
    movable_target_secs' = 192,
    smp_floor_secs' = 188,
    phantom_still_bloat' = false,
    idle_backoff' = 0,
    confirmed_still_mb' = 120,
    mat_still_mb' = 120,
    young_churn_mb' = 0,
    spurious_full_gc' = false,
    escalated_on_growth' = true,
    dead_still_leaked' = false,
  }

  action resize_with_large_live_still: bool = all {
    (occ_still_secs > 0),
    movable_target_secs' = (live_mat_secs + (occ_still_secs + (req_still_secs + 16))),
    phantom_still_bloat' = true,
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, smp_floor_secs' = smp_floor_secs, idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb,
    mat_still_mb' = mat_still_mb, young_churn_mb' = young_churn_mb, spurious_full_gc' = spurious_full_gc, escalated_on_growth' = escalated_on_growth, dead_still_leaked' = dead_still_leaked,
  }

  action alloc_still_after_explicit_gc: bool = all {
    (idle_backoff == 0),
    (mat_still_mb <= (confirmed_still_mb + 30)),
    spurious_full_gc' = false,
    young_churn_mb' = (young_churn_mb + 16),
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, movable_target_secs' = movable_target_secs, smp_floor_secs' = smp_floor_secs, phantom_still_bloat' = phantom_still_bloat,
    idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, mat_still_mb' = mat_still_mb, escalated_on_growth' = escalated_on_growth, dead_still_leaked' = dead_still_leaked,
  }

  action promote_still_growth_over_25pct: bool = all {
    (mat_still_mb < 300),
    mat_still_mb' = (confirmed_still_mb + 50),
    escalated_on_growth' = true,
    dead_still_leaked' = false,
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, movable_target_secs' = movable_target_secs, smp_floor_secs' = smp_floor_secs, phantom_still_bloat' = phantom_still_bloat,
    idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, young_churn_mb' = young_churn_mb, spurious_full_gc' = spurious_full_gc,
  }

  action step = any {
    resize_with_large_live_still,
    alloc_still_after_explicit_gc,
    promote_still_growth_over_25pct,
  }

  val no_noPhantomMovableStillBloat = not(((phantom_still_bloat == true) or (movable_target_secs > (live_mat_secs + (req_still_secs + 64)))))
  val no_noSmpFloorStillBloat = not((smp_floor_secs > (live_mat_secs + (req_still_secs + 64))))
  val no_noSpuriousStillFullGcStorm = not((spurious_full_gc == true))
  val no_noDeadMatureStillLeak = not(((dead_still_leaked == true) or ((mat_still_mb > (confirmed_still_mb + 30)) and (escalated_on_growth == false))))

  val invAll = all {
    no_noPhantomMovableStillBloat,
    no_noSmpFloorStillBloat,
    no_noSpuriousStillFullGcStorm,
    no_noDeadMatureStillLeak,
  }

  run safeStillSizingAndEscalationLifecycleTest =
    init
      .then(resize_with_large_live_still)
      .then(alloc_still_after_explicit_gc)
      .then(promote_still_growth_over_25pct)
      .expect(invAll)
}

module neg_smp_floor_double_counts_still {
  var live_mat_secs: int
  var occ_still_secs: int
  var req_still_secs: int
  var movable_target_secs: int
  var smp_floor_secs: int
  var phantom_still_bloat: bool
  var idle_backoff: int
  var confirmed_still_mb: int
  var mat_still_mb: int
  var young_churn_mb: int
  var spurious_full_gc: bool
  var escalated_on_growth: bool
  var dead_still_leaked: bool

  action init = all {
    live_mat_secs' = 160,
    occ_still_secs' = 493,
    req_still_secs' = 16,
    movable_target_secs' = 192,
    smp_floor_secs' = 188,
    phantom_still_bloat' = false,
    idle_backoff' = 0,
    confirmed_still_mb' = 120,
    mat_still_mb' = 120,
    young_churn_mb' = 0,
    spurious_full_gc' = false,
    escalated_on_growth' = true,
    dead_still_leaked' = false,
  }

  action resize_with_large_live_still: bool = all {
    (occ_still_secs > 0),
    smp_floor_secs' = (live_mat_secs + (occ_still_secs + (req_still_secs + 12))),
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, movable_target_secs' = movable_target_secs, phantom_still_bloat' = phantom_still_bloat, idle_backoff' = idle_backoff,
    confirmed_still_mb' = confirmed_still_mb, mat_still_mb' = mat_still_mb, young_churn_mb' = young_churn_mb, spurious_full_gc' = spurious_full_gc, escalated_on_growth' = escalated_on_growth, dead_still_leaked' = dead_still_leaked,
  }

  action alloc_still_after_explicit_gc: bool = all {
    (idle_backoff == 0),
    (mat_still_mb <= (confirmed_still_mb + 30)),
    spurious_full_gc' = false,
    young_churn_mb' = (young_churn_mb + 16),
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, movable_target_secs' = movable_target_secs, smp_floor_secs' = smp_floor_secs, phantom_still_bloat' = phantom_still_bloat,
    idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, mat_still_mb' = mat_still_mb, escalated_on_growth' = escalated_on_growth, dead_still_leaked' = dead_still_leaked,
  }

  action promote_still_growth_over_25pct: bool = all {
    (mat_still_mb < 300),
    mat_still_mb' = (confirmed_still_mb + 50),
    escalated_on_growth' = true,
    dead_still_leaked' = false,
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, movable_target_secs' = movable_target_secs, smp_floor_secs' = smp_floor_secs, phantom_still_bloat' = phantom_still_bloat,
    idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, young_churn_mb' = young_churn_mb, spurious_full_gc' = spurious_full_gc,
  }

  action step = any {
    resize_with_large_live_still,
    alloc_still_after_explicit_gc,
    promote_still_growth_over_25pct,
  }

  val no_noPhantomMovableStillBloat = not(((phantom_still_bloat == true) or (movable_target_secs > (live_mat_secs + (req_still_secs + 64)))))
  val no_noSmpFloorStillBloat = not((smp_floor_secs > (live_mat_secs + (req_still_secs + 64))))
  val no_noSpuriousStillFullGcStorm = not((spurious_full_gc == true))
  val no_noDeadMatureStillLeak = not(((dead_still_leaked == true) or ((mat_still_mb > (confirmed_still_mb + 30)) and (escalated_on_growth == false))))

  val invAll = all {
    no_noPhantomMovableStillBloat,
    no_noSmpFloorStillBloat,
    no_noSpuriousStillFullGcStorm,
    no_noDeadMatureStillLeak,
  }

  run safeStillSizingAndEscalationLifecycleTest =
    init
      .then(resize_with_large_live_still)
      .then(alloc_still_after_explicit_gc)
      .then(promote_still_growth_over_25pct)
      .expect(invAll)
}

module neg_spurious_still_full_gc_when_backoff_zero {
  var live_mat_secs: int
  var occ_still_secs: int
  var req_still_secs: int
  var movable_target_secs: int
  var smp_floor_secs: int
  var phantom_still_bloat: bool
  var idle_backoff: int
  var confirmed_still_mb: int
  var mat_still_mb: int
  var young_churn_mb: int
  var spurious_full_gc: bool
  var escalated_on_growth: bool
  var dead_still_leaked: bool

  action init = all {
    live_mat_secs' = 160,
    occ_still_secs' = 493,
    req_still_secs' = 16,
    movable_target_secs' = 192,
    smp_floor_secs' = 188,
    phantom_still_bloat' = false,
    idle_backoff' = 0,
    confirmed_still_mb' = 120,
    mat_still_mb' = 120,
    young_churn_mb' = 0,
    spurious_full_gc' = false,
    escalated_on_growth' = true,
    dead_still_leaked' = false,
  }

  action resize_with_large_live_still: bool = all {
    (occ_still_secs > 0),
    movable_target_secs' = (live_mat_secs + (req_still_secs + 16)),
    smp_floor_secs' = (live_mat_secs + (req_still_secs + 12)),
    phantom_still_bloat' = false,
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, mat_still_mb' = mat_still_mb,
    young_churn_mb' = young_churn_mb, spurious_full_gc' = spurious_full_gc, escalated_on_growth' = escalated_on_growth, dead_still_leaked' = dead_still_leaked,
  }

  action alloc_still_after_explicit_gc: bool = all {
    (idle_backoff == 0),
    (mat_still_mb <= (confirmed_still_mb + 30)),
    spurious_full_gc' = true,
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, movable_target_secs' = movable_target_secs, smp_floor_secs' = smp_floor_secs, phantom_still_bloat' = phantom_still_bloat,
    idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, mat_still_mb' = mat_still_mb, young_churn_mb' = young_churn_mb, escalated_on_growth' = escalated_on_growth, dead_still_leaked' = dead_still_leaked,
  }

  action promote_still_growth_over_25pct: bool = all {
    (mat_still_mb < 300),
    mat_still_mb' = (confirmed_still_mb + 50),
    escalated_on_growth' = true,
    dead_still_leaked' = false,
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, movable_target_secs' = movable_target_secs, smp_floor_secs' = smp_floor_secs, phantom_still_bloat' = phantom_still_bloat,
    idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, young_churn_mb' = young_churn_mb, spurious_full_gc' = spurious_full_gc,
  }

  action step = any {
    resize_with_large_live_still,
    alloc_still_after_explicit_gc,
    promote_still_growth_over_25pct,
  }

  val no_noPhantomMovableStillBloat = not(((phantom_still_bloat == true) or (movable_target_secs > (live_mat_secs + (req_still_secs + 64)))))
  val no_noSmpFloorStillBloat = not((smp_floor_secs > (live_mat_secs + (req_still_secs + 64))))
  val no_noSpuriousStillFullGcStorm = not((spurious_full_gc == true))
  val no_noDeadMatureStillLeak = not(((dead_still_leaked == true) or ((mat_still_mb > (confirmed_still_mb + 30)) and (escalated_on_growth == false))))

  val invAll = all {
    no_noPhantomMovableStillBloat,
    no_noSmpFloorStillBloat,
    no_noSpuriousStillFullGcStorm,
    no_noDeadMatureStillLeak,
  }

  run safeStillSizingAndEscalationLifecycleTest =
    init
      .then(resize_with_large_live_still)
      .then(alloc_still_after_explicit_gc)
      .then(promote_still_growth_over_25pct)
      .expect(invAll)
}

module neg_dead_mature_still_skip_growth_escalation {
  var live_mat_secs: int
  var occ_still_secs: int
  var req_still_secs: int
  var movable_target_secs: int
  var smp_floor_secs: int
  var phantom_still_bloat: bool
  var idle_backoff: int
  var confirmed_still_mb: int
  var mat_still_mb: int
  var young_churn_mb: int
  var spurious_full_gc: bool
  var escalated_on_growth: bool
  var dead_still_leaked: bool

  action init = all {
    live_mat_secs' = 160,
    occ_still_secs' = 493,
    req_still_secs' = 16,
    movable_target_secs' = 192,
    smp_floor_secs' = 188,
    phantom_still_bloat' = false,
    idle_backoff' = 0,
    confirmed_still_mb' = 120,
    mat_still_mb' = 120,
    young_churn_mb' = 0,
    spurious_full_gc' = false,
    escalated_on_growth' = true,
    dead_still_leaked' = false,
  }

  action resize_with_large_live_still: bool = all {
    (occ_still_secs > 0),
    movable_target_secs' = (live_mat_secs + (req_still_secs + 16)),
    smp_floor_secs' = (live_mat_secs + (req_still_secs + 12)),
    phantom_still_bloat' = false,
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, mat_still_mb' = mat_still_mb,
    young_churn_mb' = young_churn_mb, spurious_full_gc' = spurious_full_gc, escalated_on_growth' = escalated_on_growth, dead_still_leaked' = dead_still_leaked,
  }

  action alloc_still_after_explicit_gc: bool = all {
    (idle_backoff == 0),
    (mat_still_mb <= (confirmed_still_mb + 30)),
    spurious_full_gc' = false,
    young_churn_mb' = (young_churn_mb + 16),
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, movable_target_secs' = movable_target_secs, smp_floor_secs' = smp_floor_secs, phantom_still_bloat' = phantom_still_bloat,
    idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, mat_still_mb' = mat_still_mb, escalated_on_growth' = escalated_on_growth, dead_still_leaked' = dead_still_leaked,
  }

  action promote_still_growth_over_25pct: bool = all {
    (mat_still_mb < 300),
    mat_still_mb' = (confirmed_still_mb + 50),
    escalated_on_growth' = false,
    dead_still_leaked' = true,
    live_mat_secs' = live_mat_secs, occ_still_secs' = occ_still_secs, req_still_secs' = req_still_secs, movable_target_secs' = movable_target_secs, smp_floor_secs' = smp_floor_secs, phantom_still_bloat' = phantom_still_bloat,
    idle_backoff' = idle_backoff, confirmed_still_mb' = confirmed_still_mb, young_churn_mb' = young_churn_mb, spurious_full_gc' = spurious_full_gc,
  }

  action step = any {
    resize_with_large_live_still,
    alloc_still_after_explicit_gc,
    promote_still_growth_over_25pct,
  }

  val no_noPhantomMovableStillBloat = not(((phantom_still_bloat == true) or (movable_target_secs > (live_mat_secs + (req_still_secs + 64)))))
  val no_noSmpFloorStillBloat = not((smp_floor_secs > (live_mat_secs + (req_still_secs + 64))))
  val no_noSpuriousStillFullGcStorm = not((spurious_full_gc == true))
  val no_noDeadMatureStillLeak = not(((dead_still_leaked == true) or ((mat_still_mb > (confirmed_still_mb + 30)) and (escalated_on_growth == false))))

  val invAll = all {
    no_noPhantomMovableStillBloat,
    no_noSmpFloorStillBloat,
    no_noSpuriousStillFullGcStorm,
    no_noDeadMatureStillLeak,
  }

  run safeStillSizingAndEscalationLifecycleTest =
    init
      .then(resize_with_large_live_still)
      .then(alloc_still_after_explicit_gc)
      .then(promote_still_growth_over_25pct)
      .expect(invAll)
}
