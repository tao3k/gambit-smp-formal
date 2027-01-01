// Auto-generated via LeanPoo.Business.Concurrency (Scheme-MOP InterferenceMatrix -> Quint AST)

module gc_concurrency_interference_contracts {
  var phase: str
  var raceDetected: bool
  var active_still_sweep: bool
  var active_mutator_store_slot: bool
  var active_header_subtype_mut: bool
  var active_async_evac_cohort_ctrl: bool
  var active_mutator_wb_cache: bool
  var active_async_major_init: bool
  var active_still_write_barrier: bool
  var active_concurrent_marker: bool
  var active_concurrent_handshake_roots: bool
  var active_gcht_in_situ_rehash: bool
  var active_mature_shrink: bool
  var active_immix_nonmoving_sweep: bool

  action init = all {
    phase' = "IM_SYNC1",
    raceDetected' = false,
    active_still_sweep' = false,
    active_mutator_store_slot' = false,
    active_header_subtype_mut' = false,
    active_async_evac_cohort_ctrl' = false,
    active_mutator_wb_cache' = false,
    active_async_major_init' = false,
    active_still_write_barrier' = false,
    active_concurrent_marker' = false,
    active_concurrent_handshake_roots' = false,
    active_gcht_in_situ_rehash' = false,
    active_mature_shrink' = false,
    active_immix_nonmoving_sweep' = false,
  }

  action set_phase_IM_SYNC1: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC1"),
    phase' = "IM_SYNC1",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_IM_SYNC2: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC2"),
    phase' = "IM_SYNC2",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_MARK: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_MARK"),
    phase' = "CONCURRENT_MARK",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_SWEEP: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_SWEEP"),
    phase' = "CONCURRENT_SWEEP",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_sweep: bool = all {
    not(active_still_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_store_slot)),
    active_still_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_sweep: bool = all {
    active_still_sweep,
    active_still_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_store_slot: bool = all {
    not(active_mutator_store_slot),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_still_sweep)),
    active_mutator_store_slot' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_store_slot: bool = all {
    active_mutator_store_slot,
    active_mutator_store_slot' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_header_subtype_mut: bool = all {
    not(active_header_subtype_mut),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    active_header_subtype_mut' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_header_subtype_mut: bool = all {
    active_header_subtype_mut,
    active_header_subtype_mut' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_evac_cohort_ctrl: bool = all {
    not(active_async_evac_cohort_ctrl),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_mutator_wb_cache)),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_wb_cache)),
    active_async_evac_cohort_ctrl' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_evac_cohort_ctrl: bool = all {
    active_async_evac_cohort_ctrl,
    active_async_evac_cohort_ctrl' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_wb_cache: bool = all {
    not(active_mutator_wb_cache),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_async_evac_cohort_ctrl)),
    not(((phase == "CONCURRENT_SWEEP") and active_async_evac_cohort_ctrl)),
    active_mutator_wb_cache' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_wb_cache: bool = all {
    active_mutator_wb_cache,
    active_mutator_wb_cache' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_major_init: bool = all {
    not(active_async_major_init),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_still_write_barrier)),
    active_async_major_init' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_major_init: bool = all {
    active_async_major_init,
    active_async_major_init' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_write_barrier: bool = all {
    not(active_still_write_barrier),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_async_major_init)),
    active_still_write_barrier' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_write_barrier: bool = all {
    active_still_write_barrier,
    active_still_write_barrier' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_marker: bool = all {
    not(active_concurrent_marker),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_header_subtype_mut)),
    not(((phase == "CONCURRENT_MARK") and active_gcht_in_situ_rehash)),
    active_concurrent_marker' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_marker: bool = all {
    active_concurrent_marker,
    active_concurrent_marker' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_handshake_roots: bool = all {
    not(active_concurrent_handshake_roots),
    (phase == "IM_SYNC2"),
    not(((phase == "IM_SYNC2") and active_gcht_in_situ_rehash)),
    active_concurrent_handshake_roots' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_handshake_roots: bool = all {
    active_concurrent_handshake_roots,
    active_concurrent_handshake_roots' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_gcht_in_situ_rehash: bool = all {
    not(active_gcht_in_situ_rehash),
    or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  },
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    not(((phase == "IM_SYNC2") and active_concurrent_handshake_roots)),
    active_gcht_in_situ_rehash' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_gcht_in_situ_rehash: bool = all {
    active_gcht_in_situ_rehash,
    active_gcht_in_situ_rehash' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mature_shrink: bool = all {
    not(active_mature_shrink),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_immix_nonmoving_sweep)),
    active_mature_shrink' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mature_shrink: bool = all {
    active_mature_shrink,
    active_mature_shrink' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_immix_nonmoving_sweep: bool = all {
    not(active_immix_nonmoving_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mature_shrink)),
    active_immix_nonmoving_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
  }

  action exit_immix_nonmoving_sweep: bool = all {
    active_immix_nonmoving_sweep,
    active_immix_nonmoving_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_mature_shrink' = active_mature_shrink,
  }

  action step = any {
    set_phase_IM_SYNC1,
    set_phase_IM_SYNC2,
    set_phase_CONCURRENT_MARK,
    set_phase_CONCURRENT_SWEEP,
    enter_still_sweep,
    exit_still_sweep,
    enter_mutator_store_slot,
    exit_mutator_store_slot,
    enter_header_subtype_mut,
    exit_header_subtype_mut,
    enter_async_evac_cohort_ctrl,
    exit_async_evac_cohort_ctrl,
    enter_mutator_wb_cache,
    exit_mutator_wb_cache,
    enter_async_major_init,
    exit_async_major_init,
    enter_still_write_barrier,
    exit_still_write_barrier,
    enter_concurrent_marker,
    exit_concurrent_marker,
    enter_concurrent_handshake_roots,
    exit_concurrent_handshake_roots,
    enter_gcht_in_situ_rehash,
    exit_gcht_in_situ_rehash,
    enter_mature_shrink,
    exit_mature_shrink,
    enter_immix_nonmoving_sweep,
    exit_immix_nonmoving_sweep,
  }

  val no_concurrent_data_race = not(raceDetected)
  val phase_valid = or {
    (phase == "IM_SYNC1"),
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK"),
    (phase == "CONCURRENT_SWEEP")
  }
  val ops_in_declared_phases = and {
    (not(active_still_sweep) or (phase == "CONCURRENT_SWEEP")),
    (not(active_mutator_store_slot) or (phase == "CONCURRENT_SWEEP")),
    (not(active_header_subtype_mut) or (phase == "CONCURRENT_MARK")),
    (not(active_async_evac_cohort_ctrl) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_mutator_wb_cache) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_async_major_init) or (phase == "IM_SYNC1")),
    (not(active_still_write_barrier) or (phase == "IM_SYNC1")),
    (not(active_concurrent_marker) or (phase == "CONCURRENT_MARK")),
    (not(active_concurrent_handshake_roots) or (phase == "IM_SYNC2")),
    (not(active_gcht_in_situ_rehash) or or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  }),
    (not(active_mature_shrink) or (phase == "CONCURRENT_SWEEP")),
    (not(active_immix_nonmoving_sweep) or (phase == "CONCURRENT_SWEEP"))
  }

  val invAll = all {
    no_concurrent_data_race,
    phase_valid,
    ops_in_declared_phases,
  }
}

module gc_concurrency_interference_contracts_mutant_0_drop_still_sweep_mutator_store_slot_ps_wb_hot_still_obj {
  var phase: str
  var raceDetected: bool
  var active_still_sweep: bool
  var active_mutator_store_slot: bool
  var active_header_subtype_mut: bool
  var active_async_evac_cohort_ctrl: bool
  var active_mutator_wb_cache: bool
  var active_async_major_init: bool
  var active_still_write_barrier: bool
  var active_concurrent_marker: bool
  var active_concurrent_handshake_roots: bool
  var active_gcht_in_situ_rehash: bool
  var active_mature_shrink: bool
  var active_immix_nonmoving_sweep: bool

  action init = all {
    phase' = "IM_SYNC1",
    raceDetected' = false,
    active_still_sweep' = false,
    active_mutator_store_slot' = false,
    active_header_subtype_mut' = false,
    active_async_evac_cohort_ctrl' = false,
    active_mutator_wb_cache' = false,
    active_async_major_init' = false,
    active_still_write_barrier' = false,
    active_concurrent_marker' = false,
    active_concurrent_handshake_roots' = false,
    active_gcht_in_situ_rehash' = false,
    active_mature_shrink' = false,
    active_immix_nonmoving_sweep' = false,
  }

  action set_phase_IM_SYNC1: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC1"),
    phase' = "IM_SYNC1",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_IM_SYNC2: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC2"),
    phase' = "IM_SYNC2",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_MARK: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_MARK"),
    phase' = "CONCURRENT_MARK",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_SWEEP: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_SWEEP"),
    phase' = "CONCURRENT_SWEEP",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_sweep: bool = all {
    not(active_still_sweep),
    (phase == "CONCURRENT_SWEEP"),
    active_still_sweep' = true,
    raceDetected' = (raceDetected or ((phase == "CONCURRENT_SWEEP") and active_mutator_store_slot)),
    phase' = phase, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_sweep: bool = all {
    active_still_sweep,
    active_still_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_store_slot: bool = all {
    not(active_mutator_store_slot),
    (phase == "CONCURRENT_SWEEP"),
    active_mutator_store_slot' = true,
    raceDetected' = (raceDetected or ((phase == "CONCURRENT_SWEEP") and active_still_sweep)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_store_slot: bool = all {
    active_mutator_store_slot,
    active_mutator_store_slot' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_header_subtype_mut: bool = all {
    not(active_header_subtype_mut),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    active_header_subtype_mut' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_header_subtype_mut: bool = all {
    active_header_subtype_mut,
    active_header_subtype_mut' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_evac_cohort_ctrl: bool = all {
    not(active_async_evac_cohort_ctrl),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_mutator_wb_cache)),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_wb_cache)),
    active_async_evac_cohort_ctrl' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_evac_cohort_ctrl: bool = all {
    active_async_evac_cohort_ctrl,
    active_async_evac_cohort_ctrl' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_wb_cache: bool = all {
    not(active_mutator_wb_cache),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_async_evac_cohort_ctrl)),
    not(((phase == "CONCURRENT_SWEEP") and active_async_evac_cohort_ctrl)),
    active_mutator_wb_cache' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_wb_cache: bool = all {
    active_mutator_wb_cache,
    active_mutator_wb_cache' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_major_init: bool = all {
    not(active_async_major_init),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_still_write_barrier)),
    active_async_major_init' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_major_init: bool = all {
    active_async_major_init,
    active_async_major_init' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_write_barrier: bool = all {
    not(active_still_write_barrier),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_async_major_init)),
    active_still_write_barrier' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_write_barrier: bool = all {
    active_still_write_barrier,
    active_still_write_barrier' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_marker: bool = all {
    not(active_concurrent_marker),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_header_subtype_mut)),
    not(((phase == "CONCURRENT_MARK") and active_gcht_in_situ_rehash)),
    active_concurrent_marker' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_marker: bool = all {
    active_concurrent_marker,
    active_concurrent_marker' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_handshake_roots: bool = all {
    not(active_concurrent_handshake_roots),
    (phase == "IM_SYNC2"),
    not(((phase == "IM_SYNC2") and active_gcht_in_situ_rehash)),
    active_concurrent_handshake_roots' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_handshake_roots: bool = all {
    active_concurrent_handshake_roots,
    active_concurrent_handshake_roots' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_gcht_in_situ_rehash: bool = all {
    not(active_gcht_in_situ_rehash),
    or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  },
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    not(((phase == "IM_SYNC2") and active_concurrent_handshake_roots)),
    active_gcht_in_situ_rehash' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_gcht_in_situ_rehash: bool = all {
    active_gcht_in_situ_rehash,
    active_gcht_in_situ_rehash' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mature_shrink: bool = all {
    not(active_mature_shrink),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_immix_nonmoving_sweep)),
    active_mature_shrink' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mature_shrink: bool = all {
    active_mature_shrink,
    active_mature_shrink' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_immix_nonmoving_sweep: bool = all {
    not(active_immix_nonmoving_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mature_shrink)),
    active_immix_nonmoving_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
  }

  action exit_immix_nonmoving_sweep: bool = all {
    active_immix_nonmoving_sweep,
    active_immix_nonmoving_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_mature_shrink' = active_mature_shrink,
  }

  action step = any {
    set_phase_IM_SYNC1,
    set_phase_IM_SYNC2,
    set_phase_CONCURRENT_MARK,
    set_phase_CONCURRENT_SWEEP,
    enter_still_sweep,
    exit_still_sweep,
    enter_mutator_store_slot,
    exit_mutator_store_slot,
    enter_header_subtype_mut,
    exit_header_subtype_mut,
    enter_async_evac_cohort_ctrl,
    exit_async_evac_cohort_ctrl,
    enter_mutator_wb_cache,
    exit_mutator_wb_cache,
    enter_async_major_init,
    exit_async_major_init,
    enter_still_write_barrier,
    exit_still_write_barrier,
    enter_concurrent_marker,
    exit_concurrent_marker,
    enter_concurrent_handshake_roots,
    exit_concurrent_handshake_roots,
    enter_gcht_in_situ_rehash,
    exit_gcht_in_situ_rehash,
    enter_mature_shrink,
    exit_mature_shrink,
    enter_immix_nonmoving_sweep,
    exit_immix_nonmoving_sweep,
  }

  val no_concurrent_data_race = not(raceDetected)
  val phase_valid = or {
    (phase == "IM_SYNC1"),
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK"),
    (phase == "CONCURRENT_SWEEP")
  }
  val ops_in_declared_phases = and {
    (not(active_still_sweep) or (phase == "CONCURRENT_SWEEP")),
    (not(active_mutator_store_slot) or (phase == "CONCURRENT_SWEEP")),
    (not(active_header_subtype_mut) or (phase == "CONCURRENT_MARK")),
    (not(active_async_evac_cohort_ctrl) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_mutator_wb_cache) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_async_major_init) or (phase == "IM_SYNC1")),
    (not(active_still_write_barrier) or (phase == "IM_SYNC1")),
    (not(active_concurrent_marker) or (phase == "CONCURRENT_MARK")),
    (not(active_concurrent_handshake_roots) or (phase == "IM_SYNC2")),
    (not(active_gcht_in_situ_rehash) or or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  }),
    (not(active_mature_shrink) or (phase == "CONCURRENT_SWEEP")),
    (not(active_immix_nonmoving_sweep) or (phase == "CONCURRENT_SWEEP"))
  }

  val invAll = all {
    no_concurrent_data_race,
    phase_valid,
    ops_in_declared_phases,
  }
}

module gc_concurrency_interference_contracts_mutant_1_drop_header_subtype_mut_concurrent_marker_obj_header_and_weak_flags {
  var phase: str
  var raceDetected: bool
  var active_still_sweep: bool
  var active_mutator_store_slot: bool
  var active_header_subtype_mut: bool
  var active_async_evac_cohort_ctrl: bool
  var active_mutator_wb_cache: bool
  var active_async_major_init: bool
  var active_still_write_barrier: bool
  var active_concurrent_marker: bool
  var active_concurrent_handshake_roots: bool
  var active_gcht_in_situ_rehash: bool
  var active_mature_shrink: bool
  var active_immix_nonmoving_sweep: bool

  action init = all {
    phase' = "IM_SYNC1",
    raceDetected' = false,
    active_still_sweep' = false,
    active_mutator_store_slot' = false,
    active_header_subtype_mut' = false,
    active_async_evac_cohort_ctrl' = false,
    active_mutator_wb_cache' = false,
    active_async_major_init' = false,
    active_still_write_barrier' = false,
    active_concurrent_marker' = false,
    active_concurrent_handshake_roots' = false,
    active_gcht_in_situ_rehash' = false,
    active_mature_shrink' = false,
    active_immix_nonmoving_sweep' = false,
  }

  action set_phase_IM_SYNC1: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC1"),
    phase' = "IM_SYNC1",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_IM_SYNC2: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC2"),
    phase' = "IM_SYNC2",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_MARK: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_MARK"),
    phase' = "CONCURRENT_MARK",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_SWEEP: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_SWEEP"),
    phase' = "CONCURRENT_SWEEP",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_sweep: bool = all {
    not(active_still_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_store_slot)),
    active_still_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_sweep: bool = all {
    active_still_sweep,
    active_still_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_store_slot: bool = all {
    not(active_mutator_store_slot),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_still_sweep)),
    active_mutator_store_slot' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_store_slot: bool = all {
    active_mutator_store_slot,
    active_mutator_store_slot' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_header_subtype_mut: bool = all {
    not(active_header_subtype_mut),
    (phase == "CONCURRENT_MARK"),
    active_header_subtype_mut' = true,
    raceDetected' = (raceDetected or ((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_header_subtype_mut: bool = all {
    active_header_subtype_mut,
    active_header_subtype_mut' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_evac_cohort_ctrl: bool = all {
    not(active_async_evac_cohort_ctrl),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_mutator_wb_cache)),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_wb_cache)),
    active_async_evac_cohort_ctrl' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_evac_cohort_ctrl: bool = all {
    active_async_evac_cohort_ctrl,
    active_async_evac_cohort_ctrl' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_wb_cache: bool = all {
    not(active_mutator_wb_cache),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_async_evac_cohort_ctrl)),
    not(((phase == "CONCURRENT_SWEEP") and active_async_evac_cohort_ctrl)),
    active_mutator_wb_cache' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_wb_cache: bool = all {
    active_mutator_wb_cache,
    active_mutator_wb_cache' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_major_init: bool = all {
    not(active_async_major_init),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_still_write_barrier)),
    active_async_major_init' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_major_init: bool = all {
    active_async_major_init,
    active_async_major_init' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_write_barrier: bool = all {
    not(active_still_write_barrier),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_async_major_init)),
    active_still_write_barrier' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_write_barrier: bool = all {
    active_still_write_barrier,
    active_still_write_barrier' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_marker: bool = all {
    not(active_concurrent_marker),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_gcht_in_situ_rehash)),
    active_concurrent_marker' = true,
    raceDetected' = (raceDetected or ((phase == "CONCURRENT_MARK") and active_header_subtype_mut)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_marker: bool = all {
    active_concurrent_marker,
    active_concurrent_marker' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_handshake_roots: bool = all {
    not(active_concurrent_handshake_roots),
    (phase == "IM_SYNC2"),
    not(((phase == "IM_SYNC2") and active_gcht_in_situ_rehash)),
    active_concurrent_handshake_roots' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_handshake_roots: bool = all {
    active_concurrent_handshake_roots,
    active_concurrent_handshake_roots' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_gcht_in_situ_rehash: bool = all {
    not(active_gcht_in_situ_rehash),
    or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  },
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    not(((phase == "IM_SYNC2") and active_concurrent_handshake_roots)),
    active_gcht_in_situ_rehash' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_gcht_in_situ_rehash: bool = all {
    active_gcht_in_situ_rehash,
    active_gcht_in_situ_rehash' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mature_shrink: bool = all {
    not(active_mature_shrink),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_immix_nonmoving_sweep)),
    active_mature_shrink' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mature_shrink: bool = all {
    active_mature_shrink,
    active_mature_shrink' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_immix_nonmoving_sweep: bool = all {
    not(active_immix_nonmoving_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mature_shrink)),
    active_immix_nonmoving_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
  }

  action exit_immix_nonmoving_sweep: bool = all {
    active_immix_nonmoving_sweep,
    active_immix_nonmoving_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_mature_shrink' = active_mature_shrink,
  }

  action step = any {
    set_phase_IM_SYNC1,
    set_phase_IM_SYNC2,
    set_phase_CONCURRENT_MARK,
    set_phase_CONCURRENT_SWEEP,
    enter_still_sweep,
    exit_still_sweep,
    enter_mutator_store_slot,
    exit_mutator_store_slot,
    enter_header_subtype_mut,
    exit_header_subtype_mut,
    enter_async_evac_cohort_ctrl,
    exit_async_evac_cohort_ctrl,
    enter_mutator_wb_cache,
    exit_mutator_wb_cache,
    enter_async_major_init,
    exit_async_major_init,
    enter_still_write_barrier,
    exit_still_write_barrier,
    enter_concurrent_marker,
    exit_concurrent_marker,
    enter_concurrent_handshake_roots,
    exit_concurrent_handshake_roots,
    enter_gcht_in_situ_rehash,
    exit_gcht_in_situ_rehash,
    enter_mature_shrink,
    exit_mature_shrink,
    enter_immix_nonmoving_sweep,
    exit_immix_nonmoving_sweep,
  }

  val no_concurrent_data_race = not(raceDetected)
  val phase_valid = or {
    (phase == "IM_SYNC1"),
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK"),
    (phase == "CONCURRENT_SWEEP")
  }
  val ops_in_declared_phases = and {
    (not(active_still_sweep) or (phase == "CONCURRENT_SWEEP")),
    (not(active_mutator_store_slot) or (phase == "CONCURRENT_SWEEP")),
    (not(active_header_subtype_mut) or (phase == "CONCURRENT_MARK")),
    (not(active_async_evac_cohort_ctrl) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_mutator_wb_cache) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_async_major_init) or (phase == "IM_SYNC1")),
    (not(active_still_write_barrier) or (phase == "IM_SYNC1")),
    (not(active_concurrent_marker) or (phase == "CONCURRENT_MARK")),
    (not(active_concurrent_handshake_roots) or (phase == "IM_SYNC2")),
    (not(active_gcht_in_situ_rehash) or or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  }),
    (not(active_mature_shrink) or (phase == "CONCURRENT_SWEEP")),
    (not(active_immix_nonmoving_sweep) or (phase == "CONCURRENT_SWEEP"))
  }

  val invAll = all {
    no_concurrent_data_race,
    phase_valid,
    ops_in_declared_phases,
  }
}

module gc_concurrency_interference_contracts_mutant_2_drop_async_evac_cohort_ctrl_mutator_wb_cache_ps_wb_card_cache {
  var phase: str
  var raceDetected: bool
  var active_still_sweep: bool
  var active_mutator_store_slot: bool
  var active_header_subtype_mut: bool
  var active_async_evac_cohort_ctrl: bool
  var active_mutator_wb_cache: bool
  var active_async_major_init: bool
  var active_still_write_barrier: bool
  var active_concurrent_marker: bool
  var active_concurrent_handshake_roots: bool
  var active_gcht_in_situ_rehash: bool
  var active_mature_shrink: bool
  var active_immix_nonmoving_sweep: bool

  action init = all {
    phase' = "IM_SYNC1",
    raceDetected' = false,
    active_still_sweep' = false,
    active_mutator_store_slot' = false,
    active_header_subtype_mut' = false,
    active_async_evac_cohort_ctrl' = false,
    active_mutator_wb_cache' = false,
    active_async_major_init' = false,
    active_still_write_barrier' = false,
    active_concurrent_marker' = false,
    active_concurrent_handshake_roots' = false,
    active_gcht_in_situ_rehash' = false,
    active_mature_shrink' = false,
    active_immix_nonmoving_sweep' = false,
  }

  action set_phase_IM_SYNC1: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC1"),
    phase' = "IM_SYNC1",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_IM_SYNC2: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC2"),
    phase' = "IM_SYNC2",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_MARK: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_MARK"),
    phase' = "CONCURRENT_MARK",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_SWEEP: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_SWEEP"),
    phase' = "CONCURRENT_SWEEP",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_sweep: bool = all {
    not(active_still_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_store_slot)),
    active_still_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_sweep: bool = all {
    active_still_sweep,
    active_still_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_store_slot: bool = all {
    not(active_mutator_store_slot),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_still_sweep)),
    active_mutator_store_slot' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_store_slot: bool = all {
    active_mutator_store_slot,
    active_mutator_store_slot' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_header_subtype_mut: bool = all {
    not(active_header_subtype_mut),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    active_header_subtype_mut' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_header_subtype_mut: bool = all {
    active_header_subtype_mut,
    active_header_subtype_mut' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_evac_cohort_ctrl: bool = all {
    not(active_async_evac_cohort_ctrl),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_wb_cache)),
    active_async_evac_cohort_ctrl' = true,
    raceDetected' = (raceDetected or ((phase == "IM_SYNC1") and active_mutator_wb_cache)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_evac_cohort_ctrl: bool = all {
    active_async_evac_cohort_ctrl,
    active_async_evac_cohort_ctrl' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_wb_cache: bool = all {
    not(active_mutator_wb_cache),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "CONCURRENT_SWEEP") and active_async_evac_cohort_ctrl)),
    active_mutator_wb_cache' = true,
    raceDetected' = (raceDetected or ((phase == "IM_SYNC1") and active_async_evac_cohort_ctrl)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_wb_cache: bool = all {
    active_mutator_wb_cache,
    active_mutator_wb_cache' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_major_init: bool = all {
    not(active_async_major_init),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_still_write_barrier)),
    active_async_major_init' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_major_init: bool = all {
    active_async_major_init,
    active_async_major_init' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_write_barrier: bool = all {
    not(active_still_write_barrier),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_async_major_init)),
    active_still_write_barrier' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_write_barrier: bool = all {
    active_still_write_barrier,
    active_still_write_barrier' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_marker: bool = all {
    not(active_concurrent_marker),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_header_subtype_mut)),
    not(((phase == "CONCURRENT_MARK") and active_gcht_in_situ_rehash)),
    active_concurrent_marker' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_marker: bool = all {
    active_concurrent_marker,
    active_concurrent_marker' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_handshake_roots: bool = all {
    not(active_concurrent_handshake_roots),
    (phase == "IM_SYNC2"),
    not(((phase == "IM_SYNC2") and active_gcht_in_situ_rehash)),
    active_concurrent_handshake_roots' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_handshake_roots: bool = all {
    active_concurrent_handshake_roots,
    active_concurrent_handshake_roots' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_gcht_in_situ_rehash: bool = all {
    not(active_gcht_in_situ_rehash),
    or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  },
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    not(((phase == "IM_SYNC2") and active_concurrent_handshake_roots)),
    active_gcht_in_situ_rehash' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_gcht_in_situ_rehash: bool = all {
    active_gcht_in_situ_rehash,
    active_gcht_in_situ_rehash' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mature_shrink: bool = all {
    not(active_mature_shrink),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_immix_nonmoving_sweep)),
    active_mature_shrink' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mature_shrink: bool = all {
    active_mature_shrink,
    active_mature_shrink' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_immix_nonmoving_sweep: bool = all {
    not(active_immix_nonmoving_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mature_shrink)),
    active_immix_nonmoving_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
  }

  action exit_immix_nonmoving_sweep: bool = all {
    active_immix_nonmoving_sweep,
    active_immix_nonmoving_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_mature_shrink' = active_mature_shrink,
  }

  action step = any {
    set_phase_IM_SYNC1,
    set_phase_IM_SYNC2,
    set_phase_CONCURRENT_MARK,
    set_phase_CONCURRENT_SWEEP,
    enter_still_sweep,
    exit_still_sweep,
    enter_mutator_store_slot,
    exit_mutator_store_slot,
    enter_header_subtype_mut,
    exit_header_subtype_mut,
    enter_async_evac_cohort_ctrl,
    exit_async_evac_cohort_ctrl,
    enter_mutator_wb_cache,
    exit_mutator_wb_cache,
    enter_async_major_init,
    exit_async_major_init,
    enter_still_write_barrier,
    exit_still_write_barrier,
    enter_concurrent_marker,
    exit_concurrent_marker,
    enter_concurrent_handshake_roots,
    exit_concurrent_handshake_roots,
    enter_gcht_in_situ_rehash,
    exit_gcht_in_situ_rehash,
    enter_mature_shrink,
    exit_mature_shrink,
    enter_immix_nonmoving_sweep,
    exit_immix_nonmoving_sweep,
  }

  val no_concurrent_data_race = not(raceDetected)
  val phase_valid = or {
    (phase == "IM_SYNC1"),
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK"),
    (phase == "CONCURRENT_SWEEP")
  }
  val ops_in_declared_phases = and {
    (not(active_still_sweep) or (phase == "CONCURRENT_SWEEP")),
    (not(active_mutator_store_slot) or (phase == "CONCURRENT_SWEEP")),
    (not(active_header_subtype_mut) or (phase == "CONCURRENT_MARK")),
    (not(active_async_evac_cohort_ctrl) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_mutator_wb_cache) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_async_major_init) or (phase == "IM_SYNC1")),
    (not(active_still_write_barrier) or (phase == "IM_SYNC1")),
    (not(active_concurrent_marker) or (phase == "CONCURRENT_MARK")),
    (not(active_concurrent_handshake_roots) or (phase == "IM_SYNC2")),
    (not(active_gcht_in_situ_rehash) or or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  }),
    (not(active_mature_shrink) or (phase == "CONCURRENT_SWEEP")),
    (not(active_immix_nonmoving_sweep) or (phase == "CONCURRENT_SWEEP"))
  }

  val invAll = all {
    no_concurrent_data_race,
    phase_valid,
    ops_in_declared_phases,
  }
}

module gc_concurrency_interference_contracts_mutant_3_drop_async_evac_cohort_ctrl_mutator_wb_cache_ps_wb_card_cache {
  var phase: str
  var raceDetected: bool
  var active_still_sweep: bool
  var active_mutator_store_slot: bool
  var active_header_subtype_mut: bool
  var active_async_evac_cohort_ctrl: bool
  var active_mutator_wb_cache: bool
  var active_async_major_init: bool
  var active_still_write_barrier: bool
  var active_concurrent_marker: bool
  var active_concurrent_handshake_roots: bool
  var active_gcht_in_situ_rehash: bool
  var active_mature_shrink: bool
  var active_immix_nonmoving_sweep: bool

  action init = all {
    phase' = "IM_SYNC1",
    raceDetected' = false,
    active_still_sweep' = false,
    active_mutator_store_slot' = false,
    active_header_subtype_mut' = false,
    active_async_evac_cohort_ctrl' = false,
    active_mutator_wb_cache' = false,
    active_async_major_init' = false,
    active_still_write_barrier' = false,
    active_concurrent_marker' = false,
    active_concurrent_handshake_roots' = false,
    active_gcht_in_situ_rehash' = false,
    active_mature_shrink' = false,
    active_immix_nonmoving_sweep' = false,
  }

  action set_phase_IM_SYNC1: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC1"),
    phase' = "IM_SYNC1",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_IM_SYNC2: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC2"),
    phase' = "IM_SYNC2",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_MARK: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_MARK"),
    phase' = "CONCURRENT_MARK",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_SWEEP: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_SWEEP"),
    phase' = "CONCURRENT_SWEEP",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_sweep: bool = all {
    not(active_still_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_store_slot)),
    active_still_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_sweep: bool = all {
    active_still_sweep,
    active_still_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_store_slot: bool = all {
    not(active_mutator_store_slot),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_still_sweep)),
    active_mutator_store_slot' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_store_slot: bool = all {
    active_mutator_store_slot,
    active_mutator_store_slot' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_header_subtype_mut: bool = all {
    not(active_header_subtype_mut),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    active_header_subtype_mut' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_header_subtype_mut: bool = all {
    active_header_subtype_mut,
    active_header_subtype_mut' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_evac_cohort_ctrl: bool = all {
    not(active_async_evac_cohort_ctrl),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_mutator_wb_cache)),
    active_async_evac_cohort_ctrl' = true,
    raceDetected' = (raceDetected or ((phase == "CONCURRENT_SWEEP") and active_mutator_wb_cache)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_evac_cohort_ctrl: bool = all {
    active_async_evac_cohort_ctrl,
    active_async_evac_cohort_ctrl' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_wb_cache: bool = all {
    not(active_mutator_wb_cache),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_async_evac_cohort_ctrl)),
    active_mutator_wb_cache' = true,
    raceDetected' = (raceDetected or ((phase == "CONCURRENT_SWEEP") and active_async_evac_cohort_ctrl)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_wb_cache: bool = all {
    active_mutator_wb_cache,
    active_mutator_wb_cache' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_major_init: bool = all {
    not(active_async_major_init),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_still_write_barrier)),
    active_async_major_init' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_major_init: bool = all {
    active_async_major_init,
    active_async_major_init' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_write_barrier: bool = all {
    not(active_still_write_barrier),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_async_major_init)),
    active_still_write_barrier' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_write_barrier: bool = all {
    active_still_write_barrier,
    active_still_write_barrier' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_marker: bool = all {
    not(active_concurrent_marker),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_header_subtype_mut)),
    not(((phase == "CONCURRENT_MARK") and active_gcht_in_situ_rehash)),
    active_concurrent_marker' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_marker: bool = all {
    active_concurrent_marker,
    active_concurrent_marker' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_handshake_roots: bool = all {
    not(active_concurrent_handshake_roots),
    (phase == "IM_SYNC2"),
    not(((phase == "IM_SYNC2") and active_gcht_in_situ_rehash)),
    active_concurrent_handshake_roots' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_handshake_roots: bool = all {
    active_concurrent_handshake_roots,
    active_concurrent_handshake_roots' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_gcht_in_situ_rehash: bool = all {
    not(active_gcht_in_situ_rehash),
    or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  },
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    not(((phase == "IM_SYNC2") and active_concurrent_handshake_roots)),
    active_gcht_in_situ_rehash' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_gcht_in_situ_rehash: bool = all {
    active_gcht_in_situ_rehash,
    active_gcht_in_situ_rehash' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mature_shrink: bool = all {
    not(active_mature_shrink),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_immix_nonmoving_sweep)),
    active_mature_shrink' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mature_shrink: bool = all {
    active_mature_shrink,
    active_mature_shrink' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_immix_nonmoving_sweep: bool = all {
    not(active_immix_nonmoving_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mature_shrink)),
    active_immix_nonmoving_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
  }

  action exit_immix_nonmoving_sweep: bool = all {
    active_immix_nonmoving_sweep,
    active_immix_nonmoving_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_mature_shrink' = active_mature_shrink,
  }

  action step = any {
    set_phase_IM_SYNC1,
    set_phase_IM_SYNC2,
    set_phase_CONCURRENT_MARK,
    set_phase_CONCURRENT_SWEEP,
    enter_still_sweep,
    exit_still_sweep,
    enter_mutator_store_slot,
    exit_mutator_store_slot,
    enter_header_subtype_mut,
    exit_header_subtype_mut,
    enter_async_evac_cohort_ctrl,
    exit_async_evac_cohort_ctrl,
    enter_mutator_wb_cache,
    exit_mutator_wb_cache,
    enter_async_major_init,
    exit_async_major_init,
    enter_still_write_barrier,
    exit_still_write_barrier,
    enter_concurrent_marker,
    exit_concurrent_marker,
    enter_concurrent_handshake_roots,
    exit_concurrent_handshake_roots,
    enter_gcht_in_situ_rehash,
    exit_gcht_in_situ_rehash,
    enter_mature_shrink,
    exit_mature_shrink,
    enter_immix_nonmoving_sweep,
    exit_immix_nonmoving_sweep,
  }

  val no_concurrent_data_race = not(raceDetected)
  val phase_valid = or {
    (phase == "IM_SYNC1"),
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK"),
    (phase == "CONCURRENT_SWEEP")
  }
  val ops_in_declared_phases = and {
    (not(active_still_sweep) or (phase == "CONCURRENT_SWEEP")),
    (not(active_mutator_store_slot) or (phase == "CONCURRENT_SWEEP")),
    (not(active_header_subtype_mut) or (phase == "CONCURRENT_MARK")),
    (not(active_async_evac_cohort_ctrl) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_mutator_wb_cache) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_async_major_init) or (phase == "IM_SYNC1")),
    (not(active_still_write_barrier) or (phase == "IM_SYNC1")),
    (not(active_concurrent_marker) or (phase == "CONCURRENT_MARK")),
    (not(active_concurrent_handshake_roots) or (phase == "IM_SYNC2")),
    (not(active_gcht_in_situ_rehash) or or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  }),
    (not(active_mature_shrink) or (phase == "CONCURRENT_SWEEP")),
    (not(active_immix_nonmoving_sweep) or (phase == "CONCURRENT_SWEEP"))
  }

  val invAll = all {
    no_concurrent_data_race,
    phase_valid,
    ops_in_declared_phases,
  }
}

module gc_concurrency_interference_contracts_mutant_4_drop_async_major_init_still_write_barrier_still_mark_word {
  var phase: str
  var raceDetected: bool
  var active_still_sweep: bool
  var active_mutator_store_slot: bool
  var active_header_subtype_mut: bool
  var active_async_evac_cohort_ctrl: bool
  var active_mutator_wb_cache: bool
  var active_async_major_init: bool
  var active_still_write_barrier: bool
  var active_concurrent_marker: bool
  var active_concurrent_handshake_roots: bool
  var active_gcht_in_situ_rehash: bool
  var active_mature_shrink: bool
  var active_immix_nonmoving_sweep: bool

  action init = all {
    phase' = "IM_SYNC1",
    raceDetected' = false,
    active_still_sweep' = false,
    active_mutator_store_slot' = false,
    active_header_subtype_mut' = false,
    active_async_evac_cohort_ctrl' = false,
    active_mutator_wb_cache' = false,
    active_async_major_init' = false,
    active_still_write_barrier' = false,
    active_concurrent_marker' = false,
    active_concurrent_handshake_roots' = false,
    active_gcht_in_situ_rehash' = false,
    active_mature_shrink' = false,
    active_immix_nonmoving_sweep' = false,
  }

  action set_phase_IM_SYNC1: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC1"),
    phase' = "IM_SYNC1",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_IM_SYNC2: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC2"),
    phase' = "IM_SYNC2",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_MARK: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_MARK"),
    phase' = "CONCURRENT_MARK",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_SWEEP: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_SWEEP"),
    phase' = "CONCURRENT_SWEEP",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_sweep: bool = all {
    not(active_still_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_store_slot)),
    active_still_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_sweep: bool = all {
    active_still_sweep,
    active_still_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_store_slot: bool = all {
    not(active_mutator_store_slot),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_still_sweep)),
    active_mutator_store_slot' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_store_slot: bool = all {
    active_mutator_store_slot,
    active_mutator_store_slot' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_header_subtype_mut: bool = all {
    not(active_header_subtype_mut),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    active_header_subtype_mut' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_header_subtype_mut: bool = all {
    active_header_subtype_mut,
    active_header_subtype_mut' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_evac_cohort_ctrl: bool = all {
    not(active_async_evac_cohort_ctrl),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_mutator_wb_cache)),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_wb_cache)),
    active_async_evac_cohort_ctrl' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_evac_cohort_ctrl: bool = all {
    active_async_evac_cohort_ctrl,
    active_async_evac_cohort_ctrl' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_wb_cache: bool = all {
    not(active_mutator_wb_cache),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_async_evac_cohort_ctrl)),
    not(((phase == "CONCURRENT_SWEEP") and active_async_evac_cohort_ctrl)),
    active_mutator_wb_cache' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_wb_cache: bool = all {
    active_mutator_wb_cache,
    active_mutator_wb_cache' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_major_init: bool = all {
    not(active_async_major_init),
    (phase == "IM_SYNC1"),
    active_async_major_init' = true,
    raceDetected' = (raceDetected or ((phase == "IM_SYNC1") and active_still_write_barrier)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_major_init: bool = all {
    active_async_major_init,
    active_async_major_init' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_write_barrier: bool = all {
    not(active_still_write_barrier),
    (phase == "IM_SYNC1"),
    active_still_write_barrier' = true,
    raceDetected' = (raceDetected or ((phase == "IM_SYNC1") and active_async_major_init)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_write_barrier: bool = all {
    active_still_write_barrier,
    active_still_write_barrier' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_marker: bool = all {
    not(active_concurrent_marker),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_header_subtype_mut)),
    not(((phase == "CONCURRENT_MARK") and active_gcht_in_situ_rehash)),
    active_concurrent_marker' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_marker: bool = all {
    active_concurrent_marker,
    active_concurrent_marker' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_handshake_roots: bool = all {
    not(active_concurrent_handshake_roots),
    (phase == "IM_SYNC2"),
    not(((phase == "IM_SYNC2") and active_gcht_in_situ_rehash)),
    active_concurrent_handshake_roots' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_handshake_roots: bool = all {
    active_concurrent_handshake_roots,
    active_concurrent_handshake_roots' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_gcht_in_situ_rehash: bool = all {
    not(active_gcht_in_situ_rehash),
    or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  },
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    not(((phase == "IM_SYNC2") and active_concurrent_handshake_roots)),
    active_gcht_in_situ_rehash' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_gcht_in_situ_rehash: bool = all {
    active_gcht_in_situ_rehash,
    active_gcht_in_situ_rehash' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mature_shrink: bool = all {
    not(active_mature_shrink),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_immix_nonmoving_sweep)),
    active_mature_shrink' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mature_shrink: bool = all {
    active_mature_shrink,
    active_mature_shrink' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_immix_nonmoving_sweep: bool = all {
    not(active_immix_nonmoving_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mature_shrink)),
    active_immix_nonmoving_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
  }

  action exit_immix_nonmoving_sweep: bool = all {
    active_immix_nonmoving_sweep,
    active_immix_nonmoving_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_mature_shrink' = active_mature_shrink,
  }

  action step = any {
    set_phase_IM_SYNC1,
    set_phase_IM_SYNC2,
    set_phase_CONCURRENT_MARK,
    set_phase_CONCURRENT_SWEEP,
    enter_still_sweep,
    exit_still_sweep,
    enter_mutator_store_slot,
    exit_mutator_store_slot,
    enter_header_subtype_mut,
    exit_header_subtype_mut,
    enter_async_evac_cohort_ctrl,
    exit_async_evac_cohort_ctrl,
    enter_mutator_wb_cache,
    exit_mutator_wb_cache,
    enter_async_major_init,
    exit_async_major_init,
    enter_still_write_barrier,
    exit_still_write_barrier,
    enter_concurrent_marker,
    exit_concurrent_marker,
    enter_concurrent_handshake_roots,
    exit_concurrent_handshake_roots,
    enter_gcht_in_situ_rehash,
    exit_gcht_in_situ_rehash,
    enter_mature_shrink,
    exit_mature_shrink,
    enter_immix_nonmoving_sweep,
    exit_immix_nonmoving_sweep,
  }

  val no_concurrent_data_race = not(raceDetected)
  val phase_valid = or {
    (phase == "IM_SYNC1"),
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK"),
    (phase == "CONCURRENT_SWEEP")
  }
  val ops_in_declared_phases = and {
    (not(active_still_sweep) or (phase == "CONCURRENT_SWEEP")),
    (not(active_mutator_store_slot) or (phase == "CONCURRENT_SWEEP")),
    (not(active_header_subtype_mut) or (phase == "CONCURRENT_MARK")),
    (not(active_async_evac_cohort_ctrl) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_mutator_wb_cache) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_async_major_init) or (phase == "IM_SYNC1")),
    (not(active_still_write_barrier) or (phase == "IM_SYNC1")),
    (not(active_concurrent_marker) or (phase == "CONCURRENT_MARK")),
    (not(active_concurrent_handshake_roots) or (phase == "IM_SYNC2")),
    (not(active_gcht_in_situ_rehash) or or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  }),
    (not(active_mature_shrink) or (phase == "CONCURRENT_SWEEP")),
    (not(active_immix_nonmoving_sweep) or (phase == "CONCURRENT_SWEEP"))
  }

  val invAll = all {
    no_concurrent_data_race,
    phase_valid,
    ops_in_declared_phases,
  }
}

module gc_concurrency_interference_contracts_mutant_5_drop_concurrent_marker_gcht_in_situ_rehash_gcht_slots_and_tags {
  var phase: str
  var raceDetected: bool
  var active_still_sweep: bool
  var active_mutator_store_slot: bool
  var active_header_subtype_mut: bool
  var active_async_evac_cohort_ctrl: bool
  var active_mutator_wb_cache: bool
  var active_async_major_init: bool
  var active_still_write_barrier: bool
  var active_concurrent_marker: bool
  var active_concurrent_handshake_roots: bool
  var active_gcht_in_situ_rehash: bool
  var active_mature_shrink: bool
  var active_immix_nonmoving_sweep: bool

  action init = all {
    phase' = "IM_SYNC1",
    raceDetected' = false,
    active_still_sweep' = false,
    active_mutator_store_slot' = false,
    active_header_subtype_mut' = false,
    active_async_evac_cohort_ctrl' = false,
    active_mutator_wb_cache' = false,
    active_async_major_init' = false,
    active_still_write_barrier' = false,
    active_concurrent_marker' = false,
    active_concurrent_handshake_roots' = false,
    active_gcht_in_situ_rehash' = false,
    active_mature_shrink' = false,
    active_immix_nonmoving_sweep' = false,
  }

  action set_phase_IM_SYNC1: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC1"),
    phase' = "IM_SYNC1",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_IM_SYNC2: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC2"),
    phase' = "IM_SYNC2",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_MARK: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_MARK"),
    phase' = "CONCURRENT_MARK",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_SWEEP: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_SWEEP"),
    phase' = "CONCURRENT_SWEEP",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_sweep: bool = all {
    not(active_still_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_store_slot)),
    active_still_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_sweep: bool = all {
    active_still_sweep,
    active_still_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_store_slot: bool = all {
    not(active_mutator_store_slot),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_still_sweep)),
    active_mutator_store_slot' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_store_slot: bool = all {
    active_mutator_store_slot,
    active_mutator_store_slot' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_header_subtype_mut: bool = all {
    not(active_header_subtype_mut),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    active_header_subtype_mut' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_header_subtype_mut: bool = all {
    active_header_subtype_mut,
    active_header_subtype_mut' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_evac_cohort_ctrl: bool = all {
    not(active_async_evac_cohort_ctrl),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_mutator_wb_cache)),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_wb_cache)),
    active_async_evac_cohort_ctrl' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_evac_cohort_ctrl: bool = all {
    active_async_evac_cohort_ctrl,
    active_async_evac_cohort_ctrl' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_wb_cache: bool = all {
    not(active_mutator_wb_cache),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_async_evac_cohort_ctrl)),
    not(((phase == "CONCURRENT_SWEEP") and active_async_evac_cohort_ctrl)),
    active_mutator_wb_cache' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_wb_cache: bool = all {
    active_mutator_wb_cache,
    active_mutator_wb_cache' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_major_init: bool = all {
    not(active_async_major_init),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_still_write_barrier)),
    active_async_major_init' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_major_init: bool = all {
    active_async_major_init,
    active_async_major_init' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_write_barrier: bool = all {
    not(active_still_write_barrier),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_async_major_init)),
    active_still_write_barrier' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_write_barrier: bool = all {
    active_still_write_barrier,
    active_still_write_barrier' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_marker: bool = all {
    not(active_concurrent_marker),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_header_subtype_mut)),
    active_concurrent_marker' = true,
    raceDetected' = (raceDetected or ((phase == "CONCURRENT_MARK") and active_gcht_in_situ_rehash)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_marker: bool = all {
    active_concurrent_marker,
    active_concurrent_marker' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_handshake_roots: bool = all {
    not(active_concurrent_handshake_roots),
    (phase == "IM_SYNC2"),
    not(((phase == "IM_SYNC2") and active_gcht_in_situ_rehash)),
    active_concurrent_handshake_roots' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_handshake_roots: bool = all {
    active_concurrent_handshake_roots,
    active_concurrent_handshake_roots' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_gcht_in_situ_rehash: bool = all {
    not(active_gcht_in_situ_rehash),
    or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  },
    not(((phase == "IM_SYNC2") and active_concurrent_handshake_roots)),
    active_gcht_in_situ_rehash' = true,
    raceDetected' = (raceDetected or ((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_gcht_in_situ_rehash: bool = all {
    active_gcht_in_situ_rehash,
    active_gcht_in_situ_rehash' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mature_shrink: bool = all {
    not(active_mature_shrink),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_immix_nonmoving_sweep)),
    active_mature_shrink' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mature_shrink: bool = all {
    active_mature_shrink,
    active_mature_shrink' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_immix_nonmoving_sweep: bool = all {
    not(active_immix_nonmoving_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mature_shrink)),
    active_immix_nonmoving_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
  }

  action exit_immix_nonmoving_sweep: bool = all {
    active_immix_nonmoving_sweep,
    active_immix_nonmoving_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_mature_shrink' = active_mature_shrink,
  }

  action step = any {
    set_phase_IM_SYNC1,
    set_phase_IM_SYNC2,
    set_phase_CONCURRENT_MARK,
    set_phase_CONCURRENT_SWEEP,
    enter_still_sweep,
    exit_still_sweep,
    enter_mutator_store_slot,
    exit_mutator_store_slot,
    enter_header_subtype_mut,
    exit_header_subtype_mut,
    enter_async_evac_cohort_ctrl,
    exit_async_evac_cohort_ctrl,
    enter_mutator_wb_cache,
    exit_mutator_wb_cache,
    enter_async_major_init,
    exit_async_major_init,
    enter_still_write_barrier,
    exit_still_write_barrier,
    enter_concurrent_marker,
    exit_concurrent_marker,
    enter_concurrent_handshake_roots,
    exit_concurrent_handshake_roots,
    enter_gcht_in_situ_rehash,
    exit_gcht_in_situ_rehash,
    enter_mature_shrink,
    exit_mature_shrink,
    enter_immix_nonmoving_sweep,
    exit_immix_nonmoving_sweep,
  }

  val no_concurrent_data_race = not(raceDetected)
  val phase_valid = or {
    (phase == "IM_SYNC1"),
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK"),
    (phase == "CONCURRENT_SWEEP")
  }
  val ops_in_declared_phases = and {
    (not(active_still_sweep) or (phase == "CONCURRENT_SWEEP")),
    (not(active_mutator_store_slot) or (phase == "CONCURRENT_SWEEP")),
    (not(active_header_subtype_mut) or (phase == "CONCURRENT_MARK")),
    (not(active_async_evac_cohort_ctrl) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_mutator_wb_cache) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_async_major_init) or (phase == "IM_SYNC1")),
    (not(active_still_write_barrier) or (phase == "IM_SYNC1")),
    (not(active_concurrent_marker) or (phase == "CONCURRENT_MARK")),
    (not(active_concurrent_handshake_roots) or (phase == "IM_SYNC2")),
    (not(active_gcht_in_situ_rehash) or or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  }),
    (not(active_mature_shrink) or (phase == "CONCURRENT_SWEEP")),
    (not(active_immix_nonmoving_sweep) or (phase == "CONCURRENT_SWEEP"))
  }

  val invAll = all {
    no_concurrent_data_race,
    phase_valid,
    ops_in_declared_phases,
  }
}

module gc_concurrency_interference_contracts_mutant_6_drop_concurrent_handshake_roots_gcht_in_situ_rehash_gcht_slots_and_tags {
  var phase: str
  var raceDetected: bool
  var active_still_sweep: bool
  var active_mutator_store_slot: bool
  var active_header_subtype_mut: bool
  var active_async_evac_cohort_ctrl: bool
  var active_mutator_wb_cache: bool
  var active_async_major_init: bool
  var active_still_write_barrier: bool
  var active_concurrent_marker: bool
  var active_concurrent_handshake_roots: bool
  var active_gcht_in_situ_rehash: bool
  var active_mature_shrink: bool
  var active_immix_nonmoving_sweep: bool

  action init = all {
    phase' = "IM_SYNC1",
    raceDetected' = false,
    active_still_sweep' = false,
    active_mutator_store_slot' = false,
    active_header_subtype_mut' = false,
    active_async_evac_cohort_ctrl' = false,
    active_mutator_wb_cache' = false,
    active_async_major_init' = false,
    active_still_write_barrier' = false,
    active_concurrent_marker' = false,
    active_concurrent_handshake_roots' = false,
    active_gcht_in_situ_rehash' = false,
    active_mature_shrink' = false,
    active_immix_nonmoving_sweep' = false,
  }

  action set_phase_IM_SYNC1: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC1"),
    phase' = "IM_SYNC1",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_IM_SYNC2: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC2"),
    phase' = "IM_SYNC2",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_MARK: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_MARK"),
    phase' = "CONCURRENT_MARK",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_SWEEP: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_SWEEP"),
    phase' = "CONCURRENT_SWEEP",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_sweep: bool = all {
    not(active_still_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_store_slot)),
    active_still_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_sweep: bool = all {
    active_still_sweep,
    active_still_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_store_slot: bool = all {
    not(active_mutator_store_slot),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_still_sweep)),
    active_mutator_store_slot' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_store_slot: bool = all {
    active_mutator_store_slot,
    active_mutator_store_slot' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_header_subtype_mut: bool = all {
    not(active_header_subtype_mut),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    active_header_subtype_mut' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_header_subtype_mut: bool = all {
    active_header_subtype_mut,
    active_header_subtype_mut' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_evac_cohort_ctrl: bool = all {
    not(active_async_evac_cohort_ctrl),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_mutator_wb_cache)),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_wb_cache)),
    active_async_evac_cohort_ctrl' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_evac_cohort_ctrl: bool = all {
    active_async_evac_cohort_ctrl,
    active_async_evac_cohort_ctrl' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_wb_cache: bool = all {
    not(active_mutator_wb_cache),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_async_evac_cohort_ctrl)),
    not(((phase == "CONCURRENT_SWEEP") and active_async_evac_cohort_ctrl)),
    active_mutator_wb_cache' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_wb_cache: bool = all {
    active_mutator_wb_cache,
    active_mutator_wb_cache' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_major_init: bool = all {
    not(active_async_major_init),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_still_write_barrier)),
    active_async_major_init' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_major_init: bool = all {
    active_async_major_init,
    active_async_major_init' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_write_barrier: bool = all {
    not(active_still_write_barrier),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_async_major_init)),
    active_still_write_barrier' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_write_barrier: bool = all {
    active_still_write_barrier,
    active_still_write_barrier' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_marker: bool = all {
    not(active_concurrent_marker),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_header_subtype_mut)),
    not(((phase == "CONCURRENT_MARK") and active_gcht_in_situ_rehash)),
    active_concurrent_marker' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_marker: bool = all {
    active_concurrent_marker,
    active_concurrent_marker' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_handshake_roots: bool = all {
    not(active_concurrent_handshake_roots),
    (phase == "IM_SYNC2"),
    active_concurrent_handshake_roots' = true,
    raceDetected' = (raceDetected or ((phase == "IM_SYNC2") and active_gcht_in_situ_rehash)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_handshake_roots: bool = all {
    active_concurrent_handshake_roots,
    active_concurrent_handshake_roots' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_gcht_in_situ_rehash: bool = all {
    not(active_gcht_in_situ_rehash),
    or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  },
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    active_gcht_in_situ_rehash' = true,
    raceDetected' = (raceDetected or ((phase == "IM_SYNC2") and active_concurrent_handshake_roots)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_gcht_in_situ_rehash: bool = all {
    active_gcht_in_situ_rehash,
    active_gcht_in_situ_rehash' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mature_shrink: bool = all {
    not(active_mature_shrink),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_immix_nonmoving_sweep)),
    active_mature_shrink' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mature_shrink: bool = all {
    active_mature_shrink,
    active_mature_shrink' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_immix_nonmoving_sweep: bool = all {
    not(active_immix_nonmoving_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mature_shrink)),
    active_immix_nonmoving_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
  }

  action exit_immix_nonmoving_sweep: bool = all {
    active_immix_nonmoving_sweep,
    active_immix_nonmoving_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_mature_shrink' = active_mature_shrink,
  }

  action step = any {
    set_phase_IM_SYNC1,
    set_phase_IM_SYNC2,
    set_phase_CONCURRENT_MARK,
    set_phase_CONCURRENT_SWEEP,
    enter_still_sweep,
    exit_still_sweep,
    enter_mutator_store_slot,
    exit_mutator_store_slot,
    enter_header_subtype_mut,
    exit_header_subtype_mut,
    enter_async_evac_cohort_ctrl,
    exit_async_evac_cohort_ctrl,
    enter_mutator_wb_cache,
    exit_mutator_wb_cache,
    enter_async_major_init,
    exit_async_major_init,
    enter_still_write_barrier,
    exit_still_write_barrier,
    enter_concurrent_marker,
    exit_concurrent_marker,
    enter_concurrent_handshake_roots,
    exit_concurrent_handshake_roots,
    enter_gcht_in_situ_rehash,
    exit_gcht_in_situ_rehash,
    enter_mature_shrink,
    exit_mature_shrink,
    enter_immix_nonmoving_sweep,
    exit_immix_nonmoving_sweep,
  }

  val no_concurrent_data_race = not(raceDetected)
  val phase_valid = or {
    (phase == "IM_SYNC1"),
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK"),
    (phase == "CONCURRENT_SWEEP")
  }
  val ops_in_declared_phases = and {
    (not(active_still_sweep) or (phase == "CONCURRENT_SWEEP")),
    (not(active_mutator_store_slot) or (phase == "CONCURRENT_SWEEP")),
    (not(active_header_subtype_mut) or (phase == "CONCURRENT_MARK")),
    (not(active_async_evac_cohort_ctrl) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_mutator_wb_cache) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_async_major_init) or (phase == "IM_SYNC1")),
    (not(active_still_write_barrier) or (phase == "IM_SYNC1")),
    (not(active_concurrent_marker) or (phase == "CONCURRENT_MARK")),
    (not(active_concurrent_handshake_roots) or (phase == "IM_SYNC2")),
    (not(active_gcht_in_situ_rehash) or or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  }),
    (not(active_mature_shrink) or (phase == "CONCURRENT_SWEEP")),
    (not(active_immix_nonmoving_sweep) or (phase == "CONCURRENT_SWEEP"))
  }

  val invAll = all {
    no_concurrent_data_race,
    phase_valid,
    ops_in_declared_phases,
  }
}

module gc_concurrency_interference_contracts_mutant_7_drop_mature_shrink_immix_nonmoving_sweep_sec_immix_layout {
  var phase: str
  var raceDetected: bool
  var active_still_sweep: bool
  var active_mutator_store_slot: bool
  var active_header_subtype_mut: bool
  var active_async_evac_cohort_ctrl: bool
  var active_mutator_wb_cache: bool
  var active_async_major_init: bool
  var active_still_write_barrier: bool
  var active_concurrent_marker: bool
  var active_concurrent_handshake_roots: bool
  var active_gcht_in_situ_rehash: bool
  var active_mature_shrink: bool
  var active_immix_nonmoving_sweep: bool

  action init = all {
    phase' = "IM_SYNC1",
    raceDetected' = false,
    active_still_sweep' = false,
    active_mutator_store_slot' = false,
    active_header_subtype_mut' = false,
    active_async_evac_cohort_ctrl' = false,
    active_mutator_wb_cache' = false,
    active_async_major_init' = false,
    active_still_write_barrier' = false,
    active_concurrent_marker' = false,
    active_concurrent_handshake_roots' = false,
    active_gcht_in_situ_rehash' = false,
    active_mature_shrink' = false,
    active_immix_nonmoving_sweep' = false,
  }

  action set_phase_IM_SYNC1: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC1"),
    phase' = "IM_SYNC1",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_IM_SYNC2: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "IM_SYNC2"),
    phase' = "IM_SYNC2",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_MARK: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_MARK"),
    phase' = "CONCURRENT_MARK",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action set_phase_CONCURRENT_SWEEP: bool = all {
    and {
    not(active_still_sweep),
    not(active_mutator_store_slot),
    not(active_header_subtype_mut),
    not(active_async_evac_cohort_ctrl),
    not(active_mutator_wb_cache),
    not(active_async_major_init),
    not(active_still_write_barrier),
    not(active_concurrent_marker),
    not(active_concurrent_handshake_roots),
    not(active_gcht_in_situ_rehash),
    not(active_mature_shrink),
    not(active_immix_nonmoving_sweep)
  },
    (phase != "CONCURRENT_SWEEP"),
    phase' = "CONCURRENT_SWEEP",
    raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_sweep: bool = all {
    not(active_still_sweep),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_store_slot)),
    active_still_sweep' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_sweep: bool = all {
    active_still_sweep,
    active_still_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_store_slot: bool = all {
    not(active_mutator_store_slot),
    (phase == "CONCURRENT_SWEEP"),
    not(((phase == "CONCURRENT_SWEEP") and active_still_sweep)),
    active_mutator_store_slot' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_store_slot: bool = all {
    active_mutator_store_slot,
    active_mutator_store_slot' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_header_subtype_mut: bool = all {
    not(active_header_subtype_mut),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    active_header_subtype_mut' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_header_subtype_mut: bool = all {
    active_header_subtype_mut,
    active_header_subtype_mut' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_evac_cohort_ctrl: bool = all {
    not(active_async_evac_cohort_ctrl),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_mutator_wb_cache)),
    not(((phase == "CONCURRENT_SWEEP") and active_mutator_wb_cache)),
    active_async_evac_cohort_ctrl' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_evac_cohort_ctrl: bool = all {
    active_async_evac_cohort_ctrl,
    active_async_evac_cohort_ctrl' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mutator_wb_cache: bool = all {
    not(active_mutator_wb_cache),
    or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  },
    not(((phase == "IM_SYNC1") and active_async_evac_cohort_ctrl)),
    not(((phase == "CONCURRENT_SWEEP") and active_async_evac_cohort_ctrl)),
    active_mutator_wb_cache' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_async_major_init' = active_async_major_init,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mutator_wb_cache: bool = all {
    active_mutator_wb_cache,
    active_mutator_wb_cache' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_async_major_init: bool = all {
    not(active_async_major_init),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_still_write_barrier)),
    active_async_major_init' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_async_major_init: bool = all {
    active_async_major_init,
    active_async_major_init' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_still_write_barrier: bool = all {
    not(active_still_write_barrier),
    (phase == "IM_SYNC1"),
    not(((phase == "IM_SYNC1") and active_async_major_init)),
    active_still_write_barrier' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_still_write_barrier: bool = all {
    active_still_write_barrier,
    active_still_write_barrier' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_marker: bool = all {
    not(active_concurrent_marker),
    (phase == "CONCURRENT_MARK"),
    not(((phase == "CONCURRENT_MARK") and active_header_subtype_mut)),
    not(((phase == "CONCURRENT_MARK") and active_gcht_in_situ_rehash)),
    active_concurrent_marker' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_marker: bool = all {
    active_concurrent_marker,
    active_concurrent_marker' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_concurrent_handshake_roots: bool = all {
    not(active_concurrent_handshake_roots),
    (phase == "IM_SYNC2"),
    not(((phase == "IM_SYNC2") and active_gcht_in_situ_rehash)),
    active_concurrent_handshake_roots' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_concurrent_handshake_roots: bool = all {
    active_concurrent_handshake_roots,
    active_concurrent_handshake_roots' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_gcht_in_situ_rehash: bool = all {
    not(active_gcht_in_situ_rehash),
    or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  },
    not(((phase == "CONCURRENT_MARK") and active_concurrent_marker)),
    not(((phase == "IM_SYNC2") and active_concurrent_handshake_roots)),
    active_gcht_in_situ_rehash' = true,
    raceDetected' = (raceDetected or false),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_gcht_in_situ_rehash: bool = all {
    active_gcht_in_situ_rehash,
    active_gcht_in_situ_rehash' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_mature_shrink' = active_mature_shrink,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_mature_shrink: bool = all {
    not(active_mature_shrink),
    (phase == "CONCURRENT_SWEEP"),
    active_mature_shrink' = true,
    raceDetected' = (raceDetected or ((phase == "CONCURRENT_SWEEP") and active_immix_nonmoving_sweep)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action exit_mature_shrink: bool = all {
    active_mature_shrink,
    active_mature_shrink' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_immix_nonmoving_sweep' = active_immix_nonmoving_sweep,
  }

  action enter_immix_nonmoving_sweep: bool = all {
    not(active_immix_nonmoving_sweep),
    (phase == "CONCURRENT_SWEEP"),
    active_immix_nonmoving_sweep' = true,
    raceDetected' = (raceDetected or ((phase == "CONCURRENT_SWEEP") and active_mature_shrink)),
    phase' = phase, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl, active_mutator_wb_cache' = active_mutator_wb_cache,
    active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash, active_mature_shrink' = active_mature_shrink,
  }

  action exit_immix_nonmoving_sweep: bool = all {
    active_immix_nonmoving_sweep,
    active_immix_nonmoving_sweep' = false,
    phase' = phase, raceDetected' = raceDetected, active_still_sweep' = active_still_sweep, active_mutator_store_slot' = active_mutator_store_slot, active_header_subtype_mut' = active_header_subtype_mut, active_async_evac_cohort_ctrl' = active_async_evac_cohort_ctrl,
    active_mutator_wb_cache' = active_mutator_wb_cache, active_async_major_init' = active_async_major_init, active_still_write_barrier' = active_still_write_barrier, active_concurrent_marker' = active_concurrent_marker, active_concurrent_handshake_roots' = active_concurrent_handshake_roots, active_gcht_in_situ_rehash' = active_gcht_in_situ_rehash,
    active_mature_shrink' = active_mature_shrink,
  }

  action step = any {
    set_phase_IM_SYNC1,
    set_phase_IM_SYNC2,
    set_phase_CONCURRENT_MARK,
    set_phase_CONCURRENT_SWEEP,
    enter_still_sweep,
    exit_still_sweep,
    enter_mutator_store_slot,
    exit_mutator_store_slot,
    enter_header_subtype_mut,
    exit_header_subtype_mut,
    enter_async_evac_cohort_ctrl,
    exit_async_evac_cohort_ctrl,
    enter_mutator_wb_cache,
    exit_mutator_wb_cache,
    enter_async_major_init,
    exit_async_major_init,
    enter_still_write_barrier,
    exit_still_write_barrier,
    enter_concurrent_marker,
    exit_concurrent_marker,
    enter_concurrent_handshake_roots,
    exit_concurrent_handshake_roots,
    enter_gcht_in_situ_rehash,
    exit_gcht_in_situ_rehash,
    enter_mature_shrink,
    exit_mature_shrink,
    enter_immix_nonmoving_sweep,
    exit_immix_nonmoving_sweep,
  }

  val no_concurrent_data_race = not(raceDetected)
  val phase_valid = or {
    (phase == "IM_SYNC1"),
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK"),
    (phase == "CONCURRENT_SWEEP")
  }
  val ops_in_declared_phases = and {
    (not(active_still_sweep) or (phase == "CONCURRENT_SWEEP")),
    (not(active_mutator_store_slot) or (phase == "CONCURRENT_SWEEP")),
    (not(active_header_subtype_mut) or (phase == "CONCURRENT_MARK")),
    (not(active_async_evac_cohort_ctrl) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_mutator_wb_cache) or or {
    (phase == "IM_SYNC1"),
    (phase == "CONCURRENT_SWEEP")
  }),
    (not(active_async_major_init) or (phase == "IM_SYNC1")),
    (not(active_still_write_barrier) or (phase == "IM_SYNC1")),
    (not(active_concurrent_marker) or (phase == "CONCURRENT_MARK")),
    (not(active_concurrent_handshake_roots) or (phase == "IM_SYNC2")),
    (not(active_gcht_in_situ_rehash) or or {
    (phase == "IM_SYNC2"),
    (phase == "CONCURRENT_MARK")
  }),
    (not(active_mature_shrink) or (phase == "CONCURRENT_SWEEP")),
    (not(active_immix_nonmoving_sweep) or (phase == "CONCURRENT_SWEEP"))
  }

  val invAll = all {
    no_concurrent_data_race,
    phase_valid,
    ops_in_declared_phases,
  }
}
