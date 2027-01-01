// AUTO-GENERATED from generational-gc/gc-business-logic/lean/GcBusinessQuintSpecs.lean
// Single-source LeanPoo.Quint POO prototype + 5 oracle-preserving inliner, enclave, nursery & native real-bug mutants.

module inliner_subtypeset_nursery_challenge_contracts {
  var serial_entry_present: bool
  var serial_delete_stale: bool
  var trylock_next_ticket: int
  var trylock_effect_erased: bool
  var enclave_active: bool
  var enclave_trapped: bool
  var still_leaf_pointerized: bool
  var alloc_no_gc_escaped: bool
  var ht_scheme_index: bool
  var ht_young_key_relocated: bool
  var ht_key_moved_set: bool
  var bool_peak_int: int
  var xcons_peak_int: int
  var admitted_bool_peak: int
  var admitted_xcons_peak: int

  action init = all {
    serial_entry_present' = true,
    serial_delete_stale' = false,
    trylock_next_ticket' = 0,
    trylock_effect_erased' = false,
    enclave_active' = true,
    enclave_trapped' = false,
    still_leaf_pointerized' = false,
    alloc_no_gc_escaped' = false,
    ht_scheme_index' = true,
    ht_young_key_relocated' = false,
    ht_key_moved_set' = false,
    bool_peak_int' = 12,
    xcons_peak_int' = 12,
    admitted_bool_peak' = 11,
    admitted_xcons_peak' = 11,
  }

  action serial_raw_delete_effect_pos: bool = all {
    (serial_entry_present == true),
    serial_entry_present' = false,
    serial_delete_stale' = false,
    trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action trylock_effect_pos: bool = all {
    (trylock_next_ticket == 0),
    trylock_next_ticket' = 1,
    trylock_effect_erased' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_subtypeset_external_leaf: bool = all {
    (enclave_active == true),
    enclave_trapped' = true,
    still_leaf_pointerized' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_alloc_scmobj_no_gc: bool = all {
    (enclave_active == true),
    enclave_trapped' = true,
    alloc_no_gc_escaped' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, still_leaf_pointerized' = still_leaf_pointerized,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action local_nursery_evac_scheme_index_key: bool = all {
    (ht_scheme_index == true),
    ht_young_key_relocated' = true,
    ht_key_moved_set' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action admit_arm64_boolean_and_xcons: bool = all {
    (bool_peak_int <= 12),
    (xcons_peak_int <= 12),
    admitted_bool_peak' = bool_peak_int,
    admitted_xcons_peak' = xcons_peak_int,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int,
    xcons_peak_int' = xcons_peak_int,
  }

  action step = any {
    serial_raw_delete_effect_pos,
    trylock_effect_pos,
    enclave_subtypeset_external_leaf,
    enclave_alloc_scmobj_no_gc,
    local_nursery_evac_scheme_index_key,
    admit_arm64_boolean_and_xcons,
  }

  val no_noInlinerDceStaleDeleteOrTrylock = not((((serial_delete_stale == true) or ((serial_entry_present == true) and (serial_delete_stale == true))) or ((trylock_effect_erased == true) or ((trylock_next_ticket < 0) or (trylock_next_ticket > 1)))))
  val no_noEnclaveExternalStillLeafPointerized = not(((still_leaf_pointerized == true) or ((enclave_trapped == true) and (still_leaf_pointerized == true))))
  val no_noEnclaveAllocNoGcEscape = not(((alloc_no_gc_escaped == true) or ((enclave_trapped == true) and (alloc_no_gc_escaped == true))))
  val no_noNurseryKeyMovedOnSchemeIndex = not((((ht_scheme_index == true) and (ht_key_moved_set == true)) or ((ht_young_key_relocated == true) and (ht_key_moved_set == true))))
  val no_noArm64BooleanOrXconsW0Clobber = not(((admitted_bool_peak > 12) or (admitted_xcons_peak > 12)))

  val invAll = all {
    no_noInlinerDceStaleDeleteOrTrylock,
    no_noEnclaveExternalStillLeafPointerized,
    no_noEnclaveAllocNoGcEscape,
    no_noNurseryKeyMovedOnSchemeIndex,
    no_noArm64BooleanOrXconsW0Clobber,
  }

  run safeInlinerSubtypesetNurseryLifecycleTest =
    init
      .then(serial_raw_delete_effect_pos)
      .then(trylock_effect_pos)
      .then(enclave_subtypeset_external_leaf)
      .then(enclave_alloc_scmobj_no_gc)
      .then(local_nursery_evac_scheme_index_key)
      .then(admit_arm64_boolean_and_xcons)
      .expect(invAll)
}

module neg_inliner_elides_gcht_set_and_trylock {
  var serial_entry_present: bool
  var serial_delete_stale: bool
  var trylock_next_ticket: int
  var trylock_effect_erased: bool
  var enclave_active: bool
  var enclave_trapped: bool
  var still_leaf_pointerized: bool
  var alloc_no_gc_escaped: bool
  var ht_scheme_index: bool
  var ht_young_key_relocated: bool
  var ht_key_moved_set: bool
  var bool_peak_int: int
  var xcons_peak_int: int
  var admitted_bool_peak: int
  var admitted_xcons_peak: int

  action init = all {
    serial_entry_present' = true,
    serial_delete_stale' = false,
    trylock_next_ticket' = 0,
    trylock_effect_erased' = false,
    enclave_active' = true,
    enclave_trapped' = false,
    still_leaf_pointerized' = false,
    alloc_no_gc_escaped' = false,
    ht_scheme_index' = true,
    ht_young_key_relocated' = false,
    ht_key_moved_set' = false,
    bool_peak_int' = 12,
    xcons_peak_int' = 12,
    admitted_bool_peak' = 11,
    admitted_xcons_peak' = 11,
  }

  action serial_raw_delete_effect_pos: bool = all {
    (serial_entry_present == true),
    serial_entry_present' = true,
    serial_delete_stale' = true,
    trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action trylock_effect_pos: bool = all {
    (trylock_next_ticket == 0),
    trylock_next_ticket' = 1,
    trylock_effect_erased' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_subtypeset_external_leaf: bool = all {
    (enclave_active == true),
    enclave_trapped' = true,
    still_leaf_pointerized' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_alloc_scmobj_no_gc: bool = all {
    (enclave_active == true),
    enclave_trapped' = true,
    alloc_no_gc_escaped' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, still_leaf_pointerized' = still_leaf_pointerized,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action local_nursery_evac_scheme_index_key: bool = all {
    (ht_scheme_index == true),
    ht_young_key_relocated' = true,
    ht_key_moved_set' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action admit_arm64_boolean_and_xcons: bool = all {
    (bool_peak_int <= 12),
    (xcons_peak_int <= 12),
    admitted_bool_peak' = bool_peak_int,
    admitted_xcons_peak' = xcons_peak_int,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int,
    xcons_peak_int' = xcons_peak_int,
  }

  action step = any {
    serial_raw_delete_effect_pos,
    trylock_effect_pos,
    enclave_subtypeset_external_leaf,
    enclave_alloc_scmobj_no_gc,
    local_nursery_evac_scheme_index_key,
    admit_arm64_boolean_and_xcons,
  }

  val no_noInlinerDceStaleDeleteOrTrylock = not((((serial_delete_stale == true) or ((serial_entry_present == true) and (serial_delete_stale == true))) or ((trylock_effect_erased == true) or ((trylock_next_ticket < 0) or (trylock_next_ticket > 1)))))
  val no_noEnclaveExternalStillLeafPointerized = not(((still_leaf_pointerized == true) or ((enclave_trapped == true) and (still_leaf_pointerized == true))))
  val no_noEnclaveAllocNoGcEscape = not(((alloc_no_gc_escaped == true) or ((enclave_trapped == true) and (alloc_no_gc_escaped == true))))
  val no_noNurseryKeyMovedOnSchemeIndex = not((((ht_scheme_index == true) and (ht_key_moved_set == true)) or ((ht_young_key_relocated == true) and (ht_key_moved_set == true))))
  val no_noArm64BooleanOrXconsW0Clobber = not(((admitted_bool_peak > 12) or (admitted_xcons_peak > 12)))

  val invAll = all {
    no_noInlinerDceStaleDeleteOrTrylock,
    no_noEnclaveExternalStillLeafPointerized,
    no_noEnclaveAllocNoGcEscape,
    no_noNurseryKeyMovedOnSchemeIndex,
    no_noArm64BooleanOrXconsW0Clobber,
  }

  run safeInlinerSubtypesetNurseryLifecycleTest =
    init
      .then(serial_raw_delete_effect_pos)
      .then(trylock_effect_pos)
      .then(enclave_subtypeset_external_leaf)
      .then(enclave_alloc_scmobj_no_gc)
      .then(local_nursery_evac_scheme_index_key)
      .then(admit_arm64_boolean_and_xcons)
      .expect(invAll)
}

module neg_enclave_subtypeset_mutates_still_leaf {
  var serial_entry_present: bool
  var serial_delete_stale: bool
  var trylock_next_ticket: int
  var trylock_effect_erased: bool
  var enclave_active: bool
  var enclave_trapped: bool
  var still_leaf_pointerized: bool
  var alloc_no_gc_escaped: bool
  var ht_scheme_index: bool
  var ht_young_key_relocated: bool
  var ht_key_moved_set: bool
  var bool_peak_int: int
  var xcons_peak_int: int
  var admitted_bool_peak: int
  var admitted_xcons_peak: int

  action init = all {
    serial_entry_present' = true,
    serial_delete_stale' = false,
    trylock_next_ticket' = 0,
    trylock_effect_erased' = false,
    enclave_active' = true,
    enclave_trapped' = false,
    still_leaf_pointerized' = false,
    alloc_no_gc_escaped' = false,
    ht_scheme_index' = true,
    ht_young_key_relocated' = false,
    ht_key_moved_set' = false,
    bool_peak_int' = 12,
    xcons_peak_int' = 12,
    admitted_bool_peak' = 11,
    admitted_xcons_peak' = 11,
  }

  action serial_raw_delete_effect_pos: bool = all {
    (serial_entry_present == true),
    serial_entry_present' = false,
    serial_delete_stale' = false,
    trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action trylock_effect_pos: bool = all {
    (trylock_next_ticket == 0),
    trylock_next_ticket' = 1,
    trylock_effect_erased' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_subtypeset_external_leaf: bool = all {
    (enclave_active == true),
    enclave_trapped' = false,
    still_leaf_pointerized' = true,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_alloc_scmobj_no_gc: bool = all {
    (enclave_active == true),
    enclave_trapped' = true,
    alloc_no_gc_escaped' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, still_leaf_pointerized' = still_leaf_pointerized,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action local_nursery_evac_scheme_index_key: bool = all {
    (ht_scheme_index == true),
    ht_young_key_relocated' = true,
    ht_key_moved_set' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action admit_arm64_boolean_and_xcons: bool = all {
    (bool_peak_int <= 12),
    (xcons_peak_int <= 12),
    admitted_bool_peak' = bool_peak_int,
    admitted_xcons_peak' = xcons_peak_int,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int,
    xcons_peak_int' = xcons_peak_int,
  }

  action step = any {
    serial_raw_delete_effect_pos,
    trylock_effect_pos,
    enclave_subtypeset_external_leaf,
    enclave_alloc_scmobj_no_gc,
    local_nursery_evac_scheme_index_key,
    admit_arm64_boolean_and_xcons,
  }

  val no_noInlinerDceStaleDeleteOrTrylock = not((((serial_delete_stale == true) or ((serial_entry_present == true) and (serial_delete_stale == true))) or ((trylock_effect_erased == true) or ((trylock_next_ticket < 0) or (trylock_next_ticket > 1)))))
  val no_noEnclaveExternalStillLeafPointerized = not(((still_leaf_pointerized == true) or ((enclave_trapped == true) and (still_leaf_pointerized == true))))
  val no_noEnclaveAllocNoGcEscape = not(((alloc_no_gc_escaped == true) or ((enclave_trapped == true) and (alloc_no_gc_escaped == true))))
  val no_noNurseryKeyMovedOnSchemeIndex = not((((ht_scheme_index == true) and (ht_key_moved_set == true)) or ((ht_young_key_relocated == true) and (ht_key_moved_set == true))))
  val no_noArm64BooleanOrXconsW0Clobber = not(((admitted_bool_peak > 12) or (admitted_xcons_peak > 12)))

  val invAll = all {
    no_noInlinerDceStaleDeleteOrTrylock,
    no_noEnclaveExternalStillLeafPointerized,
    no_noEnclaveAllocNoGcEscape,
    no_noNurseryKeyMovedOnSchemeIndex,
    no_noArm64BooleanOrXconsW0Clobber,
  }

  run safeInlinerSubtypesetNurseryLifecycleTest =
    init
      .then(serial_raw_delete_effect_pos)
      .then(trylock_effect_pos)
      .then(enclave_subtypeset_external_leaf)
      .then(enclave_alloc_scmobj_no_gc)
      .then(local_nursery_evac_scheme_index_key)
      .then(admit_arm64_boolean_and_xcons)
      .expect(invAll)
}

module neg_enclave_alloc_no_gc_escapes {
  var serial_entry_present: bool
  var serial_delete_stale: bool
  var trylock_next_ticket: int
  var trylock_effect_erased: bool
  var enclave_active: bool
  var enclave_trapped: bool
  var still_leaf_pointerized: bool
  var alloc_no_gc_escaped: bool
  var ht_scheme_index: bool
  var ht_young_key_relocated: bool
  var ht_key_moved_set: bool
  var bool_peak_int: int
  var xcons_peak_int: int
  var admitted_bool_peak: int
  var admitted_xcons_peak: int

  action init = all {
    serial_entry_present' = true,
    serial_delete_stale' = false,
    trylock_next_ticket' = 0,
    trylock_effect_erased' = false,
    enclave_active' = true,
    enclave_trapped' = false,
    still_leaf_pointerized' = false,
    alloc_no_gc_escaped' = false,
    ht_scheme_index' = true,
    ht_young_key_relocated' = false,
    ht_key_moved_set' = false,
    bool_peak_int' = 12,
    xcons_peak_int' = 12,
    admitted_bool_peak' = 11,
    admitted_xcons_peak' = 11,
  }

  action serial_raw_delete_effect_pos: bool = all {
    (serial_entry_present == true),
    serial_entry_present' = false,
    serial_delete_stale' = false,
    trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action trylock_effect_pos: bool = all {
    (trylock_next_ticket == 0),
    trylock_next_ticket' = 1,
    trylock_effect_erased' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_subtypeset_external_leaf: bool = all {
    (enclave_active == true),
    enclave_trapped' = true,
    still_leaf_pointerized' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_alloc_scmobj_no_gc: bool = all {
    (enclave_active == true),
    enclave_trapped' = false,
    alloc_no_gc_escaped' = true,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, still_leaf_pointerized' = still_leaf_pointerized,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action local_nursery_evac_scheme_index_key: bool = all {
    (ht_scheme_index == true),
    ht_young_key_relocated' = true,
    ht_key_moved_set' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action admit_arm64_boolean_and_xcons: bool = all {
    (bool_peak_int <= 12),
    (xcons_peak_int <= 12),
    admitted_bool_peak' = bool_peak_int,
    admitted_xcons_peak' = xcons_peak_int,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int,
    xcons_peak_int' = xcons_peak_int,
  }

  action step = any {
    serial_raw_delete_effect_pos,
    trylock_effect_pos,
    enclave_subtypeset_external_leaf,
    enclave_alloc_scmobj_no_gc,
    local_nursery_evac_scheme_index_key,
    admit_arm64_boolean_and_xcons,
  }

  val no_noInlinerDceStaleDeleteOrTrylock = not((((serial_delete_stale == true) or ((serial_entry_present == true) and (serial_delete_stale == true))) or ((trylock_effect_erased == true) or ((trylock_next_ticket < 0) or (trylock_next_ticket > 1)))))
  val no_noEnclaveExternalStillLeafPointerized = not(((still_leaf_pointerized == true) or ((enclave_trapped == true) and (still_leaf_pointerized == true))))
  val no_noEnclaveAllocNoGcEscape = not(((alloc_no_gc_escaped == true) or ((enclave_trapped == true) and (alloc_no_gc_escaped == true))))
  val no_noNurseryKeyMovedOnSchemeIndex = not((((ht_scheme_index == true) and (ht_key_moved_set == true)) or ((ht_young_key_relocated == true) and (ht_key_moved_set == true))))
  val no_noArm64BooleanOrXconsW0Clobber = not(((admitted_bool_peak > 12) or (admitted_xcons_peak > 12)))

  val invAll = all {
    no_noInlinerDceStaleDeleteOrTrylock,
    no_noEnclaveExternalStillLeafPointerized,
    no_noEnclaveAllocNoGcEscape,
    no_noNurseryKeyMovedOnSchemeIndex,
    no_noArm64BooleanOrXconsW0Clobber,
  }

  run safeInlinerSubtypesetNurseryLifecycleTest =
    init
      .then(serial_raw_delete_effect_pos)
      .then(trylock_effect_pos)
      .then(enclave_subtypeset_external_leaf)
      .then(enclave_alloc_scmobj_no_gc)
      .then(local_nursery_evac_scheme_index_key)
      .then(admit_arm64_boolean_and_xcons)
      .expect(invAll)
}

module neg_nursery_sets_key_moved_on_scheme_index {
  var serial_entry_present: bool
  var serial_delete_stale: bool
  var trylock_next_ticket: int
  var trylock_effect_erased: bool
  var enclave_active: bool
  var enclave_trapped: bool
  var still_leaf_pointerized: bool
  var alloc_no_gc_escaped: bool
  var ht_scheme_index: bool
  var ht_young_key_relocated: bool
  var ht_key_moved_set: bool
  var bool_peak_int: int
  var xcons_peak_int: int
  var admitted_bool_peak: int
  var admitted_xcons_peak: int

  action init = all {
    serial_entry_present' = true,
    serial_delete_stale' = false,
    trylock_next_ticket' = 0,
    trylock_effect_erased' = false,
    enclave_active' = true,
    enclave_trapped' = false,
    still_leaf_pointerized' = false,
    alloc_no_gc_escaped' = false,
    ht_scheme_index' = true,
    ht_young_key_relocated' = false,
    ht_key_moved_set' = false,
    bool_peak_int' = 12,
    xcons_peak_int' = 12,
    admitted_bool_peak' = 11,
    admitted_xcons_peak' = 11,
  }

  action serial_raw_delete_effect_pos: bool = all {
    (serial_entry_present == true),
    serial_entry_present' = false,
    serial_delete_stale' = false,
    trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action trylock_effect_pos: bool = all {
    (trylock_next_ticket == 0),
    trylock_next_ticket' = 1,
    trylock_effect_erased' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_subtypeset_external_leaf: bool = all {
    (enclave_active == true),
    enclave_trapped' = true,
    still_leaf_pointerized' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_alloc_scmobj_no_gc: bool = all {
    (enclave_active == true),
    enclave_trapped' = true,
    alloc_no_gc_escaped' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, still_leaf_pointerized' = still_leaf_pointerized,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action local_nursery_evac_scheme_index_key: bool = all {
    (ht_scheme_index == true),
    ht_young_key_relocated' = true,
    ht_key_moved_set' = true,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action admit_arm64_boolean_and_xcons: bool = all {
    (bool_peak_int <= 12),
    (xcons_peak_int <= 12),
    admitted_bool_peak' = bool_peak_int,
    admitted_xcons_peak' = xcons_peak_int,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int,
    xcons_peak_int' = xcons_peak_int,
  }

  action step = any {
    serial_raw_delete_effect_pos,
    trylock_effect_pos,
    enclave_subtypeset_external_leaf,
    enclave_alloc_scmobj_no_gc,
    local_nursery_evac_scheme_index_key,
    admit_arm64_boolean_and_xcons,
  }

  val no_noInlinerDceStaleDeleteOrTrylock = not((((serial_delete_stale == true) or ((serial_entry_present == true) and (serial_delete_stale == true))) or ((trylock_effect_erased == true) or ((trylock_next_ticket < 0) or (trylock_next_ticket > 1)))))
  val no_noEnclaveExternalStillLeafPointerized = not(((still_leaf_pointerized == true) or ((enclave_trapped == true) and (still_leaf_pointerized == true))))
  val no_noEnclaveAllocNoGcEscape = not(((alloc_no_gc_escaped == true) or ((enclave_trapped == true) and (alloc_no_gc_escaped == true))))
  val no_noNurseryKeyMovedOnSchemeIndex = not((((ht_scheme_index == true) and (ht_key_moved_set == true)) or ((ht_young_key_relocated == true) and (ht_key_moved_set == true))))
  val no_noArm64BooleanOrXconsW0Clobber = not(((admitted_bool_peak > 12) or (admitted_xcons_peak > 12)))

  val invAll = all {
    no_noInlinerDceStaleDeleteOrTrylock,
    no_noEnclaveExternalStillLeafPointerized,
    no_noEnclaveAllocNoGcEscape,
    no_noNurseryKeyMovedOnSchemeIndex,
    no_noArm64BooleanOrXconsW0Clobber,
  }

  run safeInlinerSubtypesetNurseryLifecycleTest =
    init
      .then(serial_raw_delete_effect_pos)
      .then(trylock_effect_pos)
      .then(enclave_subtypeset_external_leaf)
      .then(enclave_alloc_scmobj_no_gc)
      .then(local_nursery_evac_scheme_index_key)
      .then(admit_arm64_boolean_and_xcons)
      .expect(invAll)
}

module neg_arm64_boolean_xcons_clobbers_w0 {
  var serial_entry_present: bool
  var serial_delete_stale: bool
  var trylock_next_ticket: int
  var trylock_effect_erased: bool
  var enclave_active: bool
  var enclave_trapped: bool
  var still_leaf_pointerized: bool
  var alloc_no_gc_escaped: bool
  var ht_scheme_index: bool
  var ht_young_key_relocated: bool
  var ht_key_moved_set: bool
  var bool_peak_int: int
  var xcons_peak_int: int
  var admitted_bool_peak: int
  var admitted_xcons_peak: int

  action init = all {
    serial_entry_present' = true,
    serial_delete_stale' = false,
    trylock_next_ticket' = 0,
    trylock_effect_erased' = false,
    enclave_active' = true,
    enclave_trapped' = false,
    still_leaf_pointerized' = false,
    alloc_no_gc_escaped' = false,
    ht_scheme_index' = true,
    ht_young_key_relocated' = false,
    ht_key_moved_set' = false,
    bool_peak_int' = 12,
    xcons_peak_int' = 12,
    admitted_bool_peak' = 11,
    admitted_xcons_peak' = 11,
  }

  action serial_raw_delete_effect_pos: bool = all {
    (serial_entry_present == true),
    serial_entry_present' = false,
    serial_delete_stale' = false,
    trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action trylock_effect_pos: bool = all {
    (trylock_next_ticket == 0),
    trylock_next_ticket' = 1,
    trylock_effect_erased' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped, still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_subtypeset_external_leaf: bool = all {
    (enclave_active == true),
    enclave_trapped' = true,
    still_leaf_pointerized' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, alloc_no_gc_escaped' = alloc_no_gc_escaped,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action enclave_alloc_scmobj_no_gc: bool = all {
    (enclave_active == true),
    enclave_trapped' = true,
    alloc_no_gc_escaped' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, still_leaf_pointerized' = still_leaf_pointerized,
    ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action local_nursery_evac_scheme_index_key: bool = all {
    (ht_scheme_index == true),
    ht_young_key_relocated' = true,
    ht_key_moved_set' = false,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, bool_peak_int' = bool_peak_int, xcons_peak_int' = xcons_peak_int, admitted_bool_peak' = admitted_bool_peak,
    admitted_xcons_peak' = admitted_xcons_peak,
  }

  action admit_arm64_boolean_and_xcons: bool = all {
    admitted_bool_peak' = 13,
    admitted_xcons_peak' = 13,
    serial_entry_present' = serial_entry_present, serial_delete_stale' = serial_delete_stale, trylock_next_ticket' = trylock_next_ticket, trylock_effect_erased' = trylock_effect_erased, enclave_active' = enclave_active, enclave_trapped' = enclave_trapped,
    still_leaf_pointerized' = still_leaf_pointerized, alloc_no_gc_escaped' = alloc_no_gc_escaped, ht_scheme_index' = ht_scheme_index, ht_young_key_relocated' = ht_young_key_relocated, ht_key_moved_set' = ht_key_moved_set, bool_peak_int' = bool_peak_int,
    xcons_peak_int' = xcons_peak_int,
  }

  action step = any {
    serial_raw_delete_effect_pos,
    trylock_effect_pos,
    enclave_subtypeset_external_leaf,
    enclave_alloc_scmobj_no_gc,
    local_nursery_evac_scheme_index_key,
    admit_arm64_boolean_and_xcons,
  }

  val no_noInlinerDceStaleDeleteOrTrylock = not((((serial_delete_stale == true) or ((serial_entry_present == true) and (serial_delete_stale == true))) or ((trylock_effect_erased == true) or ((trylock_next_ticket < 0) or (trylock_next_ticket > 1)))))
  val no_noEnclaveExternalStillLeafPointerized = not(((still_leaf_pointerized == true) or ((enclave_trapped == true) and (still_leaf_pointerized == true))))
  val no_noEnclaveAllocNoGcEscape = not(((alloc_no_gc_escaped == true) or ((enclave_trapped == true) and (alloc_no_gc_escaped == true))))
  val no_noNurseryKeyMovedOnSchemeIndex = not((((ht_scheme_index == true) and (ht_key_moved_set == true)) or ((ht_young_key_relocated == true) and (ht_key_moved_set == true))))
  val no_noArm64BooleanOrXconsW0Clobber = not(((admitted_bool_peak > 12) or (admitted_xcons_peak > 12)))

  val invAll = all {
    no_noInlinerDceStaleDeleteOrTrylock,
    no_noEnclaveExternalStillLeafPointerized,
    no_noEnclaveAllocNoGcEscape,
    no_noNurseryKeyMovedOnSchemeIndex,
    no_noArm64BooleanOrXconsW0Clobber,
  }

  run safeInlinerSubtypesetNurseryLifecycleTest =
    init
      .then(serial_raw_delete_effect_pos)
      .then(trylock_effect_pos)
      .then(enclave_subtypeset_external_leaf)
      .then(enclave_alloc_scmobj_no_gc)
      .then(local_nursery_evac_scheme_index_key)
      .then(admit_arm64_boolean_and_xcons)
      .expect(invAll)
}
