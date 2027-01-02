// Auto-generated via LeanPoo.Quint MOP (Shared Concurrent Bitfield & Card-Untag Contracts)

module gc_shared_bitfield_contracts {
  var sec_has_weak: int
  var sec_has_ptrs: int
  var sec_weak_hinted: int
  var major_sweep_state: int
  var sweep_claims: int
  var lost_flag_bits: int
  var weak_recycle_violation: int
  var gcht_low_dirty: int
  var gcht_rehashing: int
  var gcht_cursor_pins: int
  var cursor_pin_clobbered: int
  var rehash_pin_race: int
  var prefetch_checked: int
  var prefetch_null_ub: int

  action init = all {
    sec_has_weak' = 0,
    sec_has_ptrs' = 0,
    sec_weak_hinted' = 0,
    major_sweep_state' = 0,
    sweep_claims' = 0,
    lost_flag_bits' = 0,
    weak_recycle_violation' = 0,
    gcht_low_dirty' = 1,
    gcht_rehashing' = 0,
    gcht_cursor_pins' = 0,
    cursor_pin_clobbered' = 0,
    rehash_pin_race' = 0,
    prefetch_checked' = 0,
    prefetch_null_ub' = 0,
  }

  action atomic_set_has_weak: bool = all {
    (sec_has_weak == 0),
    sec_has_weak' = 1,
    sec_weak_hinted' = 1,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_set_has_ptrs: bool = all {
    (sec_has_ptrs == 0),
    sec_has_ptrs' = 1,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_claim_major_sweep: bool = all {
    (major_sweep_state == 0),
    major_sweep_state' = 1,
    sweep_claims' = (sweep_claims + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_finish_major_sweep: bool = all {
    (major_sweep_state == 1),
    major_sweep_state' = 2,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_recycle_dead_section_guarded: bool = all {
    (major_sweep_state == 2),
    (sec_weak_hinted == 0),
    major_sweep_state' = 0,
    sweep_claims' = 0,
    sec_has_ptrs' = 0,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing,
    gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_clear_weak_hint_after_remark: bool = all {
    (sec_weak_hinted == 1),
    (major_sweep_state == 2),
    sec_weak_hinted' = 0,
    sec_has_weak' = 0,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_pin_cursor: bool = all {
    (gcht_cursor_pins < 3),
    (gcht_rehashing == 0),
    gcht_cursor_pins' = (gcht_cursor_pins + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_unpin_cursor: bool = all {
    (gcht_cursor_pins > 0),
    gcht_cursor_pins' = (gcht_cursor_pins - 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_cas_clear_gcht_low_flags: bool = all {
    (gcht_low_dirty == 1),
    gcht_low_dirty' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_mark_gcht_low_dirty: bool = all {
    (gcht_low_dirty == 0),
    gcht_low_dirty' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_acquire_check_rehash: bool = all {
    (gcht_cursor_pins == 0),
    (gcht_rehashing == 0),
    gcht_rehashing' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_finish_rehash: bool = all {
    (gcht_rehashing == 1),
    gcht_rehashing' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action card_scan_guarded_raw_tag_word: bool = all {
    (sec_has_ptrs == 1),
    prefetch_checked' = (prefetch_checked + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action step = any {
    atomic_set_has_weak,
    atomic_set_has_ptrs,
    atomic_claim_major_sweep,
    atomic_finish_major_sweep,
    atomic_recycle_dead_section_guarded,
    atomic_clear_weak_hint_after_remark,
    gc_marker_pin_cursor,
    gc_marker_unpin_cursor,
    mutator_cas_clear_gcht_low_flags,
    mutator_mark_gcht_low_dirty,
    mutator_acquire_check_rehash,
    mutator_finish_rehash,
    card_scan_guarded_raw_tag_word,
  }

  val invNoLostMsectionFlags = (lost_flag_bits == 0)
  val invSingleSweepClaimPerCycle = (sweep_claims <= 1)
  val invNoWeakSectionRecycle = (weak_recycle_violation == 0)
  val invNoGchtCursorClobber = (cursor_pin_clobbered == 0)
  val invNoGchtRehashPinRace = (rehash_pin_race == 0)
  val invNoCardPrefetchNullUb = (prefetch_null_ub == 0)
  val invMsectionMetaStateBounds = (((sec_has_weak >= 0) and (sec_has_weak <= 1)) and (((sec_has_ptrs >= 0) and (sec_has_ptrs <= 1)) and (((sec_weak_hinted >= 0) and (sec_weak_hinted <= sec_has_weak)) and ((major_sweep_state >= 0) and (major_sweep_state <= 2)))))
  val invGchtRehashCursorExclusion = (((gcht_low_dirty >= 0) and (gcht_low_dirty <= 1)) and (((gcht_rehashing >= 0) and (gcht_rehashing <= 1)) and (((gcht_cursor_pins >= 0) and (gcht_cursor_pins <= 3)) and ((gcht_rehashing == 0) or (gcht_cursor_pins == 0)))))
  val invPrefetchCheckedNonNeg = (prefetch_checked >= 0)

  val invAll = all {
    invNoLostMsectionFlags,
    invSingleSweepClaimPerCycle,
    invNoWeakSectionRecycle,
    invNoGchtCursorClobber,
    invNoGchtRehashPinRace,
    invNoCardPrefetchNullUb,
    invMsectionMetaStateBounds,
    invGchtRehashCursorExclusion,
    invPrefetchCheckedNonNeg,
  }
}

module mut_non_atomic_gc_flags_rmw {
  var sec_has_weak: int
  var sec_has_ptrs: int
  var sec_weak_hinted: int
  var major_sweep_state: int
  var sweep_claims: int
  var lost_flag_bits: int
  var weak_recycle_violation: int
  var gcht_low_dirty: int
  var gcht_rehashing: int
  var gcht_cursor_pins: int
  var cursor_pin_clobbered: int
  var rehash_pin_race: int
  var prefetch_checked: int
  var prefetch_null_ub: int

  action init = all {
    sec_has_weak' = 0,
    sec_has_ptrs' = 0,
    sec_weak_hinted' = 0,
    major_sweep_state' = 0,
    sweep_claims' = 0,
    lost_flag_bits' = 0,
    weak_recycle_violation' = 0,
    gcht_low_dirty' = 1,
    gcht_rehashing' = 0,
    gcht_cursor_pins' = 0,
    cursor_pin_clobbered' = 0,
    rehash_pin_race' = 0,
    prefetch_checked' = 0,
    prefetch_null_ub' = 0,
  }

  action atomic_set_has_weak: bool = all {
    (sec_has_weak == 0),
    sec_has_weak' = 1,
    sec_weak_hinted' = 1,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_set_has_ptrs: bool = all {
    (sec_has_weak == 1),
    (sec_has_ptrs == 0),
    sec_has_ptrs' = 1,
    sec_has_weak' = 0,
    lost_flag_bits' = (lost_flag_bits + 1),
    sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing,
    gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_claim_major_sweep: bool = all {
    (major_sweep_state == 0),
    major_sweep_state' = 1,
    sweep_claims' = (sweep_claims + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_finish_major_sweep: bool = all {
    (major_sweep_state == 1),
    major_sweep_state' = 2,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_recycle_dead_section_guarded: bool = all {
    (major_sweep_state == 2),
    (sec_weak_hinted == 0),
    major_sweep_state' = 0,
    sweep_claims' = 0,
    sec_has_ptrs' = 0,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing,
    gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_clear_weak_hint_after_remark: bool = all {
    (sec_weak_hinted == 1),
    (major_sweep_state == 2),
    sec_weak_hinted' = 0,
    sec_has_weak' = 0,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_pin_cursor: bool = all {
    (gcht_cursor_pins < 3),
    (gcht_rehashing == 0),
    gcht_cursor_pins' = (gcht_cursor_pins + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_unpin_cursor: bool = all {
    (gcht_cursor_pins > 0),
    gcht_cursor_pins' = (gcht_cursor_pins - 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_cas_clear_gcht_low_flags: bool = all {
    (gcht_low_dirty == 1),
    gcht_low_dirty' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_mark_gcht_low_dirty: bool = all {
    (gcht_low_dirty == 0),
    gcht_low_dirty' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_acquire_check_rehash: bool = all {
    (gcht_cursor_pins == 0),
    (gcht_rehashing == 0),
    gcht_rehashing' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_finish_rehash: bool = all {
    (gcht_rehashing == 1),
    gcht_rehashing' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action card_scan_guarded_raw_tag_word: bool = all {
    (sec_has_ptrs == 1),
    prefetch_checked' = (prefetch_checked + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action step = any {
    atomic_set_has_weak,
    atomic_set_has_ptrs,
    atomic_claim_major_sweep,
    atomic_finish_major_sweep,
    atomic_recycle_dead_section_guarded,
    atomic_clear_weak_hint_after_remark,
    gc_marker_pin_cursor,
    gc_marker_unpin_cursor,
    mutator_cas_clear_gcht_low_flags,
    mutator_mark_gcht_low_dirty,
    mutator_acquire_check_rehash,
    mutator_finish_rehash,
    card_scan_guarded_raw_tag_word,
  }

  val invNoLostMsectionFlags = (lost_flag_bits == 0)
  val invSingleSweepClaimPerCycle = (sweep_claims <= 1)
  val invNoWeakSectionRecycle = (weak_recycle_violation == 0)
  val invNoGchtCursorClobber = (cursor_pin_clobbered == 0)
  val invNoGchtRehashPinRace = (rehash_pin_race == 0)
  val invNoCardPrefetchNullUb = (prefetch_null_ub == 0)
  val invMsectionMetaStateBounds = (((sec_has_weak >= 0) and (sec_has_weak <= 1)) and (((sec_has_ptrs >= 0) and (sec_has_ptrs <= 1)) and (((sec_weak_hinted >= 0) and (sec_weak_hinted <= sec_has_weak)) and ((major_sweep_state >= 0) and (major_sweep_state <= 2)))))
  val invGchtRehashCursorExclusion = (((gcht_low_dirty >= 0) and (gcht_low_dirty <= 1)) and (((gcht_rehashing >= 0) and (gcht_rehashing <= 1)) and (((gcht_cursor_pins >= 0) and (gcht_cursor_pins <= 3)) and ((gcht_rehashing == 0) or (gcht_cursor_pins == 0)))))
  val invPrefetchCheckedNonNeg = (prefetch_checked >= 0)

  val invAll = all {
    invNoLostMsectionFlags,
    invSingleSweepClaimPerCycle,
    invNoWeakSectionRecycle,
    invNoGchtCursorClobber,
    invNoGchtRehashPinRace,
    invNoCardPrefetchNullUb,
    invMsectionMetaStateBounds,
    invGchtRehashCursorExclusion,
    invPrefetchCheckedNonNeg,
  }
}

module mut_non_atomic_gcht_flags_clear {
  var sec_has_weak: int
  var sec_has_ptrs: int
  var sec_weak_hinted: int
  var major_sweep_state: int
  var sweep_claims: int
  var lost_flag_bits: int
  var weak_recycle_violation: int
  var gcht_low_dirty: int
  var gcht_rehashing: int
  var gcht_cursor_pins: int
  var cursor_pin_clobbered: int
  var rehash_pin_race: int
  var prefetch_checked: int
  var prefetch_null_ub: int

  action init = all {
    sec_has_weak' = 0,
    sec_has_ptrs' = 0,
    sec_weak_hinted' = 0,
    major_sweep_state' = 0,
    sweep_claims' = 0,
    lost_flag_bits' = 0,
    weak_recycle_violation' = 0,
    gcht_low_dirty' = 1,
    gcht_rehashing' = 0,
    gcht_cursor_pins' = 0,
    cursor_pin_clobbered' = 0,
    rehash_pin_race' = 0,
    prefetch_checked' = 0,
    prefetch_null_ub' = 0,
  }

  action atomic_set_has_weak: bool = all {
    (sec_has_weak == 0),
    sec_has_weak' = 1,
    sec_weak_hinted' = 1,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_set_has_ptrs: bool = all {
    (sec_has_ptrs == 0),
    sec_has_ptrs' = 1,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_claim_major_sweep: bool = all {
    (major_sweep_state == 0),
    major_sweep_state' = 1,
    sweep_claims' = (sweep_claims + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_finish_major_sweep: bool = all {
    (major_sweep_state == 1),
    major_sweep_state' = 2,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_recycle_dead_section_guarded: bool = all {
    (major_sweep_state == 2),
    (sec_weak_hinted == 0),
    major_sweep_state' = 0,
    sweep_claims' = 0,
    sec_has_ptrs' = 0,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing,
    gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_clear_weak_hint_after_remark: bool = all {
    (sec_weak_hinted == 1),
    (major_sweep_state == 2),
    sec_weak_hinted' = 0,
    sec_has_weak' = 0,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_pin_cursor: bool = all {
    (gcht_cursor_pins < 3),
    (gcht_rehashing == 0),
    gcht_cursor_pins' = (gcht_cursor_pins + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_unpin_cursor: bool = all {
    (gcht_cursor_pins > 0),
    gcht_cursor_pins' = (gcht_cursor_pins - 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_cas_clear_gcht_low_flags: bool = all {
    (gcht_low_dirty == 1),
    (gcht_cursor_pins > 0),
    gcht_low_dirty' = 0,
    gcht_cursor_pins' = 0,
    cursor_pin_clobbered' = (cursor_pin_clobbered + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_mark_gcht_low_dirty: bool = all {
    (gcht_low_dirty == 0),
    gcht_low_dirty' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_acquire_check_rehash: bool = all {
    (gcht_cursor_pins == 0),
    (gcht_rehashing == 0),
    gcht_rehashing' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_finish_rehash: bool = all {
    (gcht_rehashing == 1),
    gcht_rehashing' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action card_scan_guarded_raw_tag_word: bool = all {
    (sec_has_ptrs == 1),
    prefetch_checked' = (prefetch_checked + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action step = any {
    atomic_set_has_weak,
    atomic_set_has_ptrs,
    atomic_claim_major_sweep,
    atomic_finish_major_sweep,
    atomic_recycle_dead_section_guarded,
    atomic_clear_weak_hint_after_remark,
    gc_marker_pin_cursor,
    gc_marker_unpin_cursor,
    mutator_cas_clear_gcht_low_flags,
    mutator_mark_gcht_low_dirty,
    mutator_acquire_check_rehash,
    mutator_finish_rehash,
    card_scan_guarded_raw_tag_word,
  }

  val invNoLostMsectionFlags = (lost_flag_bits == 0)
  val invSingleSweepClaimPerCycle = (sweep_claims <= 1)
  val invNoWeakSectionRecycle = (weak_recycle_violation == 0)
  val invNoGchtCursorClobber = (cursor_pin_clobbered == 0)
  val invNoGchtRehashPinRace = (rehash_pin_race == 0)
  val invNoCardPrefetchNullUb = (prefetch_null_ub == 0)
  val invMsectionMetaStateBounds = (((sec_has_weak >= 0) and (sec_has_weak <= 1)) and (((sec_has_ptrs >= 0) and (sec_has_ptrs <= 1)) and (((sec_weak_hinted >= 0) and (sec_weak_hinted <= sec_has_weak)) and ((major_sweep_state >= 0) and (major_sweep_state <= 2)))))
  val invGchtRehashCursorExclusion = (((gcht_low_dirty >= 0) and (gcht_low_dirty <= 1)) and (((gcht_rehashing >= 0) and (gcht_rehashing <= 1)) and (((gcht_cursor_pins >= 0) and (gcht_cursor_pins <= 3)) and ((gcht_rehashing == 0) or (gcht_cursor_pins == 0)))))
  val invPrefetchCheckedNonNeg = (prefetch_checked >= 0)

  val invAll = all {
    invNoLostMsectionFlags,
    invSingleSweepClaimPerCycle,
    invNoWeakSectionRecycle,
    invNoGchtCursorClobber,
    invNoGchtRehashPinRace,
    invNoCardPrefetchNullUb,
    invMsectionMetaStateBounds,
    invGchtRehashCursorExclusion,
    invPrefetchCheckedNonNeg,
  }
}

module mut_plain_load_gcht_rehash {
  var sec_has_weak: int
  var sec_has_ptrs: int
  var sec_weak_hinted: int
  var major_sweep_state: int
  var sweep_claims: int
  var lost_flag_bits: int
  var weak_recycle_violation: int
  var gcht_low_dirty: int
  var gcht_rehashing: int
  var gcht_cursor_pins: int
  var cursor_pin_clobbered: int
  var rehash_pin_race: int
  var prefetch_checked: int
  var prefetch_null_ub: int

  action init = all {
    sec_has_weak' = 0,
    sec_has_ptrs' = 0,
    sec_weak_hinted' = 0,
    major_sweep_state' = 0,
    sweep_claims' = 0,
    lost_flag_bits' = 0,
    weak_recycle_violation' = 0,
    gcht_low_dirty' = 1,
    gcht_rehashing' = 0,
    gcht_cursor_pins' = 0,
    cursor_pin_clobbered' = 0,
    rehash_pin_race' = 0,
    prefetch_checked' = 0,
    prefetch_null_ub' = 0,
  }

  action atomic_set_has_weak: bool = all {
    (sec_has_weak == 0),
    sec_has_weak' = 1,
    sec_weak_hinted' = 1,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_set_has_ptrs: bool = all {
    (sec_has_ptrs == 0),
    sec_has_ptrs' = 1,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_claim_major_sweep: bool = all {
    (major_sweep_state == 0),
    major_sweep_state' = 1,
    sweep_claims' = (sweep_claims + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_finish_major_sweep: bool = all {
    (major_sweep_state == 1),
    major_sweep_state' = 2,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_recycle_dead_section_guarded: bool = all {
    (major_sweep_state == 2),
    (sec_weak_hinted == 0),
    major_sweep_state' = 0,
    sweep_claims' = 0,
    sec_has_ptrs' = 0,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing,
    gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_clear_weak_hint_after_remark: bool = all {
    (sec_weak_hinted == 1),
    (major_sweep_state == 2),
    sec_weak_hinted' = 0,
    sec_has_weak' = 0,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_pin_cursor: bool = all {
    (gcht_cursor_pins < 3),
    (gcht_rehashing == 0),
    gcht_cursor_pins' = (gcht_cursor_pins + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_unpin_cursor: bool = all {
    (gcht_cursor_pins > 0),
    gcht_cursor_pins' = (gcht_cursor_pins - 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_cas_clear_gcht_low_flags: bool = all {
    (gcht_low_dirty == 1),
    gcht_low_dirty' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_mark_gcht_low_dirty: bool = all {
    (gcht_low_dirty == 0),
    gcht_low_dirty' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_acquire_check_rehash: bool = all {
    (gcht_cursor_pins > 0),
    (gcht_rehashing == 0),
    gcht_rehashing' = 1,
    rehash_pin_race' = (rehash_pin_race + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_finish_rehash: bool = all {
    (gcht_rehashing == 1),
    gcht_rehashing' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action card_scan_guarded_raw_tag_word: bool = all {
    (sec_has_ptrs == 1),
    prefetch_checked' = (prefetch_checked + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action step = any {
    atomic_set_has_weak,
    atomic_set_has_ptrs,
    atomic_claim_major_sweep,
    atomic_finish_major_sweep,
    atomic_recycle_dead_section_guarded,
    atomic_clear_weak_hint_after_remark,
    gc_marker_pin_cursor,
    gc_marker_unpin_cursor,
    mutator_cas_clear_gcht_low_flags,
    mutator_mark_gcht_low_dirty,
    mutator_acquire_check_rehash,
    mutator_finish_rehash,
    card_scan_guarded_raw_tag_word,
  }

  val invNoLostMsectionFlags = (lost_flag_bits == 0)
  val invSingleSweepClaimPerCycle = (sweep_claims <= 1)
  val invNoWeakSectionRecycle = (weak_recycle_violation == 0)
  val invNoGchtCursorClobber = (cursor_pin_clobbered == 0)
  val invNoGchtRehashPinRace = (rehash_pin_race == 0)
  val invNoCardPrefetchNullUb = (prefetch_null_ub == 0)
  val invMsectionMetaStateBounds = (((sec_has_weak >= 0) and (sec_has_weak <= 1)) and (((sec_has_ptrs >= 0) and (sec_has_ptrs <= 1)) and (((sec_weak_hinted >= 0) and (sec_weak_hinted <= sec_has_weak)) and ((major_sweep_state >= 0) and (major_sweep_state <= 2)))))
  val invGchtRehashCursorExclusion = (((gcht_low_dirty >= 0) and (gcht_low_dirty <= 1)) and (((gcht_rehashing >= 0) and (gcht_rehashing <= 1)) and (((gcht_cursor_pins >= 0) and (gcht_cursor_pins <= 3)) and ((gcht_rehashing == 0) or (gcht_cursor_pins == 0)))))
  val invPrefetchCheckedNonNeg = (prefetch_checked >= 0)

  val invAll = all {
    invNoLostMsectionFlags,
    invSingleSweepClaimPerCycle,
    invNoWeakSectionRecycle,
    invNoGchtCursorClobber,
    invNoGchtRehashPinRace,
    invNoCardPrefetchNullUb,
    invMsectionMetaStateBounds,
    invGchtRehashCursorExclusion,
    invPrefetchCheckedNonNeg,
  }
}

module mut_unchecked_card_bloom_untag {
  var sec_has_weak: int
  var sec_has_ptrs: int
  var sec_weak_hinted: int
  var major_sweep_state: int
  var sweep_claims: int
  var lost_flag_bits: int
  var weak_recycle_violation: int
  var gcht_low_dirty: int
  var gcht_rehashing: int
  var gcht_cursor_pins: int
  var cursor_pin_clobbered: int
  var rehash_pin_race: int
  var prefetch_checked: int
  var prefetch_null_ub: int

  action init = all {
    sec_has_weak' = 0,
    sec_has_ptrs' = 0,
    sec_weak_hinted' = 0,
    major_sweep_state' = 0,
    sweep_claims' = 0,
    lost_flag_bits' = 0,
    weak_recycle_violation' = 0,
    gcht_low_dirty' = 1,
    gcht_rehashing' = 0,
    gcht_cursor_pins' = 0,
    cursor_pin_clobbered' = 0,
    rehash_pin_race' = 0,
    prefetch_checked' = 0,
    prefetch_null_ub' = 0,
  }

  action atomic_set_has_weak: bool = all {
    (sec_has_weak == 0),
    sec_has_weak' = 1,
    sec_weak_hinted' = 1,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_set_has_ptrs: bool = all {
    (sec_has_ptrs == 0),
    sec_has_ptrs' = 1,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_claim_major_sweep: bool = all {
    (major_sweep_state == 0),
    major_sweep_state' = 1,
    sweep_claims' = (sweep_claims + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_finish_major_sweep: bool = all {
    (major_sweep_state == 1),
    major_sweep_state' = 2,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_recycle_dead_section_guarded: bool = all {
    (major_sweep_state == 2),
    (sec_weak_hinted == 0),
    major_sweep_state' = 0,
    sweep_claims' = 0,
    sec_has_ptrs' = 0,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing,
    gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_clear_weak_hint_after_remark: bool = all {
    (sec_weak_hinted == 1),
    (major_sweep_state == 2),
    sec_weak_hinted' = 0,
    sec_has_weak' = 0,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_pin_cursor: bool = all {
    (gcht_cursor_pins < 3),
    (gcht_rehashing == 0),
    gcht_cursor_pins' = (gcht_cursor_pins + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_unpin_cursor: bool = all {
    (gcht_cursor_pins > 0),
    gcht_cursor_pins' = (gcht_cursor_pins - 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_cas_clear_gcht_low_flags: bool = all {
    (gcht_low_dirty == 1),
    gcht_low_dirty' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_mark_gcht_low_dirty: bool = all {
    (gcht_low_dirty == 0),
    gcht_low_dirty' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_acquire_check_rehash: bool = all {
    (gcht_cursor_pins == 0),
    (gcht_rehashing == 0),
    gcht_rehashing' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_finish_rehash: bool = all {
    (gcht_rehashing == 1),
    gcht_rehashing' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action card_scan_guarded_raw_tag_word: bool = all {
    (sec_has_ptrs == 1),
    prefetch_checked' = (prefetch_checked + 1),
    prefetch_null_ub' = (prefetch_null_ub + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race,
  }

  action step = any {
    atomic_set_has_weak,
    atomic_set_has_ptrs,
    atomic_claim_major_sweep,
    atomic_finish_major_sweep,
    atomic_recycle_dead_section_guarded,
    atomic_clear_weak_hint_after_remark,
    gc_marker_pin_cursor,
    gc_marker_unpin_cursor,
    mutator_cas_clear_gcht_low_flags,
    mutator_mark_gcht_low_dirty,
    mutator_acquire_check_rehash,
    mutator_finish_rehash,
    card_scan_guarded_raw_tag_word,
  }

  val invNoLostMsectionFlags = (lost_flag_bits == 0)
  val invSingleSweepClaimPerCycle = (sweep_claims <= 1)
  val invNoWeakSectionRecycle = (weak_recycle_violation == 0)
  val invNoGchtCursorClobber = (cursor_pin_clobbered == 0)
  val invNoGchtRehashPinRace = (rehash_pin_race == 0)
  val invNoCardPrefetchNullUb = (prefetch_null_ub == 0)
  val invMsectionMetaStateBounds = (((sec_has_weak >= 0) and (sec_has_weak <= 1)) and (((sec_has_ptrs >= 0) and (sec_has_ptrs <= 1)) and (((sec_weak_hinted >= 0) and (sec_weak_hinted <= sec_has_weak)) and ((major_sweep_state >= 0) and (major_sweep_state <= 2)))))
  val invGchtRehashCursorExclusion = (((gcht_low_dirty >= 0) and (gcht_low_dirty <= 1)) and (((gcht_rehashing >= 0) and (gcht_rehashing <= 1)) and (((gcht_cursor_pins >= 0) and (gcht_cursor_pins <= 3)) and ((gcht_rehashing == 0) or (gcht_cursor_pins == 0)))))
  val invPrefetchCheckedNonNeg = (prefetch_checked >= 0)

  val invAll = all {
    invNoLostMsectionFlags,
    invSingleSweepClaimPerCycle,
    invNoWeakSectionRecycle,
    invNoGchtCursorClobber,
    invNoGchtRehashPinRace,
    invNoCardPrefetchNullUb,
    invMsectionMetaStateBounds,
    invGchtRehashCursorExclusion,
    invPrefetchCheckedNonNeg,
  }
}

module mut_stale_major_sweep_state_double_sweep {
  var sec_has_weak: int
  var sec_has_ptrs: int
  var sec_weak_hinted: int
  var major_sweep_state: int
  var sweep_claims: int
  var lost_flag_bits: int
  var weak_recycle_violation: int
  var gcht_low_dirty: int
  var gcht_rehashing: int
  var gcht_cursor_pins: int
  var cursor_pin_clobbered: int
  var rehash_pin_race: int
  var prefetch_checked: int
  var prefetch_null_ub: int

  action init = all {
    sec_has_weak' = 0,
    sec_has_ptrs' = 0,
    sec_weak_hinted' = 0,
    major_sweep_state' = 0,
    sweep_claims' = 0,
    lost_flag_bits' = 0,
    weak_recycle_violation' = 0,
    gcht_low_dirty' = 1,
    gcht_rehashing' = 0,
    gcht_cursor_pins' = 0,
    cursor_pin_clobbered' = 0,
    rehash_pin_race' = 0,
    prefetch_checked' = 0,
    prefetch_null_ub' = 0,
  }

  action atomic_set_has_weak: bool = all {
    (sec_has_weak == 0),
    sec_has_weak' = 1,
    sec_weak_hinted' = 1,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_set_has_ptrs: bool = all {
    (sec_has_ptrs == 0),
    sec_has_ptrs' = 1,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_claim_major_sweep: bool = all {
    (major_sweep_state <= 1),
    major_sweep_state' = 1,
    sweep_claims' = (sweep_claims + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_finish_major_sweep: bool = all {
    (major_sweep_state == 1),
    major_sweep_state' = 2,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_recycle_dead_section_guarded: bool = all {
    (major_sweep_state == 2),
    (sec_weak_hinted == 0),
    major_sweep_state' = 0,
    sweep_claims' = 0,
    sec_has_ptrs' = 0,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing,
    gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_clear_weak_hint_after_remark: bool = all {
    (sec_weak_hinted == 1),
    (major_sweep_state == 2),
    sec_weak_hinted' = 0,
    sec_has_weak' = 0,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_pin_cursor: bool = all {
    (gcht_cursor_pins < 3),
    (gcht_rehashing == 0),
    gcht_cursor_pins' = (gcht_cursor_pins + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_unpin_cursor: bool = all {
    (gcht_cursor_pins > 0),
    gcht_cursor_pins' = (gcht_cursor_pins - 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_cas_clear_gcht_low_flags: bool = all {
    (gcht_low_dirty == 1),
    gcht_low_dirty' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_mark_gcht_low_dirty: bool = all {
    (gcht_low_dirty == 0),
    gcht_low_dirty' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_acquire_check_rehash: bool = all {
    (gcht_cursor_pins == 0),
    (gcht_rehashing == 0),
    gcht_rehashing' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_finish_rehash: bool = all {
    (gcht_rehashing == 1),
    gcht_rehashing' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action card_scan_guarded_raw_tag_word: bool = all {
    (sec_has_ptrs == 1),
    prefetch_checked' = (prefetch_checked + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action step = any {
    atomic_set_has_weak,
    atomic_set_has_ptrs,
    atomic_claim_major_sweep,
    atomic_finish_major_sweep,
    atomic_recycle_dead_section_guarded,
    atomic_clear_weak_hint_after_remark,
    gc_marker_pin_cursor,
    gc_marker_unpin_cursor,
    mutator_cas_clear_gcht_low_flags,
    mutator_mark_gcht_low_dirty,
    mutator_acquire_check_rehash,
    mutator_finish_rehash,
    card_scan_guarded_raw_tag_word,
  }

  val invNoLostMsectionFlags = (lost_flag_bits == 0)
  val invSingleSweepClaimPerCycle = (sweep_claims <= 1)
  val invNoWeakSectionRecycle = (weak_recycle_violation == 0)
  val invNoGchtCursorClobber = (cursor_pin_clobbered == 0)
  val invNoGchtRehashPinRace = (rehash_pin_race == 0)
  val invNoCardPrefetchNullUb = (prefetch_null_ub == 0)
  val invMsectionMetaStateBounds = (((sec_has_weak >= 0) and (sec_has_weak <= 1)) and (((sec_has_ptrs >= 0) and (sec_has_ptrs <= 1)) and (((sec_weak_hinted >= 0) and (sec_weak_hinted <= sec_has_weak)) and ((major_sweep_state >= 0) and (major_sweep_state <= 2)))))
  val invGchtRehashCursorExclusion = (((gcht_low_dirty >= 0) and (gcht_low_dirty <= 1)) and (((gcht_rehashing >= 0) and (gcht_rehashing <= 1)) and (((gcht_cursor_pins >= 0) and (gcht_cursor_pins <= 3)) and ((gcht_rehashing == 0) or (gcht_cursor_pins == 0)))))
  val invPrefetchCheckedNonNeg = (prefetch_checked >= 0)

  val invAll = all {
    invNoLostMsectionFlags,
    invSingleSweepClaimPerCycle,
    invNoWeakSectionRecycle,
    invNoGchtCursorClobber,
    invNoGchtRehashPinRace,
    invNoCardPrefetchNullUb,
    invMsectionMetaStateBounds,
    invGchtRehashCursorExclusion,
    invPrefetchCheckedNonNeg,
  }
}

module mut_unreleased_weak_hinted_drop {
  var sec_has_weak: int
  var sec_has_ptrs: int
  var sec_weak_hinted: int
  var major_sweep_state: int
  var sweep_claims: int
  var lost_flag_bits: int
  var weak_recycle_violation: int
  var gcht_low_dirty: int
  var gcht_rehashing: int
  var gcht_cursor_pins: int
  var cursor_pin_clobbered: int
  var rehash_pin_race: int
  var prefetch_checked: int
  var prefetch_null_ub: int

  action init = all {
    sec_has_weak' = 0,
    sec_has_ptrs' = 0,
    sec_weak_hinted' = 0,
    major_sweep_state' = 0,
    sweep_claims' = 0,
    lost_flag_bits' = 0,
    weak_recycle_violation' = 0,
    gcht_low_dirty' = 1,
    gcht_rehashing' = 0,
    gcht_cursor_pins' = 0,
    cursor_pin_clobbered' = 0,
    rehash_pin_race' = 0,
    prefetch_checked' = 0,
    prefetch_null_ub' = 0,
  }

  action atomic_set_has_weak: bool = all {
    (sec_has_weak == 0),
    sec_has_weak' = 1,
    sec_weak_hinted' = 1,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_set_has_ptrs: bool = all {
    (sec_has_ptrs == 0),
    sec_has_ptrs' = 1,
    sec_has_weak' = sec_has_weak, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_claim_major_sweep: bool = all {
    (major_sweep_state == 0),
    major_sweep_state' = 1,
    sweep_claims' = (sweep_claims + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_finish_major_sweep: bool = all {
    (major_sweep_state == 1),
    major_sweep_state' = 2,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation,
    gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_recycle_dead_section_guarded: bool = all {
    (major_sweep_state == 2),
    (sec_weak_hinted == 1),
    major_sweep_state' = 0,
    weak_recycle_violation' = (weak_recycle_violation + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action atomic_clear_weak_hint_after_remark: bool = all {
    (sec_weak_hinted == 1),
    (major_sweep_state == 2),
    sec_weak_hinted' = 0,
    sec_has_weak' = 0,
    sec_has_ptrs' = sec_has_ptrs, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits, weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty,
    gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked, prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_pin_cursor: bool = all {
    (gcht_cursor_pins < 3),
    (gcht_rehashing == 0),
    gcht_cursor_pins' = (gcht_cursor_pins + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action gc_marker_unpin_cursor: bool = all {
    (gcht_cursor_pins > 0),
    gcht_cursor_pins' = (gcht_cursor_pins - 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_cas_clear_gcht_low_flags: bool = all {
    (gcht_low_dirty == 1),
    gcht_low_dirty' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_mark_gcht_low_dirty: bool = all {
    (gcht_low_dirty == 0),
    gcht_low_dirty' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_acquire_check_rehash: bool = all {
    (gcht_cursor_pins == 0),
    (gcht_rehashing == 0),
    gcht_rehashing' = 1,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action mutator_finish_rehash: bool = all {
    (gcht_rehashing == 1),
    gcht_rehashing' = 0,
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race, prefetch_checked' = prefetch_checked,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action card_scan_guarded_raw_tag_word: bool = all {
    (sec_has_ptrs == 1),
    prefetch_checked' = (prefetch_checked + 1),
    sec_has_weak' = sec_has_weak, sec_has_ptrs' = sec_has_ptrs, sec_weak_hinted' = sec_weak_hinted, major_sweep_state' = major_sweep_state, sweep_claims' = sweep_claims, lost_flag_bits' = lost_flag_bits,
    weak_recycle_violation' = weak_recycle_violation, gcht_low_dirty' = gcht_low_dirty, gcht_rehashing' = gcht_rehashing, gcht_cursor_pins' = gcht_cursor_pins, cursor_pin_clobbered' = cursor_pin_clobbered, rehash_pin_race' = rehash_pin_race,
    prefetch_null_ub' = prefetch_null_ub,
  }

  action step = any {
    atomic_set_has_weak,
    atomic_set_has_ptrs,
    atomic_claim_major_sweep,
    atomic_finish_major_sweep,
    atomic_recycle_dead_section_guarded,
    atomic_clear_weak_hint_after_remark,
    gc_marker_pin_cursor,
    gc_marker_unpin_cursor,
    mutator_cas_clear_gcht_low_flags,
    mutator_mark_gcht_low_dirty,
    mutator_acquire_check_rehash,
    mutator_finish_rehash,
    card_scan_guarded_raw_tag_word,
  }

  val invNoLostMsectionFlags = (lost_flag_bits == 0)
  val invSingleSweepClaimPerCycle = (sweep_claims <= 1)
  val invNoWeakSectionRecycle = (weak_recycle_violation == 0)
  val invNoGchtCursorClobber = (cursor_pin_clobbered == 0)
  val invNoGchtRehashPinRace = (rehash_pin_race == 0)
  val invNoCardPrefetchNullUb = (prefetch_null_ub == 0)
  val invMsectionMetaStateBounds = (((sec_has_weak >= 0) and (sec_has_weak <= 1)) and (((sec_has_ptrs >= 0) and (sec_has_ptrs <= 1)) and (((sec_weak_hinted >= 0) and (sec_weak_hinted <= sec_has_weak)) and ((major_sweep_state >= 0) and (major_sweep_state <= 2)))))
  val invGchtRehashCursorExclusion = (((gcht_low_dirty >= 0) and (gcht_low_dirty <= 1)) and (((gcht_rehashing >= 0) and (gcht_rehashing <= 1)) and (((gcht_cursor_pins >= 0) and (gcht_cursor_pins <= 3)) and ((gcht_rehashing == 0) or (gcht_cursor_pins == 0)))))
  val invPrefetchCheckedNonNeg = (prefetch_checked >= 0)

  val invAll = all {
    invNoLostMsectionFlags,
    invSingleSweepClaimPerCycle,
    invNoWeakSectionRecycle,
    invNoGchtCursorClobber,
    invNoGchtRehashPinRace,
    invNoCardPrefetchNullUb,
    invMsectionMetaStateBounds,
    invGchtRehashCursorExclusion,
    invPrefetchCheckedNonNeg,
  }
}
