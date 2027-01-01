// AUTO-GENERATED from generational-gc/gc-business-logic/lean/GcBusinessQuintSpecs.lean
// Single-source LeanPoo.Quint POO prototype + 5 oracle-preserving native/enclave real-bug mutants.

module native_backend_and_enclave_contracts {
  var shrink_enclave_active: bool
  var ext_header_mutated_in_enclave: bool
  var hot_arena_touched_vmstate: bool
  var hot_arena_shrunk: bool
  var shrink_trapped: bool
  var satb_mode: int
  var src_white_shaded: bool
  var move_slots_uaf: bool
  var fp_pool_cap: int
  var fp_outer_live: int
  var fp_inner_reg: int
  var fp_live_clobbered: bool
  var sp_base: int
  var sp_large_off: int
  var sp_off_computed: int
  var sp_addr_corrupted: bool
  var int_limit: int
  var int_peak: int
  var x64_store3_depth: int
  var x64_scanned_depth: int

  action init = all {
    shrink_enclave_active' = false,
    ext_header_mutated_in_enclave' = false,
    hot_arena_touched_vmstate' = false,
    hot_arena_shrunk' = false,
    shrink_trapped' = false,
    satb_mode' = 0,
    src_white_shaded' = false,
    move_slots_uaf' = false,
    fp_pool_cap' = 8,
    fp_outer_live' = 0,
    fp_inner_reg' = 0,
    fp_live_clobbered' = false,
    sp_base' = 1000000,
    sp_large_off' = 32776,
    sp_off_computed' = 0,
    sp_addr_corrupted' = false,
    int_limit' = 12,
    int_peak' = 0,
    x64_store3_depth' = 3,
    x64_scanned_depth' = 3,
  }

  action enclave_shrink_external_leaf: bool = all {
    shrink_enclave_active,
    shrink_trapped' = true,
    shrink_enclave_active' = false,
    ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action enclave_shrink_hot_arena: bool = all {
    shrink_enclave_active,
    hot_arena_shrunk' = true,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action enter_shrink_enclave: bool = all {
    not(shrink_enclave_active),
    shrink_enclave_active' = true,
    shrink_trapped' = false,
    ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action arm_im_sync_handshake: bool = all {
    (satb_mode == 0),
    satb_mode' = 2,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action gc_move_slots_white_src_to_black_dst: bool = all {
    (satb_mode == 2),
    src_white_shaded' = true,
    move_slots_uaf' = false,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_outer_push: bool = all {
    (fp_outer_live < 4),
    fp_outer_live' = (fp_outer_live + 1),
    fp_inner_reg' = 0,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_inner_from_int: bool = all {
    (fp_outer_live > 0),
    ((fp_outer_live + 2) <= fp_pool_cap),
    fp_inner_reg' = fp_outer_live,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action arm64_sp_spill_large_off: bool = all {
    (sp_off_computed == 0),
    sp_off_computed' = (sp_base + sp_large_off),
    sp_addr_corrupted' = false,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action admit_native_proc_within_budget: bool = all {
    (int_peak < int_limit),
    int_peak' = (int_peak + 1),
    x64_scanned_depth' = x64_store3_depth,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, x64_store3_depth' = x64_store3_depth,
  }

  action step = any {
    enclave_shrink_external_leaf,
    enclave_shrink_hot_arena,
    enter_shrink_enclave,
    arm_im_sync_handshake,
    gc_move_slots_white_src_to_black_dst,
    lower_f64_outer_push,
    lower_f64_inner_from_int,
    arm64_sp_spill_large_off,
    admit_native_proc_within_budget,
  }

  val no_enclave_external_shrink_bypass = not((ext_header_mutated_in_enclave or hot_arena_touched_vmstate))
  val no_move_slots_im_sync_uaf = not(move_slots_uaf)
  val no_fp_cross_domain_live_clobber = not((fp_live_clobbered or (((fp_outer_live > 0) and (fp_inner_reg < fp_outer_live)) and (fp_inner_reg > 0))))
  val no_arm64_sp_off_self_clobber = not((sp_addr_corrupted or ((sp_off_computed > 0) and (sp_off_computed != (sp_base + sp_large_off)))))
  val no_native_scratch_or_depth_overflow = not(((int_peak > int_limit) or (x64_scanned_depth < x64_store3_depth)))

  val invAll = all {
    no_enclave_external_shrink_bypass,
    no_move_slots_im_sync_uaf,
    no_fp_cross_domain_live_clobber,
    no_arm64_sp_off_self_clobber,
    no_native_scratch_or_depth_overflow,
  }

  run safeNativeAndEnclaveLifecycleTest =
    init
      .then(enter_shrink_enclave)
      .then(enclave_shrink_hot_arena)
      .then(enclave_shrink_external_leaf)
      .then(arm_im_sync_handshake)
      .then(gc_move_slots_white_src_to_black_dst)
      .then(lower_f64_outer_push)
      .then(lower_f64_inner_from_int)
      .then(arm64_sp_spill_large_off)
      .then(admit_native_proc_within_budget)
      .expect(invAll)
}

module neg_enclave_shrink_bypass {
  var shrink_enclave_active: bool
  var ext_header_mutated_in_enclave: bool
  var hot_arena_touched_vmstate: bool
  var hot_arena_shrunk: bool
  var shrink_trapped: bool
  var satb_mode: int
  var src_white_shaded: bool
  var move_slots_uaf: bool
  var fp_pool_cap: int
  var fp_outer_live: int
  var fp_inner_reg: int
  var fp_live_clobbered: bool
  var sp_base: int
  var sp_large_off: int
  var sp_off_computed: int
  var sp_addr_corrupted: bool
  var int_limit: int
  var int_peak: int
  var x64_store3_depth: int
  var x64_scanned_depth: int

  action init = all {
    shrink_enclave_active' = false,
    ext_header_mutated_in_enclave' = false,
    hot_arena_touched_vmstate' = false,
    hot_arena_shrunk' = false,
    shrink_trapped' = false,
    satb_mode' = 0,
    src_white_shaded' = false,
    move_slots_uaf' = false,
    fp_pool_cap' = 8,
    fp_outer_live' = 0,
    fp_inner_reg' = 0,
    fp_live_clobbered' = false,
    sp_base' = 1000000,
    sp_large_off' = 32776,
    sp_off_computed' = 0,
    sp_addr_corrupted' = false,
    int_limit' = 12,
    int_peak' = 0,
    x64_store3_depth' = 3,
    x64_scanned_depth' = 3,
  }

  action enclave_shrink_external_leaf: bool = all {
    shrink_enclave_active,
    ext_header_mutated_in_enclave' = true,
    shrink_trapped' = false,
    shrink_enclave_active' = shrink_enclave_active, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action enclave_shrink_hot_arena: bool = all {
    shrink_enclave_active,
    hot_arena_shrunk' = true,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action enter_shrink_enclave: bool = all {
    not(shrink_enclave_active),
    shrink_enclave_active' = true,
    shrink_trapped' = false,
    ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action arm_im_sync_handshake: bool = all {
    (satb_mode == 0),
    satb_mode' = 2,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action gc_move_slots_white_src_to_black_dst: bool = all {
    (satb_mode == 2),
    src_white_shaded' = true,
    move_slots_uaf' = false,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_outer_push: bool = all {
    (fp_outer_live < 4),
    fp_outer_live' = (fp_outer_live + 1),
    fp_inner_reg' = 0,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_inner_from_int: bool = all {
    (fp_outer_live > 0),
    ((fp_outer_live + 2) <= fp_pool_cap),
    fp_inner_reg' = fp_outer_live,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action arm64_sp_spill_large_off: bool = all {
    (sp_off_computed == 0),
    sp_off_computed' = (sp_base + sp_large_off),
    sp_addr_corrupted' = false,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action admit_native_proc_within_budget: bool = all {
    (int_peak < int_limit),
    int_peak' = (int_peak + 1),
    x64_scanned_depth' = x64_store3_depth,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, x64_store3_depth' = x64_store3_depth,
  }

  action step = any {
    enclave_shrink_external_leaf,
    enclave_shrink_hot_arena,
    enter_shrink_enclave,
    arm_im_sync_handshake,
    gc_move_slots_white_src_to_black_dst,
    lower_f64_outer_push,
    lower_f64_inner_from_int,
    arm64_sp_spill_large_off,
    admit_native_proc_within_budget,
  }

  val no_enclave_external_shrink_bypass = not((ext_header_mutated_in_enclave or hot_arena_touched_vmstate))
  val no_move_slots_im_sync_uaf = not(move_slots_uaf)
  val no_fp_cross_domain_live_clobber = not((fp_live_clobbered or (((fp_outer_live > 0) and (fp_inner_reg < fp_outer_live)) and (fp_inner_reg > 0))))
  val no_arm64_sp_off_self_clobber = not((sp_addr_corrupted or ((sp_off_computed > 0) and (sp_off_computed != (sp_base + sp_large_off)))))
  val no_native_scratch_or_depth_overflow = not(((int_peak > int_limit) or (x64_scanned_depth < x64_store3_depth)))

  val invAll = all {
    no_enclave_external_shrink_bypass,
    no_move_slots_im_sync_uaf,
    no_fp_cross_domain_live_clobber,
    no_arm64_sp_off_self_clobber,
    no_native_scratch_or_depth_overflow,
  }

  run safeNativeAndEnclaveLifecycleTest =
    init
      .then(enter_shrink_enclave)
      .then(enclave_shrink_hot_arena)
      .then(enclave_shrink_external_leaf)
      .then(arm_im_sync_handshake)
      .then(gc_move_slots_white_src_to_black_dst)
      .then(lower_f64_outer_push)
      .then(lower_f64_inner_from_int)
      .then(arm64_sp_spill_large_off)
      .then(admit_native_proc_within_budget)
      .expect(invAll)
}

module neg_move_slots_skip_im_sync_insert {
  var shrink_enclave_active: bool
  var ext_header_mutated_in_enclave: bool
  var hot_arena_touched_vmstate: bool
  var hot_arena_shrunk: bool
  var shrink_trapped: bool
  var satb_mode: int
  var src_white_shaded: bool
  var move_slots_uaf: bool
  var fp_pool_cap: int
  var fp_outer_live: int
  var fp_inner_reg: int
  var fp_live_clobbered: bool
  var sp_base: int
  var sp_large_off: int
  var sp_off_computed: int
  var sp_addr_corrupted: bool
  var int_limit: int
  var int_peak: int
  var x64_store3_depth: int
  var x64_scanned_depth: int

  action init = all {
    shrink_enclave_active' = false,
    ext_header_mutated_in_enclave' = false,
    hot_arena_touched_vmstate' = false,
    hot_arena_shrunk' = false,
    shrink_trapped' = false,
    satb_mode' = 0,
    src_white_shaded' = false,
    move_slots_uaf' = false,
    fp_pool_cap' = 8,
    fp_outer_live' = 0,
    fp_inner_reg' = 0,
    fp_live_clobbered' = false,
    sp_base' = 1000000,
    sp_large_off' = 32776,
    sp_off_computed' = 0,
    sp_addr_corrupted' = false,
    int_limit' = 12,
    int_peak' = 0,
    x64_store3_depth' = 3,
    x64_scanned_depth' = 3,
  }

  action enclave_shrink_external_leaf: bool = all {
    shrink_enclave_active,
    shrink_trapped' = true,
    shrink_enclave_active' = false,
    ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action enclave_shrink_hot_arena: bool = all {
    shrink_enclave_active,
    hot_arena_shrunk' = true,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action enter_shrink_enclave: bool = all {
    not(shrink_enclave_active),
    shrink_enclave_active' = true,
    shrink_trapped' = false,
    ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action arm_im_sync_handshake: bool = all {
    (satb_mode == 0),
    satb_mode' = 2,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action gc_move_slots_white_src_to_black_dst: bool = all {
    (satb_mode == 2),
    src_white_shaded' = false,
    move_slots_uaf' = true,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_outer_push: bool = all {
    (fp_outer_live < 4),
    fp_outer_live' = (fp_outer_live + 1),
    fp_inner_reg' = 0,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_inner_from_int: bool = all {
    (fp_outer_live > 0),
    ((fp_outer_live + 2) <= fp_pool_cap),
    fp_inner_reg' = fp_outer_live,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action arm64_sp_spill_large_off: bool = all {
    (sp_off_computed == 0),
    sp_off_computed' = (sp_base + sp_large_off),
    sp_addr_corrupted' = false,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action admit_native_proc_within_budget: bool = all {
    (int_peak < int_limit),
    int_peak' = (int_peak + 1),
    x64_scanned_depth' = x64_store3_depth,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, x64_store3_depth' = x64_store3_depth,
  }

  action step = any {
    enclave_shrink_external_leaf,
    enclave_shrink_hot_arena,
    enter_shrink_enclave,
    arm_im_sync_handshake,
    gc_move_slots_white_src_to_black_dst,
    lower_f64_outer_push,
    lower_f64_inner_from_int,
    arm64_sp_spill_large_off,
    admit_native_proc_within_budget,
  }

  val no_enclave_external_shrink_bypass = not((ext_header_mutated_in_enclave or hot_arena_touched_vmstate))
  val no_move_slots_im_sync_uaf = not(move_slots_uaf)
  val no_fp_cross_domain_live_clobber = not((fp_live_clobbered or (((fp_outer_live > 0) and (fp_inner_reg < fp_outer_live)) and (fp_inner_reg > 0))))
  val no_arm64_sp_off_self_clobber = not((sp_addr_corrupted or ((sp_off_computed > 0) and (sp_off_computed != (sp_base + sp_large_off)))))
  val no_native_scratch_or_depth_overflow = not(((int_peak > int_limit) or (x64_scanned_depth < x64_store3_depth)))

  val invAll = all {
    no_enclave_external_shrink_bypass,
    no_move_slots_im_sync_uaf,
    no_fp_cross_domain_live_clobber,
    no_arm64_sp_off_self_clobber,
    no_native_scratch_or_depth_overflow,
  }

  run safeNativeAndEnclaveLifecycleTest =
    init
      .then(enter_shrink_enclave)
      .then(enclave_shrink_hot_arena)
      .then(enclave_shrink_external_leaf)
      .then(arm_im_sync_handshake)
      .then(gc_move_slots_white_src_to_black_dst)
      .then(lower_f64_outer_push)
      .then(lower_f64_inner_from_int)
      .then(arm64_sp_spill_large_off)
      .then(admit_native_proc_within_budget)
      .expect(invAll)
}

module neg_f64_cross_domain_clobber {
  var shrink_enclave_active: bool
  var ext_header_mutated_in_enclave: bool
  var hot_arena_touched_vmstate: bool
  var hot_arena_shrunk: bool
  var shrink_trapped: bool
  var satb_mode: int
  var src_white_shaded: bool
  var move_slots_uaf: bool
  var fp_pool_cap: int
  var fp_outer_live: int
  var fp_inner_reg: int
  var fp_live_clobbered: bool
  var sp_base: int
  var sp_large_off: int
  var sp_off_computed: int
  var sp_addr_corrupted: bool
  var int_limit: int
  var int_peak: int
  var x64_store3_depth: int
  var x64_scanned_depth: int

  action init = all {
    shrink_enclave_active' = false,
    ext_header_mutated_in_enclave' = false,
    hot_arena_touched_vmstate' = false,
    hot_arena_shrunk' = false,
    shrink_trapped' = false,
    satb_mode' = 0,
    src_white_shaded' = false,
    move_slots_uaf' = false,
    fp_pool_cap' = 8,
    fp_outer_live' = 0,
    fp_inner_reg' = 0,
    fp_live_clobbered' = false,
    sp_base' = 1000000,
    sp_large_off' = 32776,
    sp_off_computed' = 0,
    sp_addr_corrupted' = false,
    int_limit' = 12,
    int_peak' = 0,
    x64_store3_depth' = 3,
    x64_scanned_depth' = 3,
  }

  action enclave_shrink_external_leaf: bool = all {
    shrink_enclave_active,
    shrink_trapped' = true,
    shrink_enclave_active' = false,
    ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action enclave_shrink_hot_arena: bool = all {
    shrink_enclave_active,
    hot_arena_shrunk' = true,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action enter_shrink_enclave: bool = all {
    not(shrink_enclave_active),
    shrink_enclave_active' = true,
    shrink_trapped' = false,
    ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action arm_im_sync_handshake: bool = all {
    (satb_mode == 0),
    satb_mode' = 2,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action gc_move_slots_white_src_to_black_dst: bool = all {
    (satb_mode == 2),
    src_white_shaded' = true,
    move_slots_uaf' = false,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_outer_push: bool = all {
    (fp_outer_live < 4),
    fp_outer_live' = (fp_outer_live + 1),
    fp_inner_reg' = 0,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_inner_from_int: bool = all {
    (fp_outer_live > 0),
    ((fp_outer_live + 2) <= fp_pool_cap),
    fp_inner_reg' = 0,
    fp_live_clobbered' = true,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action arm64_sp_spill_large_off: bool = all {
    (sp_off_computed == 0),
    sp_off_computed' = (sp_base + sp_large_off),
    sp_addr_corrupted' = false,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action admit_native_proc_within_budget: bool = all {
    (int_peak < int_limit),
    int_peak' = (int_peak + 1),
    x64_scanned_depth' = x64_store3_depth,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, x64_store3_depth' = x64_store3_depth,
  }

  action step = any {
    enclave_shrink_external_leaf,
    enclave_shrink_hot_arena,
    enter_shrink_enclave,
    arm_im_sync_handshake,
    gc_move_slots_white_src_to_black_dst,
    lower_f64_outer_push,
    lower_f64_inner_from_int,
    arm64_sp_spill_large_off,
    admit_native_proc_within_budget,
  }

  val no_enclave_external_shrink_bypass = not((ext_header_mutated_in_enclave or hot_arena_touched_vmstate))
  val no_move_slots_im_sync_uaf = not(move_slots_uaf)
  val no_fp_cross_domain_live_clobber = not((fp_live_clobbered or (((fp_outer_live > 0) and (fp_inner_reg < fp_outer_live)) and (fp_inner_reg > 0))))
  val no_arm64_sp_off_self_clobber = not((sp_addr_corrupted or ((sp_off_computed > 0) and (sp_off_computed != (sp_base + sp_large_off)))))
  val no_native_scratch_or_depth_overflow = not(((int_peak > int_limit) or (x64_scanned_depth < x64_store3_depth)))

  val invAll = all {
    no_enclave_external_shrink_bypass,
    no_move_slots_im_sync_uaf,
    no_fp_cross_domain_live_clobber,
    no_arm64_sp_off_self_clobber,
    no_native_scratch_or_depth_overflow,
  }

  run safeNativeAndEnclaveLifecycleTest =
    init
      .then(enter_shrink_enclave)
      .then(enclave_shrink_hot_arena)
      .then(enclave_shrink_external_leaf)
      .then(arm_im_sync_handshake)
      .then(gc_move_slots_white_src_to_black_dst)
      .then(lower_f64_outer_push)
      .then(lower_f64_inner_from_int)
      .then(arm64_sp_spill_large_off)
      .then(admit_native_proc_within_budget)
      .expect(invAll)
}

module neg_arm64_sp_off_self_clobber {
  var shrink_enclave_active: bool
  var ext_header_mutated_in_enclave: bool
  var hot_arena_touched_vmstate: bool
  var hot_arena_shrunk: bool
  var shrink_trapped: bool
  var satb_mode: int
  var src_white_shaded: bool
  var move_slots_uaf: bool
  var fp_pool_cap: int
  var fp_outer_live: int
  var fp_inner_reg: int
  var fp_live_clobbered: bool
  var sp_base: int
  var sp_large_off: int
  var sp_off_computed: int
  var sp_addr_corrupted: bool
  var int_limit: int
  var int_peak: int
  var x64_store3_depth: int
  var x64_scanned_depth: int

  action init = all {
    shrink_enclave_active' = false,
    ext_header_mutated_in_enclave' = false,
    hot_arena_touched_vmstate' = false,
    hot_arena_shrunk' = false,
    shrink_trapped' = false,
    satb_mode' = 0,
    src_white_shaded' = false,
    move_slots_uaf' = false,
    fp_pool_cap' = 8,
    fp_outer_live' = 0,
    fp_inner_reg' = 0,
    fp_live_clobbered' = false,
    sp_base' = 1000000,
    sp_large_off' = 32776,
    sp_off_computed' = 0,
    sp_addr_corrupted' = false,
    int_limit' = 12,
    int_peak' = 0,
    x64_store3_depth' = 3,
    x64_scanned_depth' = 3,
  }

  action enclave_shrink_external_leaf: bool = all {
    shrink_enclave_active,
    shrink_trapped' = true,
    shrink_enclave_active' = false,
    ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action enclave_shrink_hot_arena: bool = all {
    shrink_enclave_active,
    hot_arena_shrunk' = true,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action enter_shrink_enclave: bool = all {
    not(shrink_enclave_active),
    shrink_enclave_active' = true,
    shrink_trapped' = false,
    ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action arm_im_sync_handshake: bool = all {
    (satb_mode == 0),
    satb_mode' = 2,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action gc_move_slots_white_src_to_black_dst: bool = all {
    (satb_mode == 2),
    src_white_shaded' = true,
    move_slots_uaf' = false,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_outer_push: bool = all {
    (fp_outer_live < 4),
    fp_outer_live' = (fp_outer_live + 1),
    fp_inner_reg' = 0,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_inner_from_int: bool = all {
    (fp_outer_live > 0),
    ((fp_outer_live + 2) <= fp_pool_cap),
    fp_inner_reg' = fp_outer_live,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action arm64_sp_spill_large_off: bool = all {
    (sp_off_computed == 0),
    sp_off_computed' = (sp_large_off + sp_large_off),
    sp_addr_corrupted' = true,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action admit_native_proc_within_budget: bool = all {
    (int_peak < int_limit),
    int_peak' = (int_peak + 1),
    x64_scanned_depth' = x64_store3_depth,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, x64_store3_depth' = x64_store3_depth,
  }

  action step = any {
    enclave_shrink_external_leaf,
    enclave_shrink_hot_arena,
    enter_shrink_enclave,
    arm_im_sync_handshake,
    gc_move_slots_white_src_to_black_dst,
    lower_f64_outer_push,
    lower_f64_inner_from_int,
    arm64_sp_spill_large_off,
    admit_native_proc_within_budget,
  }

  val no_enclave_external_shrink_bypass = not((ext_header_mutated_in_enclave or hot_arena_touched_vmstate))
  val no_move_slots_im_sync_uaf = not(move_slots_uaf)
  val no_fp_cross_domain_live_clobber = not((fp_live_clobbered or (((fp_outer_live > 0) and (fp_inner_reg < fp_outer_live)) and (fp_inner_reg > 0))))
  val no_arm64_sp_off_self_clobber = not((sp_addr_corrupted or ((sp_off_computed > 0) and (sp_off_computed != (sp_base + sp_large_off)))))
  val no_native_scratch_or_depth_overflow = not(((int_peak > int_limit) or (x64_scanned_depth < x64_store3_depth)))

  val invAll = all {
    no_enclave_external_shrink_bypass,
    no_move_slots_im_sync_uaf,
    no_fp_cross_domain_live_clobber,
    no_arm64_sp_off_self_clobber,
    no_native_scratch_or_depth_overflow,
  }

  run safeNativeAndEnclaveLifecycleTest =
    init
      .then(enter_shrink_enclave)
      .then(enclave_shrink_hot_arena)
      .then(enclave_shrink_external_leaf)
      .then(arm_im_sync_handshake)
      .then(gc_move_slots_white_src_to_black_dst)
      .then(lower_f64_outer_push)
      .then(lower_f64_inner_from_int)
      .then(arm64_sp_spill_large_off)
      .then(admit_native_proc_within_budget)
      .expect(invAll)
}

module neg_scratch_pool_overflow {
  var shrink_enclave_active: bool
  var ext_header_mutated_in_enclave: bool
  var hot_arena_touched_vmstate: bool
  var hot_arena_shrunk: bool
  var shrink_trapped: bool
  var satb_mode: int
  var src_white_shaded: bool
  var move_slots_uaf: bool
  var fp_pool_cap: int
  var fp_outer_live: int
  var fp_inner_reg: int
  var fp_live_clobbered: bool
  var sp_base: int
  var sp_large_off: int
  var sp_off_computed: int
  var sp_addr_corrupted: bool
  var int_limit: int
  var int_peak: int
  var x64_store3_depth: int
  var x64_scanned_depth: int

  action init = all {
    shrink_enclave_active' = false,
    ext_header_mutated_in_enclave' = false,
    hot_arena_touched_vmstate' = false,
    hot_arena_shrunk' = false,
    shrink_trapped' = false,
    satb_mode' = 0,
    src_white_shaded' = false,
    move_slots_uaf' = false,
    fp_pool_cap' = 8,
    fp_outer_live' = 0,
    fp_inner_reg' = 0,
    fp_live_clobbered' = false,
    sp_base' = 1000000,
    sp_large_off' = 32776,
    sp_off_computed' = 0,
    sp_addr_corrupted' = false,
    int_limit' = 12,
    int_peak' = 0,
    x64_store3_depth' = 3,
    x64_scanned_depth' = 3,
  }

  action enclave_shrink_external_leaf: bool = all {
    shrink_enclave_active,
    shrink_trapped' = true,
    shrink_enclave_active' = false,
    ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action enclave_shrink_hot_arena: bool = all {
    shrink_enclave_active,
    hot_arena_shrunk' = true,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action enter_shrink_enclave: bool = all {
    not(shrink_enclave_active),
    shrink_enclave_active' = true,
    shrink_trapped' = false,
    ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, satb_mode' = satb_mode, src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action arm_im_sync_handshake: bool = all {
    (satb_mode == 0),
    satb_mode' = 2,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, src_white_shaded' = src_white_shaded,
    move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action gc_move_slots_white_src_to_black_dst: bool = all {
    (satb_mode == 2),
    src_white_shaded' = true,
    move_slots_uaf' = false,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_outer_push: bool = all {
    (fp_outer_live < 4),
    fp_outer_live' = (fp_outer_live + 1),
    fp_inner_reg' = 0,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base, sp_large_off' = sp_large_off,
    sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action lower_f64_inner_from_int: bool = all {
    (fp_outer_live > 0),
    ((fp_outer_live + 2) <= fp_pool_cap),
    fp_inner_reg' = fp_outer_live,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_live_clobbered' = fp_live_clobbered, sp_base' = sp_base,
    sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth,
    x64_scanned_depth' = x64_scanned_depth,
  }

  action arm64_sp_spill_large_off: bool = all {
    (sp_off_computed == 0),
    sp_off_computed' = (sp_base + sp_large_off),
    sp_addr_corrupted' = false,
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, int_limit' = int_limit, int_peak' = int_peak, x64_store3_depth' = x64_store3_depth, x64_scanned_depth' = x64_scanned_depth,
  }

  action admit_native_proc_within_budget: bool = all {
    int_peak' = (int_limit + 2),
    x64_scanned_depth' = (x64_store3_depth - 1),
    shrink_enclave_active' = shrink_enclave_active, ext_header_mutated_in_enclave' = ext_header_mutated_in_enclave, hot_arena_touched_vmstate' = hot_arena_touched_vmstate, hot_arena_shrunk' = hot_arena_shrunk, shrink_trapped' = shrink_trapped, satb_mode' = satb_mode,
    src_white_shaded' = src_white_shaded, move_slots_uaf' = move_slots_uaf, fp_pool_cap' = fp_pool_cap, fp_outer_live' = fp_outer_live, fp_inner_reg' = fp_inner_reg, fp_live_clobbered' = fp_live_clobbered,
    sp_base' = sp_base, sp_large_off' = sp_large_off, sp_off_computed' = sp_off_computed, sp_addr_corrupted' = sp_addr_corrupted, int_limit' = int_limit, x64_store3_depth' = x64_store3_depth,
  }

  action step = any {
    enclave_shrink_external_leaf,
    enclave_shrink_hot_arena,
    enter_shrink_enclave,
    arm_im_sync_handshake,
    gc_move_slots_white_src_to_black_dst,
    lower_f64_outer_push,
    lower_f64_inner_from_int,
    arm64_sp_spill_large_off,
    admit_native_proc_within_budget,
  }

  val no_enclave_external_shrink_bypass = not((ext_header_mutated_in_enclave or hot_arena_touched_vmstate))
  val no_move_slots_im_sync_uaf = not(move_slots_uaf)
  val no_fp_cross_domain_live_clobber = not((fp_live_clobbered or (((fp_outer_live > 0) and (fp_inner_reg < fp_outer_live)) and (fp_inner_reg > 0))))
  val no_arm64_sp_off_self_clobber = not((sp_addr_corrupted or ((sp_off_computed > 0) and (sp_off_computed != (sp_base + sp_large_off)))))
  val no_native_scratch_or_depth_overflow = not(((int_peak > int_limit) or (x64_scanned_depth < x64_store3_depth)))

  val invAll = all {
    no_enclave_external_shrink_bypass,
    no_move_slots_im_sync_uaf,
    no_fp_cross_domain_live_clobber,
    no_arm64_sp_off_self_clobber,
    no_native_scratch_or_depth_overflow,
  }

  run safeNativeAndEnclaveLifecycleTest =
    init
      .then(enter_shrink_enclave)
      .then(enclave_shrink_hot_arena)
      .then(enclave_shrink_external_leaf)
      .then(arm_im_sync_handshake)
      .then(gc_move_slots_white_src_to_black_dst)
      .then(lower_f64_outer_push)
      .then(lower_f64_inner_from_int)
      .then(arm64_sp_spill_large_off)
      .then(admit_native_proc_within_budget)
      .expect(invAll)
}
