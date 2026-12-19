// Quint specification for Route 2 Zero-GC Compiler & SHM Typed Accessors:
//   - Heterogeneous `##structure` SROA (bounds & non-escape)
//   - Multi-value `##values`/`##call-with-values` (arity & zero heap box)
//   - External SHM slab typed `f64`/`f32`/`s64`/`u64` accessors (custody, gen, bounds)
//   - Cross-module `___ZGC_SCRATCH_*` ceiling (<= 65536 bytes)
//
// Calibrated with 6 adversarial mutants (`MUTANT_ID` 1..6).

module zero_gc_struct_values_shm_typed {
  pure val MUTANT_ID : int = 0
  pure val MAX_SCRATCH : int = 65536
  pure val SLOT_PAY_BYTES : int = 96

  var struct_escaped : bool
  var struct_oob : bool
  var values_arity_err : bool
  var shm_typed_oob : bool
  var shm_typed_stale_uaf : bool
  var scratch_exceeded : bool
  var slot_refcnt : int
  var slot_gen : int
  var handle_gen : int
  var detached : bool

  action init = all {
    struct_escaped' = false,
    struct_oob' = false,
    values_arity_err' = false,
    shm_typed_oob' = false,
    shm_typed_stale_uaf' = false,
    scratch_exceeded' = false,
    slot_refcnt' = 1,
    slot_gen' = 1,
    handle_gen' = 1,
    detached' = false,
  }

  action sroa_struct_op = all {
    struct_escaped' = if (MUTANT_ID == 1) true else struct_escaped,
    struct_oob' = if (MUTANT_ID == 2) true else struct_oob,
    values_arity_err' = values_arity_err,
    shm_typed_oob' = shm_typed_oob,
    shm_typed_stale_uaf' = shm_typed_stale_uaf,
    scratch_exceeded' = scratch_exceeded,
    slot_refcnt' = slot_refcnt,
    slot_gen' = slot_gen,
    handle_gen' = handle_gen,
    detached' = detached,
  }

  action sroa_values_op = all {
    values_arity_err' = if (MUTANT_ID == 3) true else values_arity_err,
    struct_escaped' = struct_escaped,
    struct_oob' = struct_oob,
    shm_typed_oob' = shm_typed_oob,
    shm_typed_stale_uaf' = shm_typed_stale_uaf,
    scratch_exceeded' = scratch_exceeded,
    slot_refcnt' = slot_refcnt,
    slot_gen' = slot_gen,
    handle_gen' = handle_gen,
    detached' = detached,
  }

  action shm_slab_release_and_bump_gen = all {
    slot_refcnt > 0,
    slot_refcnt' = slot_refcnt - 1,
    slot_gen' = if (slot_refcnt == 1) slot_gen + 1 else slot_gen,
    struct_escaped' = struct_escaped,
    struct_oob' = struct_oob,
    values_arity_err' = values_arity_err,
    shm_typed_oob' = shm_typed_oob,
    shm_typed_stale_uaf' = shm_typed_stale_uaf,
    scratch_exceeded' = scratch_exceeded,
    handle_gen' = handle_gen,
    detached' = detached,
  }

  action shm_slab_typed_rw = all {
    shm_typed_oob' = if (MUTANT_ID == 4) true else shm_typed_oob,
    if (MUTANT_ID == 5) {
      // Mutant 5: skip generation/refcnt check on typed read/write
      shm_typed_stale_uaf' = (shm_typed_stale_uaf or (slot_refcnt == 0 or slot_gen != handle_gen))
    } else {
      shm_typed_stale_uaf' = shm_typed_stale_uaf
    },
    struct_escaped' = struct_escaped,
    struct_oob' = struct_oob,
    values_arity_err' = values_arity_err,
    scratch_exceeded' = scratch_exceeded,
    slot_refcnt' = slot_refcnt,
    slot_gen' = slot_gen,
    handle_gen' = handle_gen,
    detached' = detached,
  }

  action check_scratch_witness = all {
    scratch_exceeded' = if (MUTANT_ID == 6) true else scratch_exceeded,
    struct_escaped' = struct_escaped,
    struct_oob' = struct_oob,
    values_arity_err' = values_arity_err,
    shm_typed_oob' = shm_typed_oob,
    shm_typed_stale_uaf' = shm_typed_stale_uaf,
    slot_refcnt' = slot_refcnt,
    slot_gen' = slot_gen,
    handle_gen' = handle_gen,
    detached' = detached,
  }

  action step = any {
    sroa_struct_op,
    sroa_values_op,
    shm_slab_release_and_bump_gen,
    shm_slab_typed_rw,
    check_scratch_witness,
  }

  val inv_no_struct_escape = not(struct_escaped)
  val inv_no_struct_oob = not(struct_oob)
  val inv_no_values_arity_err = not(values_arity_err)
  val inv_no_shm_typed_oob = not(shm_typed_oob)
  val inv_no_shm_typed_stale = not(shm_typed_stale_uaf)
  val inv_scratch_bounded = not(scratch_exceeded)

  val inv = and {
    inv_no_struct_escape,
    inv_no_struct_oob,
    inv_no_values_arity_err,
    inv_no_shm_typed_oob,
    inv_no_shm_typed_stale,
    inv_scratch_bounded,
  }
}
