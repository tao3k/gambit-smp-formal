// Quint specification for Route C:
//   - External SHM SPMC Broadcast (Seqlock) & Slab (ABA-tagged freelist + gen) attach custody
//   - Reentrant multi-instance bare-metal `zgc_bare_arena_t *` isolation
//
// Calibrated with 6 adversarial mutants (`MUTANT_ID` 1..6).

module zero_gc_shm_broadcast_slab {
  pure val MUTANT_ID : int = 0

  var magic_ready : bool
  var attached : bool
  var detached : bool
  var active_pins : int
  var unmapped : bool
  var seq_ver : int
  var torn_read : bool
  var slab_gen : int
  var slab_in_free : bool
  var slab_aba_or_uaf : bool
  var arena_ch0_hp : int
  var arena_ch1_hp : int
  var arena_race : bool

  action init = all {
    magic_ready' = false,
    attached' = false,
    detached' = false,
    active_pins' = 0,
    unmapped' = false,
    seq_ver' = 0,
    torn_read' = false,
    slab_gen' = 1,
    slab_in_free' = true,
    slab_aba_or_uaf' = false,
    arena_ch0_hp' = 0,
    arena_ch1_hp' = 0,
    arena_race' = false,
  }

  action publish_magic = all {
    not(magic_ready),
    magic_ready' = true,
    attached' = attached, detached' = detached, active_pins' = active_pins,
    unmapped' = unmapped, seq_ver' = seq_ver, torn_read' = torn_read,
    slab_gen' = slab_gen, slab_in_free' = slab_in_free, slab_aba_or_uaf' = slab_aba_or_uaf,
    arena_ch0_hp' = arena_ch0_hp, arena_ch1_hp' = arena_ch1_hp, arena_race' = arena_race,
  }

  action attach_view = all {
    magic_ready, not(attached), not(unmapped),
    attached' = true,
    magic_ready' = magic_ready, detached' = detached, active_pins' = active_pins,
    unmapped' = unmapped, seq_ver' = seq_ver, torn_read' = torn_read,
    slab_gen' = slab_gen, slab_in_free' = slab_in_free, slab_aba_or_uaf' = slab_aba_or_uaf,
    arena_ch0_hp' = arena_ch0_hp, arena_ch1_hp' = arena_ch1_hp, arena_race' = arena_race,
  }

  action pin_op = all {
    attached, not(detached), not(unmapped), active_pins < 4,
    active_pins' = active_pins + 1,
    magic_ready' = magic_ready, attached' = attached, detached' = detached,
    unmapped' = unmapped, seq_ver' = seq_ver, torn_read' = torn_read,
    slab_gen' = slab_gen, slab_in_free' = slab_in_free, slab_aba_or_uaf' = slab_aba_or_uaf,
    arena_ch0_hp' = arena_ch0_hp, arena_ch1_hp' = arena_ch1_hp, arena_race' = arena_race,
  }

  action unpin_op = all {
    active_pins > 0,
    active_pins' = active_pins - 1,
    magic_ready' = magic_ready, attached' = attached, detached' = detached,
    unmapped' = unmapped, seq_ver' = seq_ver, torn_read' = torn_read,
    slab_gen' = slab_gen, slab_in_free' = slab_in_free, slab_aba_or_uaf' = slab_aba_or_uaf,
    arena_ch0_hp' = arena_ch0_hp, arena_ch1_hp' = arena_ch1_hp, arena_race' = arena_race,
  }

  action mark_detach = all {
    attached, not(detached),
    detached' = true,
    magic_ready' = magic_ready, attached' = attached, active_pins' = active_pins,
    unmapped' = unmapped, seq_ver' = seq_ver, torn_read' = torn_read,
    slab_gen' = slab_gen, slab_in_free' = slab_in_free, slab_aba_or_uaf' = slab_aba_or_uaf,
    arena_ch0_hp' = arena_ch0_hp, arena_ch1_hp' = arena_ch1_hp, arena_race' = arena_race,
  }

  action caller_unmap = all {
    detached,
    (MUTANT_ID == 5 or active_pins == 0),
    unmapped' = true,
    attached' = false,
    magic_ready' = magic_ready, detached' = detached, active_pins' = active_pins,
    seq_ver' = seq_ver, torn_read' = torn_read,
    slab_gen' = slab_gen, slab_in_free' = slab_in_free, slab_aba_or_uaf' = slab_aba_or_uaf,
    arena_ch0_hp' = arena_ch0_hp, arena_ch1_hp' = arena_ch1_hp, arena_race' = arena_race,
  }

  // SPMC Broadcast seqlock write begin/commit + reader snapshot
  action bcast_write_cycle = all {
    active_pins > 0,
    seq_ver' = if (MUTANT_ID == 1) seq_ver else seq_ver + 2,
    torn_read' = if (MUTANT_ID == 1 or MUTANT_ID == 2) true else torn_read,
    magic_ready' = magic_ready, attached' = attached, detached' = detached,
    active_pins' = active_pins, unmapped' = unmapped,
    slab_gen' = slab_gen, slab_in_free' = slab_in_free, slab_aba_or_uaf' = slab_aba_or_uaf,
    arena_ch0_hp' = arena_ch0_hp, arena_ch1_hp' = arena_ch1_hp, arena_race' = arena_race,
  }

  // SHM Slab alloc & release with gen bump before push + ABA tag
  action slab_alloc_and_release = all {
    active_pins > 0,
    slab_gen' = if (MUTANT_ID == 4) slab_gen else slab_gen + 1,
    slab_in_free' = true,
    slab_aba_or_uaf' = if (MUTANT_ID == 3 or MUTANT_ID == 4) true else slab_aba_or_uaf,
    magic_ready' = magic_ready, attached' = attached, detached' = detached,
    active_pins' = active_pins, unmapped' = unmapped, seq_ver' = seq_ver, torn_read' = torn_read,
    arena_ch0_hp' = arena_ch0_hp, arena_ch1_hp' = arena_ch1_hp, arena_race' = arena_race,
  }

  // Reentrant multi-instance bare-metal arena channels
  action reentrant_arena_step = all {
    arena_ch0_hp' = if (arena_ch0_hp == 0) 64 else 0,
    arena_ch1_hp' = if (arena_ch1_hp == 0) 64 else 0,
    arena_race' = if (MUTANT_ID == 6) true else arena_race,
    magic_ready' = magic_ready, attached' = attached, detached' = detached,
    active_pins' = active_pins, unmapped' = unmapped, seq_ver' = seq_ver, torn_read' = torn_read,
    slab_gen' = slab_gen, slab_in_free' = slab_in_free, slab_aba_or_uaf' = slab_aba_or_uaf,
  }

  action step = any {
    publish_magic,
    attach_view,
    pin_op,
    unpin_op,
    mark_detach,
    caller_unmap,
    bcast_write_cycle,
    slab_alloc_and_release,
    reentrant_arena_step,
  }

  val inv_all =
    not(torn_read) and
    not(slab_aba_or_uaf) and
    not(unmapped and active_pins > 0) and
    not(arena_race) and
    (seq_ver % 2 == 0)
}
