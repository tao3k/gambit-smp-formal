// -*- mode: quint; -*-
// Cross-Module Separate-Compilation `(declare (zero-gc))` Link-Time Witness Protocol.
//
// Models separate compilation of callee and caller modules with linker-enforced
// ABI witnesses (`___ZGC_VERIFIED_<c-id>`):
//   - Callee emits witness iff Stage A + Stage B pass AND (separate || explicit zero-gc-export).
//   - Caller calling external global under `(declare (zero-gc-extern ...))` emits an
//     un-eliminable linker witness reference.
//   - Linker rejects missing witnesses (forged extern, stale recompiled callee removing
//     zero-gc, Stage B boxed-flonum failure, or transitive unverified callee).
//   - Private `(declare (block))` helpers without `zero-gc-export` emit no global witness,
//     preventing duplicate-symbol collisions.
//
// 6 Adversarial Mutants (all MUST violate `inv_cross_module_sound`):
//   1. `stepMutSkipLinkerRef`
//   2. `stepMutEmitWitnessBeforeStageB`
//   3. `stepMutAllowForgedExternLink`
//   4. `stepMutAllowStaleCalleeLink`
//   5. `stepMutExportPrivateBlockCollision`
//   6. `stepMutAllowExportWithoutZeroGc`

module zero_gc_cross_module_link {
  // Phase: 0=idle, 1=callee_compiled, 2=caller_compiled, 3=linked, 4=ran
  var phase: int
  // Callee kind: 0=clean_zero_gc, 1=no_zero_gc, 2=stage_b_alloc, 3=stale_removed_zero_gc
  var callee_kind: int
  var callee_witness: bool
  var caller_needs_witness: bool
  var linked_ok: bool
  var runtime_alloc_fault: bool
  var dup_sym_fault: bool
  var bad_export_fault: bool
  var steps: int

  action init = all {
    phase' = 0,
    callee_kind' = 0,
    callee_witness' = false,
    caller_needs_witness' = false,
    linked_ok' = false,
    runtime_alloc_fault' = false,
    dup_sym_fault' = false,
    bad_export_fault' = false,
    steps' = 0,
  }

  action stepCompileCallee = {
    nondet k = oneOf(Set(0, 1, 2))
    all {
      phase == 0,
      phase' = 1,
      callee_kind' = k,
      callee_witness' = (k == 0),
      caller_needs_witness' = false,
      linked_ok' = false,
      runtime_alloc_fault' = runtime_alloc_fault,
      dup_sym_fault' = dup_sym_fault,
      bad_export_fault' = bad_export_fault,
      steps' = steps + 1,
    }
  }

  action stepCompileCallerExtern = all {
    phase == 1,
    phase' = 2,
    caller_needs_witness' = true,
    callee_kind' = callee_kind,
    callee_witness' = callee_witness,
    linked_ok' = false,
    runtime_alloc_fault' = runtime_alloc_fault,
    dup_sym_fault' = dup_sym_fault,
    bad_export_fault' = bad_export_fault,
    steps' = steps + 1,
  }

  // Separate stale recompile of callee removes `(declare (zero-gc))` -> witness disappears
  action stepStaleRecompileCallee = all {
    phase == 2,
    callee_kind == 0,
    callee_kind' = 3,
    callee_witness' = false,
    phase' = 2,
    caller_needs_witness' = caller_needs_witness,
    linked_ok' = false,
    runtime_alloc_fault' = runtime_alloc_fault,
    dup_sym_fault' = dup_sym_fault,
    bad_export_fault' = bad_export_fault,
    steps' = steps + 1,
  }

  // Strict native linker resolution
  action stepLinkStrict = {
    val ok = not(caller_needs_witness) or callee_witness
    all {
      phase == 2,
      phase' = if (ok) 3 else 0,
      linked_ok' = ok,
      callee_kind' = callee_kind,
      callee_witness' = callee_witness,
      caller_needs_witness' = caller_needs_witness,
      runtime_alloc_fault' = runtime_alloc_fault,
      dup_sym_fault' = dup_sym_fault,
      bad_export_fault' = bad_export_fault,
      steps' = steps + 1,
    }
  }

  action stepRunLinked = {
    val bad = (callee_kind != 0)
    all {
      phase == 3,
      linked_ok,
      phase' = 0,
      linked_ok' = false,
      runtime_alloc_fault' = (runtime_alloc_fault or bad),
      callee_kind' = callee_kind,
      callee_witness' = callee_witness,
      caller_needs_witness' = caller_needs_witness,
      dup_sym_fault' = dup_sym_fault,
      bad_export_fault' = bad_export_fault,
      steps' = steps + 1,
    }
  }

  // --- Adversarial Mutants ---

  action stepMutSkipLinkerRef = all {
    phase == 1,
    phase' = 2,
    caller_needs_witness' = false,
    callee_kind' = callee_kind,
    callee_witness' = callee_witness,
    linked_ok' = false,
    runtime_alloc_fault' = runtime_alloc_fault,
    dup_sym_fault' = dup_sym_fault,
    bad_export_fault' = bad_export_fault,
    steps' = steps + 1,
  }

  action stepMutEmitWitnessBeforeStageB = all {
    phase == 0,
    phase' = 1,
    callee_kind' = 2,
    callee_witness' = true,
    caller_needs_witness' = false,
    linked_ok' = false,
    runtime_alloc_fault' = runtime_alloc_fault,
    dup_sym_fault' = dup_sym_fault,
    bad_export_fault' = bad_export_fault,
    steps' = steps + 1,
  }

  action stepMutAllowForgedExternLink = all {
    phase == 2,
    callee_kind == 1,
    phase' = 3,
    linked_ok' = true,
    callee_kind' = callee_kind,
    callee_witness' = callee_witness,
    caller_needs_witness' = caller_needs_witness,
    runtime_alloc_fault' = runtime_alloc_fault,
    dup_sym_fault' = dup_sym_fault,
    bad_export_fault' = bad_export_fault,
    steps' = steps + 1,
  }

  action stepMutAllowStaleCalleeLink = all {
    phase == 2,
    callee_kind == 3,
    phase' = 3,
    linked_ok' = true,
    callee_kind' = callee_kind,
    callee_witness' = callee_witness,
    caller_needs_witness' = caller_needs_witness,
    runtime_alloc_fault' = runtime_alloc_fault,
    dup_sym_fault' = dup_sym_fault,
    bad_export_fault' = bad_export_fault,
    steps' = steps + 1,
  }

  action stepMutExportPrivateBlockCollision = all {
    phase == 1,
    dup_sym_fault' = true,
    phase' = phase,
    callee_kind' = callee_kind,
    callee_witness' = callee_witness,
    caller_needs_witness' = caller_needs_witness,
    linked_ok' = linked_ok,
    runtime_alloc_fault' = runtime_alloc_fault,
    bad_export_fault' = bad_export_fault,
    steps' = steps + 1,
  }

  action stepMutAllowExportWithoutZeroGc = all {
    phase == 0,
    callee_kind == 1,
    bad_export_fault' = true,
    phase' = 1,
    callee_kind' = 1,
    callee_witness' = true,
    caller_needs_witness' = false,
    linked_ok' = false,
    runtime_alloc_fault' = runtime_alloc_fault,
    dup_sym_fault' = dup_sym_fault,
    steps' = steps + 1,
  }

  action step = any {
    stepCompileCallee,
    stepCompileCallerExtern,
    stepStaleRecompileCallee,
    stepLinkStrict,
    stepRunLinked,
  }

  action stepMut1 = any { step, stepMutSkipLinkerRef }
  action stepMut2 = any { step, stepMutEmitWitnessBeforeStageB }
  action stepMut3 = any { step, stepMutAllowForgedExternLink }
  action stepMut4 = any { step, stepMutAllowStaleCalleeLink }
  action stepMut5 = any { step, stepMutExportPrivateBlockCollision }
  action stepMut6 = any { step, stepMutAllowExportWithoutZeroGc }

  val inv_cross_module_sound: bool = and {
    not(runtime_alloc_fault),
    not(dup_sym_fault),
    not(bad_export_fault),
    linked_ok implies (callee_kind == 0),
  }
}
