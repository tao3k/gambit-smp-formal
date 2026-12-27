// -*- mode: quint; -*-
// Freestanding Static-Arena C99 Backend Profile (`-target c99-zero-gc`)
// Soundness for bare-metal, HFT kernels, DSP, and RTOS consumers (e.g., Cortex-M4F/M7).
//
// Models compile-time admission & standalone C99 emission guarantees:
//   - Zero dynamic heap / OS symbols (`malloc`, `mmap`, `gambit.h`, `mem.c`).
//   - Acyclic Call-DAG (statically bounded stack depth & static arena ceiling).
//   - Target FPU policy enforcement (`f32`-only on Cortex-M4F rejects hidden soft-double).
//   - Zero `___SCMOBJ` runtime objects in bare-metal emitted C99 units.
//   - Host Gambit Enclave vs Bare-Metal C99 differential equivalence.
//
// 6 Adversarial Mutants (all MUST violate `inv_bare_metal_sound`):
//   1. `stepMutEmitMallocSymbol`
//   2. `stepMutEmitGambitHeaderDep`
//   3. `stepMutAllowCycleInCallDag`
//   4. `stepMutExceedStaticArenaCap`
//   5. `stepMutAllowSoftDoubleOnF32Target`
//   6. `stepMutAllowScmObjInBareTarget`

module zero_gc_bare_metal_profile {
  pure val STATIC_ARENA_CAP = 512
  pure val MAX_DAG_DEPTH = 4

  // Phase: 0=idle, 1=frontend_checked, 2=dag_analyzed, 3=c99_emitted, 4=diff_verified
  var phase: int
  // Target FPU profile: 0=f32_only (Cortex-M4F), 1=f64_hw (Cortex-M7/ARM64)
  var target_fpu: int
  var uses_f64: bool
  var dag_has_cycle: bool
  var dag_depth: int
  var wc_scratch_bytes: int
  var emits_heap_sym: bool
  var emits_gambit_h: bool
  var uses_scmobj: bool
  var diff_mismatch: bool
  var steps: int

  action init = all {
    phase' = 0,
    target_fpu' = 0,
    uses_f64' = false,
    dag_has_cycle' = false,
    dag_depth' = 0,
    wc_scratch_bytes' = 0,
    emits_heap_sym' = false,
    emits_gambit_h' = false,
    uses_scmobj' = false,
    diff_mismatch' = false,
    steps' = 0,
  }

  action stepSelectTargetAndCheckFrontend = {
    nondet fpu = oneOf(Set(0, 1))
    nondet want_f64 = oneOf(Set(false, true))
    val allowed = (fpu == 1) or not(want_f64)
    all {
      phase == 0,
      phase' = if (allowed) 1 else 0,
      target_fpu' = fpu,
      uses_f64' = if (allowed) want_f64 else false,
      dag_has_cycle' = false,
      dag_depth' = 0,
      wc_scratch_bytes' = 0,
      emits_heap_sym' = false,
      emits_gambit_h' = false,
      uses_scmobj' = false,
      diff_mismatch' = diff_mismatch,
      steps' = steps + 1,
    }
  }

  action stepAnalyzeCallDagBounded = {
    nondet d = oneOf(Set(1, 2, 3, 4))
    nondet bytes = oneOf(Set(0, 64, 256, 512))
    all {
      phase == 1,
      d <= MAX_DAG_DEPTH,
      bytes <= STATIC_ARENA_CAP,
      phase' = 2,
      target_fpu' = target_fpu,
      uses_f64' = uses_f64,
      dag_has_cycle' = false,
      dag_depth' = d,
      wc_scratch_bytes' = bytes,
      emits_heap_sym' = false,
      emits_gambit_h' = false,
      uses_scmobj' = false,
      diff_mismatch' = diff_mismatch,
      steps' = steps + 1,
    }
  }

  action stepEmitStandaloneC99 = all {
    phase == 2,
    not(dag_has_cycle),
    wc_scratch_bytes <= STATIC_ARENA_CAP,
    phase' = 3,
    target_fpu' = target_fpu,
    uses_f64' = uses_f64,
    dag_has_cycle' = false,
    dag_depth' = dag_depth,
    wc_scratch_bytes' = wc_scratch_bytes,
    emits_heap_sym' = false,
    emits_gambit_h' = false,
    uses_scmobj' = false,
    diff_mismatch' = diff_mismatch,
    steps' = steps + 1,
  }

  action stepDifferentialVerifyReset = all {
    phase == 3,
    phase' = 0,
    target_fpu' = target_fpu,
    uses_f64' = false,
    dag_has_cycle' = false,
    dag_depth' = 0,
    wc_scratch_bytes' = 0,
    emits_heap_sym' = false,
    emits_gambit_h' = false,
    uses_scmobj' = false,
    diff_mismatch' = false,
    steps' = steps + 1,
  }

  // --- 6 Adversarial Mutants ---

  action rawMutEmitMallocSymbol = all {
    phase == 2,
    phase' = 3,
    target_fpu' = target_fpu,
    uses_f64' = uses_f64,
    dag_has_cycle' = dag_has_cycle,
    dag_depth' = dag_depth,
    wc_scratch_bytes' = wc_scratch_bytes,
    emits_heap_sym' = true,
    emits_gambit_h' = false,
    uses_scmobj' = false,
    diff_mismatch' = diff_mismatch,
    steps' = steps + 1,
  }

  action rawMutEmitGambitHeaderDep = all {
    phase == 2,
    phase' = 3,
    target_fpu' = target_fpu,
    uses_f64' = uses_f64,
    dag_has_cycle' = dag_has_cycle,
    dag_depth' = dag_depth,
    wc_scratch_bytes' = wc_scratch_bytes,
    emits_heap_sym' = false,
    emits_gambit_h' = true,
    uses_scmobj' = false,
    diff_mismatch' = diff_mismatch,
    steps' = steps + 1,
  }

  action rawMutAllowCycleInCallDag = all {
    phase == 1,
    phase' = 3,
    target_fpu' = target_fpu,
    uses_f64' = uses_f64,
    dag_has_cycle' = true,
    dag_depth' = MAX_DAG_DEPTH + 1,
    wc_scratch_bytes' = wc_scratch_bytes,
    emits_heap_sym' = false,
    emits_gambit_h' = false,
    uses_scmobj' = false,
    diff_mismatch' = diff_mismatch,
    steps' = steps + 1,
  }

  action rawMutExceedStaticArenaCap = all {
    phase == 1,
    phase' = 3,
    target_fpu' = target_fpu,
    uses_f64' = uses_f64,
    dag_has_cycle' = false,
    dag_depth' = 2,
    wc_scratch_bytes' = STATIC_ARENA_CAP + 64,
    emits_heap_sym' = false,
    emits_gambit_h' = false,
    uses_scmobj' = false,
    diff_mismatch' = diff_mismatch,
    steps' = steps + 1,
  }

  action rawMutAllowSoftDoubleOnF32Target = all {
    phase == 0,
    phase' = 3,
    target_fpu' = 0,
    uses_f64' = true,
    dag_has_cycle' = false,
    dag_depth' = 1,
    wc_scratch_bytes' = 64,
    emits_heap_sym' = false,
    emits_gambit_h' = false,
    uses_scmobj' = false,
    diff_mismatch' = diff_mismatch,
    steps' = steps + 1,
  }

  action rawMutAllowScmObjInBareTarget = all {
    phase == 2,
    phase' = 3,
    target_fpu' = target_fpu,
    uses_f64' = uses_f64,
    dag_has_cycle' = false,
    dag_depth' = dag_depth,
    wc_scratch_bytes' = wc_scratch_bytes,
    emits_heap_sym' = false,
    emits_gambit_h' = false,
    uses_scmobj' = true,
    diff_mismatch' = diff_mismatch,
    steps' = steps + 1,
  }

  action step = any {
    stepSelectTargetAndCheckFrontend,
    stepAnalyzeCallDagBounded,
    stepEmitStandaloneC99,
    stepDifferentialVerifyReset,
  }

  action stepMutEmitMallocSymbol = any { step, rawMutEmitMallocSymbol }
  action stepMutEmitGambitHeaderDep = any { step, rawMutEmitGambitHeaderDep }
  action stepMutAllowCycleInCallDag = any { step, rawMutAllowCycleInCallDag }
  action stepMutExceedStaticArenaCap = any { step, rawMutExceedStaticArenaCap }
  action stepMutAllowSoftDoubleOnF32Target = any { step, rawMutAllowSoftDoubleOnF32Target }
  action stepMutAllowScmObjInBareTarget = any { step, rawMutAllowScmObjInBareTarget }

  val inv_bare_metal_sound = all {
    not(emits_heap_sym),
    not(emits_gambit_h),
    not(dag_has_cycle),
    not(uses_scmobj),
    not(diff_mismatch),
    wc_scratch_bytes <= STATIC_ARENA_CAP,
    dag_depth <= MAX_DAG_DEPTH,
    (target_fpu == 0) implies not(uses_f64),
  }
}
