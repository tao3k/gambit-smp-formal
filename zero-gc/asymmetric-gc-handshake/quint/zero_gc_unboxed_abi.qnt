// -*- mode: quint; -*-
// Unboxed `(declare (zero-gc))` Calling Convention, Loop-Carried Unboxed Locals
// & Signature-Mangled Link Witness Protocol.
//
// Models:
//   1. Loop-carried & branch-carried unboxed C locals (`f32`/`f64`/`s32`/`u32`/`s64`/`u64`)
//      inside `(declare (zero-gc))` CFGs without `F64BOX` flushes across basic-block edges.
//   2. Direct native C entry points (`___ZGC_FN_<sym>__<sig>`) paired with signature-mangled
//      linker witnesses (`___ZGC_VERIFIED_<sym>__<sig>`) rejecting cross-module ABI drift.
//   3. Zero GC safepoint exposure while unboxed scalars reside in C registers/frames.
//   4. Unsigned-cast two's-complement wraparound eliminating C99 signed overflow UB.
//
// 6 Adversarial Mutants (all MUST violate `inv_unboxed_abi_sound`):
//   1. `stepMutDropSigMangle`
//   2. `stepMutFlushF64BoxAtLoopEdge`
//   3. `stepMutAllowGcSafepointInUnboxedFrame`
//   4. `stepMutAllowBignumS64Path`
//   5. `stepMutAllowUnboxedSignedUb`
//   6. `stepMutCallUnverifiedUnboxedExtern`

module zero_gc_unboxed_abi {
  // Phase: 0=idle, 1=callee_compiled, 2=caller_compiled, 3=linked, 4=executing_loop
  var phase: int
  // Callee signature tag: 1=f64_f64_to_f64, 2=f32_f32_to_f32, 3=s64_s64_to_s64
  var callee_sig: int
  // Caller expected signature tag: 1..3
  var caller_sig: int
  // Emitted witness signature tag (0=none, 1..3=mangled sig, 99=unmangled legacy)
  var witness_sig: int
  var unboxed_live: bool
  var loop_iters: int
  var box_alloc_fault: bool
  var abi_drift_fault: bool
  var safepoint_fault: bool
  var signed_ub_fault: bool
  var steps: int

  action init = all {
    phase' = 0,
    callee_sig' = 1,
    caller_sig' = 1,
    witness_sig' = 0,
    unboxed_live' = false,
    loop_iters' = 0,
    box_alloc_fault' = false,
    abi_drift_fault' = false,
    safepoint_fault' = false,
    signed_ub_fault' = false,
    steps' = 0,
  }

  action stepCompileCalleeMangled = {
    nondet s = oneOf(Set(1, 2, 3))
    all {
      phase == 0,
      phase' = 1,
      callee_sig' = s,
      caller_sig' = caller_sig,
      witness_sig' = s,
      unboxed_live' = false,
      loop_iters' = 0,
      box_alloc_fault' = box_alloc_fault,
      abi_drift_fault' = abi_drift_fault,
      safepoint_fault' = safepoint_fault,
      signed_ub_fault' = signed_ub_fault,
      steps' = steps + 1,
    }
  }

  action stepCompileCallerTyped = {
    nondet s = oneOf(Set(1, 2, 3))
    all {
      phase == 1,
      phase' = 2,
      callee_sig' = callee_sig,
      caller_sig' = s,
      witness_sig' = witness_sig,
      unboxed_live' = false,
      loop_iters' = 0,
      box_alloc_fault' = box_alloc_fault,
      abi_drift_fault' = abi_drift_fault,
      safepoint_fault' = safepoint_fault,
      signed_ub_fault' = signed_ub_fault,
      steps' = steps + 1,
    }
  }

  // Strict linker check: caller_sig must exactly equal mangled witness_sig
  action stepLinkSignatureStrict = {
    val ok = (witness_sig == caller_sig) and (witness_sig != 0)
    all {
      phase == 2,
      phase' = if (ok) 3 else 0,
      callee_sig' = callee_sig,
      caller_sig' = caller_sig,
      witness_sig' = witness_sig,
      unboxed_live' = ok,
      loop_iters' = 0,
      box_alloc_fault' = box_alloc_fault,
      abi_drift_fault' = abi_drift_fault,
      safepoint_fault' = safepoint_fault,
      signed_ub_fault' = signed_ub_fault,
      steps' = steps + 1,
    }
  }

  // Execute loop back-edge and unboxed direct C call (0 F64BOX, 0 safepoint, wrap-safe)
  action stepLoopIterClean = {
    val drift = (callee_sig != caller_sig)
    all {
      phase == 3,
      unboxed_live,
      loop_iters < 4,
      phase' = 3,
      callee_sig' = callee_sig,
      caller_sig' = caller_sig,
      witness_sig' = witness_sig,
      unboxed_live' = true,
      loop_iters' = loop_iters + 1,
      box_alloc_fault' = box_alloc_fault,
      abi_drift_fault' = (abi_drift_fault or drift),
      safepoint_fault' = safepoint_fault,
      signed_ub_fault' = signed_ub_fault,
      steps' = steps + 1,
    }
  }

  action stepExitLoopClean = all {
    phase == 3,
    phase' = 0,
    callee_sig' = callee_sig,
    caller_sig' = caller_sig,
    witness_sig' = 0,
    unboxed_live' = false,
    loop_iters' = 0,
    box_alloc_fault' = box_alloc_fault,
    abi_drift_fault' = abi_drift_fault,
    safepoint_fault' = safepoint_fault,
    signed_ub_fault' = signed_ub_fault,
    steps' = steps + 1,
  }

  // --- 6 Adversarial Mutants ---

  // Mutant 1: drop signature mangling from witness -> mismatched sig links & executes
  action rawMutDropSigMangle = all {
    phase == 2,
    callee_sig != caller_sig,
    phase' = 3,
    callee_sig' = callee_sig,
    caller_sig' = caller_sig,
    witness_sig' = 99,
    unboxed_live' = true,
    loop_iters' = 0,
    box_alloc_fault' = box_alloc_fault,
    abi_drift_fault' = true,
    safepoint_fault' = safepoint_fault,
    signed_ub_fault' = signed_ub_fault,
    steps' = steps + 1,
  }

  // Mutant 2: flush dirty FP cache with F64BOX at loop header back-edge
  action rawMutFlushF64BoxAtLoopEdge = all {
    phase == 3,
    unboxed_live,
    phase' = 3,
    callee_sig' = callee_sig,
    caller_sig' = caller_sig,
    witness_sig' = witness_sig,
    unboxed_live' = true,
    loop_iters' = loop_iters + 1,
    box_alloc_fault' = true,
    abi_drift_fault' = abi_drift_fault,
    safepoint_fault' = safepoint_fault,
    signed_ub_fault' = signed_ub_fault,
    steps' = steps + 1,
  }

  // Mutant 3: allow a GC safepoint while unboxed scalars live in C registers
  action rawMutAllowGcSafepointInUnboxedFrame = all {
    phase == 3,
    unboxed_live,
    phase' = 3,
    callee_sig' = callee_sig,
    caller_sig' = caller_sig,
    witness_sig' = witness_sig,
    unboxed_live' = true,
    loop_iters' = loop_iters,
    box_alloc_fault' = box_alloc_fault,
    abi_drift_fault' = abi_drift_fault,
    safepoint_fault' = true,
    signed_ub_fault' = signed_ub_fault,
    steps' = steps + 1,
  }

  // Mutant 4: allow boxed bignum path on s64/u64 scalar op inside zero-gc
  action rawMutAllowBignumS64Path = all {
    phase == 3,
    callee_sig == 3,
    phase' = 3,
    callee_sig' = callee_sig,
    caller_sig' = caller_sig,
    witness_sig' = witness_sig,
    unboxed_live' = true,
    loop_iters' = loop_iters,
    box_alloc_fault' = true,
    abi_drift_fault' = abi_drift_fault,
    safepoint_fault' = safepoint_fault,
    signed_ub_fault' = signed_ub_fault,
    steps' = steps + 1,
  }

  // Mutant 5: emit raw C99 signed overflow without unsigned wraparound cast
  action rawMutAllowUnboxedSignedUb = all {
    phase == 3,
    callee_sig == 3,
    phase' = 3,
    callee_sig' = callee_sig,
    caller_sig' = caller_sig,
    witness_sig' = witness_sig,
    unboxed_live' = true,
    loop_iters' = loop_iters,
    box_alloc_fault' = box_alloc_fault,
    abi_drift_fault' = abi_drift_fault,
    safepoint_fault' = safepoint_fault,
    signed_ub_fault' = true,
    steps' = steps + 1,
  }

  // Mutant 6: call unverified external symbol without mangled witness
  action rawMutCallUnverifiedUnboxedExtern = all {
    phase == 1,
    phase' = 3,
    callee_sig' = callee_sig,
    caller_sig' = caller_sig,
    witness_sig' = 0,
    unboxed_live' = true,
    loop_iters' = 0,
    box_alloc_fault' = true,
    abi_drift_fault' = true,
    safepoint_fault' = safepoint_fault,
    signed_ub_fault' = signed_ub_fault,
    steps' = steps + 1,
  }

  action step = any {
    stepCompileCalleeMangled,
    stepCompileCallerTyped,
    stepLinkSignatureStrict,
    stepLoopIterClean,
    stepExitLoopClean,
  }

  action stepMutDropSigMangle = any { step, rawMutDropSigMangle }
  action stepMutFlushF64BoxAtLoopEdge = any { step, rawMutFlushF64BoxAtLoopEdge }
  action stepMutAllowGcSafepointInUnboxedFrame = any { step, rawMutAllowGcSafepointInUnboxedFrame }
  action stepMutAllowBignumS64Path = any { step, rawMutAllowBignumS64Path }
  action stepMutAllowUnboxedSignedUb = any { step, rawMutAllowUnboxedSignedUb }
  action stepMutCallUnverifiedUnboxedExtern = any { step, rawMutCallUnverifiedUnboxedExtern }

  val inv_unboxed_abi_sound = all {
    not(box_alloc_fault),
    not(abi_drift_fault),
    not(safepoint_fault),
    not(signed_ub_fault),
    (phase == 3) implies (witness_sig == callee_sig and callee_sig == caller_sig),
  }
}
