// Compile-Time Static Zero-GC Allocation Verifier Protocol Specification.
//
// Models the two-pass static `(declare (zero-gc))` compiler verifier
// (`gsc/_gvm/zero-gc-check.scm` + `gsc/_t-c-2/gvm-proc-header.scm`) paired
// with runtime execution inside a STW-decoupled shadow enclave under
// concurrent background GC storms:
//   - Compiler Pass 1 (GVM CFG Audit): inspects ALL basic blocks (both hot
//     and cold/error branches) for `label-entry` `rest`/`keys`, `close`
//     (closure allocation), non-allowlisted `apply` primitives, non-zero-gc
//     callees / indirect calls / opaque C lambdas, and blocking FD I/O.
//   - Compiler Pass 2 (Backend Heap-Reservation Audit): inspects
//     `targ-proc-zero-gc-allocated?` to reject escaping boxed flonums (`F64BOX`)
//     and any hidden `targ-heap-reserve` (`space > 0`) while allowing unboxed
//     register-local flonum math with zero false positives.
//   - Runtime Execution + Background GC Storm: runs hot or cold branches of
//     compiled procedures inside an enclave while background cores trigger
//     concurrent STW collections, proving `heapAllocBytes == 0`,
//     `enclaveBlocked == false`, and `enclaveStallMs == 0`.

module zero_gc_static_alloc_check {
  // Phases
  pure val PH_SELECT: int = 0
  pure val PH_GVM_HOT: int = 1
  pure val PH_GVM_COLD: int = 2
  pure val PH_BACKEND_HEAP: int = 3
  pure val PH_COMPILED_OK: int = 4
  pure val PH_REJECTED: int = 5
  pure val PH_EXECUTED: int = 6

  // Candidate procedure shapes compiled under `(declare (zero-gc))`
  pure val KIND_CLEAN_UNBOXED: int = 0
  pure val KIND_COLD_BRANCH_CONS: int = 1
  pure val KIND_ESCAPING_BOXED_FLO: int = 2
  pure val KIND_CLOSURE_CLOSE: int = 3
  pure val KIND_REST_KEY_ARGS: int = 4
  pure val KIND_UNVERIFIED_CALLEE: int = 5
  pure val KIND_BLOCKING_FD_IO: int = 6

  var phase: int
  var procKind: int
  var inEnclave: bool
  var bgGcCycles: int
  var ranColdBranch: bool
  var heapAllocBytes: int
  var enclaveBlocked: bool
  var enclaveStallMs: int

  action init = all {
    phase' = PH_SELECT,
    procKind' = KIND_CLEAN_UNBOXED,
    inEnclave' = true,
    bgGcCycles' = 0,
    ranColdBranch' = false,
    heapAllocBytes' = 0,
    enclaveBlocked' = false,
    enclaveStallMs' = 0,
  }

  action selectProc(k: int): bool = all {
    phase == PH_SELECT,
    phase' = PH_GVM_HOT,
    procKind' = k,
    inEnclave' = true,
    bgGcCycles' = bgGcCycles,
    ranColdBranch' = false,
    heapAllocBytes' = 0,
    enclaveBlocked' = false,
    enclaveStallMs' = 0,
  }

  // Pass 1a: GVM hot-block audit
  action passGvmHot(allowClose: bool, allowRestKey: bool,
                    allowCallee: bool, allowBlkIo: bool,
                    skipCold: bool): bool = {
    val rejectHot =
      ((procKind == KIND_CLOSURE_CLOSE) and not(allowClose)) or
      ((procKind == KIND_REST_KEY_ARGS) and not(allowRestKey)) or
      ((procKind == KIND_UNVERIFIED_CALLEE) and not(allowCallee)) or
      ((procKind == KIND_BLOCKING_FD_IO) and not(allowBlkIo))
    all {
      phase == PH_GVM_HOT,
      phase' = (if (rejectHot) PH_REJECTED else (if (skipCold) PH_BACKEND_HEAP else PH_GVM_COLD)),
      procKind' = procKind,
      inEnclave' = inEnclave,
      bgGcCycles' = bgGcCycles,
      ranColdBranch' = ranColdBranch,
      heapAllocBytes' = heapAllocBytes,
      enclaveBlocked' = enclaveBlocked,
      enclaveStallMs' = enclaveStallMs,
    }
  }

  // Pass 1b: GVM cold/error-branch audit
  action passGvmCold: bool = all {
    phase == PH_GVM_COLD,
    phase' = (if (procKind == KIND_COLD_BRANCH_CONS) PH_REJECTED else PH_BACKEND_HEAP),
    procKind' = procKind,
    inEnclave' = inEnclave,
    bgGcCycles' = bgGcCycles,
    ranColdBranch' = ranColdBranch,
    heapAllocBytes' = heapAllocBytes,
    enclaveBlocked' = enclaveBlocked,
    enclaveStallMs' = enclaveStallMs,
  }

  // Pass 2: Backend exact heap-reservation audit (`targ-proc-zero-gc-allocated?`)
  action passBackendHeap(skipStageB: bool): bool = {
    val rejectBackend = not(skipStageB) and (procKind == KIND_ESCAPING_BOXED_FLO)
    all {
      phase == PH_BACKEND_HEAP,
      phase' = (if (rejectBackend) PH_REJECTED else PH_COMPILED_OK),
      procKind' = procKind,
      inEnclave' = inEnclave,
      bgGcCycles' = bgGcCycles,
      ranColdBranch' = ranColdBranch,
      heapAllocBytes' = heapAllocBytes,
      enclaveBlocked' = enclaveBlocked,
      enclaveStallMs' = enclaveStallMs,
    }
  }

  // Concurrent background core triggers STW GC while enclave core runs
  action bgGcStormStep: bool = all {
    bgGcCycles < 16,
    phase' = phase,
    procKind' = procKind,
    inEnclave' = inEnclave,
    bgGcCycles' = bgGcCycles + 1,
    ranColdBranch' = ranColdBranch,
    heapAllocBytes' = heapAllocBytes,
    enclaveBlocked' = enclaveBlocked,
    // Shadow enclave is cooperatively parked and decoupled from STW barriers
    enclaveStallMs' = (if (inEnclave) enclaveStallMs else enclaveStallMs + 50),
  }

  // Execute compiled procedure (either hot path or rarely-taken cold branch)
  action runCompiled(takeCold: bool): bool = {
    val allocNow =
      if (procKind == KIND_CLEAN_UNBOXED) 0
      else (if (procKind == KIND_COLD_BRANCH_CONS) (if (takeCold) 24 else 0)
      else (if (procKind == KIND_ESCAPING_BOXED_FLO) 16
      else (if (procKind == KIND_CLOSURE_CLOSE) 32
      else (if (procKind == KIND_REST_KEY_ARGS) 24
      else (if (procKind == KIND_UNVERIFIED_CALLEE) 48 else 0)))))
    val blockNow = (procKind == KIND_BLOCKING_FD_IO)
    all {
      phase == PH_COMPILED_OK,
      phase' = PH_EXECUTED,
      procKind' = procKind,
      inEnclave' = inEnclave,
      bgGcCycles' = bgGcCycles,
      ranColdBranch' = takeCold,
      heapAllocBytes' = heapAllocBytes + allocNow,
      enclaveBlocked' = (enclaveBlocked or blockNow),
      enclaveStallMs' = enclaveStallMs,
    }
  }

  // Reset to compile another procedure
  action resetCycle: bool = all {
    (phase == PH_REJECTED) or (phase == PH_EXECUTED),
    phase' = PH_SELECT,
    procKind' = KIND_CLEAN_UNBOXED,
    inEnclave' = true,
    bgGcCycles' = bgGcCycles,
    ranColdBranch' = false,
    heapAllocBytes' = heapAllocBytes,
    enclaveBlocked' = enclaveBlocked,
    enclaveStallMs' = enclaveStallMs,
  }

  action stepWithFlags(skipCold: bool, skipB: bool, allowClose: bool,
                       allowRestKey: bool, allowCallee: bool, allowBlkIo: bool): bool = any {
    nondet k = oneOf(Set(0, 1, 2, 3, 4, 5, 6))
    selectProc(k),
    passGvmHot(allowClose, allowRestKey, allowCallee, allowBlkIo, skipCold),
    passGvmCold,
    passBackendHeap(skipB),
    bgGcStormStep,
    runCompiled(false),
    runCompiled(true),
    resetCycle,
  }

  // Positive protocol step
  action step = stepWithFlags(false, false, false, false, false, false)

  // 6 Adversarial Negative Mutants
  action stepMutSkipColdBlock = stepWithFlags(true, false, false, false, false, false)
  action stepMutSkipStageBBoxedFloat = stepWithFlags(false, true, false, false, false, false)
  action stepMutAllowClosureClose = stepWithFlags(false, false, true, false, false, false)
  action stepMutAllowRestKeyArgs = stepWithFlags(false, false, false, true, false, false)
  action stepMutAllowUnverifiedCallee = stepWithFlags(false, false, false, false, true, false)
  action stepMutAllowBlockingFdIo = stepWithFlags(false, false, false, false, false, true)

  val InvZeroHeapAlloc = heapAllocBytes == 0
  val InvNoEnclaveBlock = not(enclaveBlocked)
  val InvZeroEnclaveStall = enclaveStallMs == 0
  val InvAll = InvZeroHeapAlloc and InvNoEnclaveBlock and InvZeroEnclaveStall
}
