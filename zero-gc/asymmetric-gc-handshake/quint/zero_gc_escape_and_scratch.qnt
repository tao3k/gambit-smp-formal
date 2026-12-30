// -*- mode: quint; -*-
// Static Escape Analysis, SROA Stack Lowering & Lexical Watermark Scratch-Frame
// Region Soundness for `(declare (zero-gc))`.
//
// Models Tofte-Talpin lexical region lifetimes inside a Zero-GC enclave:
//   - SROA lowers non-escaping small aggregates directly onto stack/registers (0 arena bytes).
//   - Lexical `with-zero-gc-frame` saves `scratch_hp` into frame watermark stack and restores
//     it in O(1) at frame/loop-iteration exit.
//   - Static escape check forbids returning a region-d pointer to depth < d or storing it
//     into any container at depth < d.
//   - Compile-time WC-Scratch ceiling strictly bounds peak arena occupancy (`scratch_hp <= cap`).
//
// 6 Adversarial Mutants (all MUST violate `inv_escape_and_scratch_sound`):
//   1. `stepMutReturnScratchPtr`
//   2. `stepMutStoreScratchIntoOuter`
//   3. `stepMutSkipWatermarkReset`
//   4. `stepMutSkipBoundsCheck`
//   5. `stepMutUnboundedRecursionScratch`
//   6. `stepMutAliasSroaEscape`

module zero_gc_escape_and_scratch {
  pure val ARENA_CAP = 16
  pure val MAX_DEPTH = 3

  // Lexical nesting depth (0 = outer/global, 1..MAX_DEPTH = scratch frames)
  var depth: int
  var scratch_hp: int
  var wm1: int
  var wm2: int
  var wm3: int
  // Maximum region depth of any live reference stored in outer/global memory (must be 0)
  var outer_ref_depth: int
  // Region depth of returned value (must be <= caller depth after pop)
  var ret_ref_depth: int
  var overflow_fault: bool
  var leak_fault: bool
  var uaf_fault: bool
  var loop_ticks: int
  var steps: int

  action init = all {
    depth' = 0,
    scratch_hp' = 0,
    wm1' = 0,
    wm2' = 0,
    wm3' = 0,
    outer_ref_depth' = 0,
    ret_ref_depth' = 0,
    overflow_fault' = false,
    leak_fault' = false,
    uaf_fault' = false,
    loop_ticks' = 0,
    steps' = 0,
  }

  action stepEnterFrame = all {
    depth < MAX_DEPTH,
    depth' = depth + 1,
    scratch_hp' = scratch_hp,
    wm1' = if (depth == 0) scratch_hp else wm1,
    wm2' = if (depth == 1) scratch_hp else wm2,
    wm3' = if (depth == 2) scratch_hp else wm3,
    outer_ref_depth' = outer_ref_depth,
    ret_ref_depth' = 0,
    overflow_fault' = overflow_fault,
    leak_fault' = leak_fault,
    uaf_fault' = uaf_fault,
    loop_ticks' = loop_ticks,
    steps' = steps + 1,
  }

  // Non-escaping small aggregate lowered via SROA: 0 arena bytes consumed
  action stepSroaStackAlloc = all {
    depth > 0,
    depth' = depth,
    scratch_hp' = scratch_hp,
    wm1' = wm1,
    wm2' = wm2,
    wm3' = wm3,
    outer_ref_depth' = outer_ref_depth,
    ret_ref_depth' = ret_ref_depth,
    overflow_fault' = overflow_fault,
    leak_fault' = leak_fault,
    uaf_fault' = uaf_fault,
    loop_ticks' = loop_ticks,
    steps' = steps + 1,
  }

  // Bounded scratch allocation inside active lexical frame
  action stepScratchAllocBounded = {
    nondet sz = oneOf(Set(2, 4))
    all {
      depth > 0,
      scratch_hp + sz <= ARENA_CAP,
      depth' = depth,
      scratch_hp' = scratch_hp + sz,
      wm1' = wm1,
      wm2' = wm2,
      wm3' = wm3,
      outer_ref_depth' = outer_ref_depth,
      ret_ref_depth' = ret_ref_depth,
      overflow_fault' = overflow_fault,
      leak_fault' = leak_fault,
      uaf_fault' = uaf_fault,
      loop_ticks' = loop_ticks,
      steps' = steps + 1,
    }
  }

  // Exit lexical frame: restore saved watermark in O(1), return only depth <= depth-1
  action stepExitFrameClean = {
    val prev_wm = if (depth == 1) wm1 else if (depth == 2) wm2 else wm3
    val next_d = depth - 1
    all {
      depth > 0,
      ret_ref_depth <= next_d,
      outer_ref_depth <= next_d,
      depth' = next_d,
      scratch_hp' = prev_wm,
      wm1' = wm1,
      wm2' = wm2,
      wm3' = wm3,
      outer_ref_depth' = outer_ref_depth,
      ret_ref_depth' = 0,
      overflow_fault' = overflow_fault,
      leak_fault' = leak_fault,
      uaf_fault' = uaf_fault,
      loop_ticks' = if (next_d == 0) loop_ticks + 1 else loop_ticks,
      steps' = steps + 1,
    }
  }

  // --- 6 Adversarial Mutants ---

  // Mutant 1: return a scratch pointer allocated in frame `depth` to caller `depth - 1`
  action rawMutReturnScratchPtr = {
    val prev_wm = if (depth == 1) wm1 else if (depth == 2) wm2 else wm3
    all {
      depth > 0,
      scratch_hp > prev_wm,
      depth' = depth - 1,
      scratch_hp' = prev_wm,
      wm1' = wm1,
      wm2' = wm2,
      wm3' = wm3,
      outer_ref_depth' = outer_ref_depth,
      ret_ref_depth' = depth,
      overflow_fault' = overflow_fault,
      leak_fault' = leak_fault,
      uaf_fault' = true,
      loop_ticks' = loop_ticks,
      steps' = steps + 1,
    }
  }

  // Mutant 2: store scratch pointer from depth > 0 into outer/global container (depth 0)
  action rawMutStoreScratchIntoOuter = all {
    depth > 0,
    scratch_hp > 0,
    depth' = depth,
    scratch_hp' = scratch_hp,
    wm1' = wm1,
    wm2' = wm2,
    wm3' = wm3,
    outer_ref_depth' = depth,
    ret_ref_depth' = ret_ref_depth,
    overflow_fault' = overflow_fault,
    leak_fault' = leak_fault,
    uaf_fault' = true,
    loop_ticks' = loop_ticks,
    steps' = steps + 1,
  }

  // Mutant 3: exit lexical frame without resetting scratch_hp -> arena leaks across ticks
  action rawMutSkipWatermarkReset = all {
    depth == 1,
    scratch_hp > wm1,
    depth' = 0,
    scratch_hp' = scratch_hp,
    wm1' = wm1,
    wm2' = wm2,
    wm3' = wm3,
    outer_ref_depth' = outer_ref_depth,
    ret_ref_depth' = 0,
    overflow_fault' = overflow_fault,
    leak_fault' = true,
    uaf_fault' = uaf_fault,
    loop_ticks' = loop_ticks + 1,
    steps' = steps + 1,
  }

  // Mutant 4: omit compile-time/runtime scratch bounds check -> overflow past ARENA_CAP
  action rawMutSkipBoundsCheck = all {
    depth > 0,
    scratch_hp + 8 > ARENA_CAP,
    depth' = depth,
    scratch_hp' = scratch_hp + 8,
    wm1' = wm1,
    wm2' = wm2,
    wm3' = wm3,
    outer_ref_depth' = outer_ref_depth,
    ret_ref_depth' = ret_ref_depth,
    overflow_fault' = true,
    leak_fault' = leak_fault,
    uaf_fault' = uaf_fault,
    loop_ticks' = loop_ticks,
    steps' = steps + 1,
  }

  // Mutant 5: allow unbounded recursion nesting past MAX_DEPTH static WC-Scratch ceiling
  action rawMutUnboundedRecursionScratch = all {
    depth == MAX_DEPTH,
    depth' = depth + 1,
    scratch_hp' = ARENA_CAP + 4,
    wm1' = wm1,
    wm2' = wm2,
    wm3' = wm3,
    outer_ref_depth' = outer_ref_depth,
    ret_ref_depth' = ret_ref_depth,
    overflow_fault' = true,
    leak_fault' = leak_fault,
    uaf_fault' = uaf_fault,
    loop_ticks' = loop_ticks,
    steps' = steps + 1,
  }

  // Mutant 6: escape an aliased SROA stack aggregate pointer into caller
  action rawMutAliasSroaEscape = all {
    depth > 0,
    depth' = depth - 1,
    scratch_hp' = if (depth == 1) wm1 else if (depth == 2) wm2 else wm3,
    wm1' = wm1,
    wm2' = wm2,
    wm3' = wm3,
    outer_ref_depth' = outer_ref_depth,
    ret_ref_depth' = depth,
    overflow_fault' = overflow_fault,
    leak_fault' = leak_fault,
    uaf_fault' = true,
    loop_ticks' = loop_ticks,
    steps' = steps + 1,
  }

  action step = any {
    stepEnterFrame,
    stepSroaStackAlloc,
    stepScratchAllocBounded,
    stepExitFrameClean,
  }

  action stepMutReturnScratchPtr = any { step, rawMutReturnScratchPtr }
  action stepMutStoreScratchIntoOuter = any { step, rawMutStoreScratchIntoOuter }
  action stepMutSkipWatermarkReset = any { step, rawMutSkipWatermarkReset }
  action stepMutSkipBoundsCheck = any { step, rawMutSkipBoundsCheck }
  action stepMutUnboundedRecursionScratch = any { step, rawMutUnboundedRecursionScratch }
  action stepMutAliasSroaEscape = any { step, rawMutAliasSroaEscape }

  val inv_escape_and_scratch_sound = all {
    not(overflow_fault),
    not(leak_fault),
    not(uaf_fault),
    depth >= 0 and depth <= MAX_DEPTH,
    scratch_hp >= 0 and scratch_hp <= ARENA_CAP,
    outer_ref_depth <= depth,
    ret_ref_depth <= depth,
    (depth == 0) implies (scratch_hp == 0),
  }
}
