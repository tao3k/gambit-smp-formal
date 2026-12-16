module aligned_byte_card_and_still_barrier {
  // Paper-Backed Formal Model for O(1) 1 MiB Self-Aligned Byte Card Table +
  // Inline ___STILL_MARK Dirty-Bit Elision + Cold-Path Mature-RHS Filter +
  // Pre-Store Yuasa SATB Deletion Barrier.
  //
  // Grounded in:
  //   - Hosking, Moss & Stefanovic (OOPSLA '92) & Holzle (OOPSLA '93): byte card marking
  //   - Blackburn & McKinley (OOPSLA '04, "Barriers: Friend or Foe?"): fast-path elision
  //   - Blackburn & McKinley (PLDI '08, Immix) & Zhao et al. (VEE '20, PLDI '22 LXR):
  //     aligned block metadata & single pre-store hook
  //   - Yuasa (JSS '90): pre-store SATB deletion barrier
  //
  // Bound directly to include/_gambit/memory_state.h.in (___GC_WRITE_BARRIER) and
  // lib/_mem/{write-barrier.inc, movable-sections.inc, generational-minor.inc}.

  pure val CARDS = 4 // abstract cards 0..3 inside a 1 MiB-aligned mature section

  type ObjGen = str // "IMM" | "YOUNG" | "MATURE" | "MATURE_STILL" | "YOUNG_STILL" | "PERM"
  type StillMark = str // "YOUNG_CLEAN" | "MATURE_CLEAN" | "MATURE_DIRTY"

  type State = {
    // Mature movable section slots: card c -> currently holds a young ref?
    cardHasYoungRef: int -> bool,
    cardByte: int -> bool,
    cardDirtyAny: bool,
    // Mature still container
    stillHasYoungRef: bool,
    stillMark: StillMark,
    stillDirtyAny: bool,
    // Concurrent SATB state
    satbActive: bool,
    satbSnapshotWhite: bool,   // a snapshotted white mature object referenced in slot 0
    satbCapturedInBuf: bool,
    // Quantitative / quality flags
    falseDirtyMatureWrite: bool,
    missedYoungOnMinor: bool,
    missedSatbWhite: bool,
    ops: int
  }

  var s: State

  action init = {
    s' = {
      cardHasYoungRef: Map(0 -> false, 1 -> false, 2 -> false, 3 -> false),
      cardByte: Map(0 -> false, 1 -> false, 2 -> false, 3 -> false),
      cardDirtyAny: false,
      stillHasYoungRef: false,
      stillMark: "MATURE_CLEAN",
      stillDirtyAny: false,
      satbActive: false,
      satbSnapshotWhite: true,
      satbCapturedInBuf: false,
      falseDirtyMatureWrite: false,
      missedYoungOnMinor: false,
      missedSatbWhite: false,
      ops: 0
    }
  }

  // Toggle SATB concurrent marking on (mirrors major_initial_mark_begin)
  action startSatb = all {
    not(s.satbActive),
    s.ops < 16,
    s' = {
      ...s,
      satbActive: true,
      satbSnapshotWhite: true,
      satbCapturedInBuf: false,
      ops: s.ops + 1
    }
  }

  // Safe store into a mature movable card `c` with RHS generation `rhs`
  // Mirrors exact inline ___GC_WRITE_BARRIER in include/_gambit/memory_state.h.in:
  //   1. Pre-store SATB hook reads old value BEFORE overwriting slot
  //   2. Aligned mask/shift locates card_bytes[c] in O(1)
  //   3. If card_bytes[c] == 0, cold-path RHS check filters out MATURE/PERM (no false dirty!)
  //   4. If rhs is YOUNG/YOUNG_STILL, store_release card_bytes[c] = 1 and card_dirty_any = 1
  action safeStoreMatureCard(c: int, rhs: ObjGen): bool = {
    val isAllocRhs = rhs != "IMM"
    val isYoungRhs = (rhs == "YOUNG") or (rhs == "YOUNG_STILL")
    val preSatbCaptured =
      if (s.satbActive and c == 0 and s.satbSnapshotWhite) true
      else s.satbCapturedInBuf
    val alreadyDirty = s.cardByte.get(c)
    val shouldMark = isAllocRhs and not(alreadyDirty) and isYoungRhs
    val nextCardByte = if (shouldMark) s.cardByte.set(c, true) else s.cardByte
    val nextDirtyAny = if (shouldMark) true else s.cardDirtyAny
    val nextHasYoung = s.cardHasYoungRef.set(c, isYoungRhs or s.cardHasYoungRef.get(c))
    val nextWhite = if (c == 0) false else s.satbSnapshotWhite
    all {
      Set(0, 1, 2, 3).contains(c),
      Set("IMM", "YOUNG", "MATURE", "PERM").contains(rhs),
      s.ops < 16,
      s' = {
        ...s,
        cardHasYoungRef: nextHasYoung,
        cardByte: nextCardByte,
        cardDirtyAny: nextDirtyAny,
        satbSnapshotWhite: nextWhite,
        satbCapturedInBuf: preSatbCaptured,
        ops: s.ops + 1
      }
    }
  }

  // Safe store into a mature ___STILL container with inline ___STILL_MARK dirty-bit elision:
  //   1. Pre-store SATB hook if satbActive
  //   2. Inline check: (base[___STILL_MARK] & 3) == ___STILL_MATURE_CLEAN
  //      - If already MATURE_DIRTY: zero call, already tracked!
  //      - If MATURE_CLEAN and rhs is YOUNG: CAS to MATURE_DIRTY + still_dirty_any = 1!
  //      - If MATURE_CLEAN and rhs is MATURE/PERM/IMM: skip (no false dirty!)
  action safeStoreMatureStill(rhs: ObjGen): bool = {
    val isYoungRhs = (rhs == "YOUNG") or (rhs == "YOUNG_STILL")
    val preSatbCaptured =
      if (s.satbActive and s.satbSnapshotWhite) true
      else s.satbCapturedInBuf
    val needSlow = (s.stillMark == "MATURE_CLEAN") and isYoungRhs
    val nextStillMark = if (needSlow) "MATURE_DIRTY" else s.stillMark
    val nextStillDirtyAny = if (needSlow) true else s.stillDirtyAny
    all {
      Set("IMM", "YOUNG", "MATURE", "PERM").contains(rhs),
      s.ops < 16,
      s' = {
        ...s,
        stillHasYoungRef: isYoungRhs or s.stillHasYoungRef,
        stillMark: nextStillMark,
        stillDirtyAny: nextStillDirtyAny,
        satbCapturedInBuf: preSatbCaptured,
        ops: s.ops + 1
      }
    }
  }

  // STW Minor GC: scans dirty cards (gated by cardDirtyAny) and dirty stills (gated by stillDirtyAny),
  // promotes all scanned young refs, and clears dirty flags.
  action minorGcScanAndClear = {
    val cardMiss = Set(0, 1, 2, 3).exists(c =>
      s.cardHasYoungRef.get(c) and not(s.cardDirtyAny and s.cardByte.get(c))
    )
    val stillMiss =
      s.stillHasYoungRef and not(s.stillDirtyAny and s.stillMark == "MATURE_DIRTY")
    all {
      s.ops < 16,
      s' = {
        ...s,
        cardHasYoungRef: Map(0 -> false, 1 -> false, 2 -> false, 3 -> false),
        cardByte: Map(0 -> false, 1 -> false, 2 -> false, 3 -> false),
        cardDirtyAny: false,
        stillHasYoungRef: false,
        stillMark: "MATURE_CLEAN",
        stillDirtyAny: false,
        missedYoungOnMinor: s.missedYoungOnMinor or cardMiss or stillMiss,
        ops: s.ops + 1
      }
    }
  }

  // STW SATB Remark: verifies overwritten white mature object was captured before overwrite
  action finishSatbRemark = {
    val satbMiss = s.satbActive and not(s.satbSnapshotWhite) and not(s.satbCapturedInBuf)
    all {
      s.satbActive,
      s.ops < 16,
      s' = {
        ...s,
        satbActive: false,
        satbSnapshotWhite: true,
        satbCapturedInBuf: false,
        missedSatbWhite: s.missedSatbWhite or satbMiss,
        ops: s.ops + 1
      }
    }
  }

  action stepSafe = any {
    startSatb,
    nondet c = oneOf(Set(0, 1, 2, 3))
    nondet rhs = oneOf(Set("IMM", "YOUNG", "MATURE", "PERM"))
    safeStoreMatureCard(c, rhs),
    nondet rhs = oneOf(Set("IMM", "YOUNG", "MATURE", "PERM"))
    safeStoreMatureStill(rhs),
    minorGcScanAndClear,
    finishSatbRemark
  }

  // === MUTANT 1: Sets card_bytes[c] = 1 but forgets sec->card_dirty_any = 1 ===
  action mutSkipCardDirtyAny = all {
    not(s.cardDirtyAny),
    s.ops < 16,
    s' = {
      ...s,
      cardHasYoungRef: s.cardHasYoungRef.set(1, true),
      cardByte: s.cardByte.set(1, true),
      // BUG: cardDirtyAny remains false -> Minor GC skips the entire section!
      ops: s.ops + 1
    }
  }
  action stepMutSkipCardDirtyAny = any { mutSkipCardDirtyAny, stepSafe }

  // === MUTANT 2: Inline ___STILL elision erroneously skips MATURE_CLEAN check ===
  action mutSkipStillCleanCheck = all {
    s.stillMark == "MATURE_CLEAN",
    s.ops < 16,
    s' = {
      ...s,
      stillHasYoungRef: true,
      // BUG: failed to transition MATURE_CLEAN -> MATURE_DIRTY!
      ops: s.ops + 1
    }
  }
  action stepMutSkipStillCleanCheck = any { mutSkipStillCleanCheck, stepSafe }

  // === MUTANT 3: Wrong alignment mask / off-by-one card index (dirties card c+1 instead of c) ===
  action mutWrongAlignCardIndex = all {
    not(s.cardByte.get(2)),
    s.ops < 16,
    s' = {
      ...s,
      cardHasYoungRef: s.cardHasYoungRef.set(2, true),
      cardByte: s.cardByte.set(3, true), // BUG: off-by-one card index due to unaligned base!
      cardDirtyAny: true,
      ops: s.ops + 1
    }
  }
  action stepMutWrongAlignCardIndex = any { mutWrongAlignCardIndex, stepSafe }

  // === MUTANT 4: Post-store SATB bug (reads slot AFTER overwriting old white ref) ===
  action mutPostStoreSatbOrder = all {
    s.satbActive,
    s.satbSnapshotWhite,
    not(s.satbCapturedInBuf),
    s.ops < 16,
    s' = {
      ...s,
      satbSnapshotWhite: false,
      // BUG: slot overwritten before SATB load -> white ref lost!
      satbCapturedInBuf: false,
      ops: s.ops + 1
    }
  }
  action stepMutPostStoreSatbOrder = any { mutPostStoreSatbOrder, stepSafe }

  // === MUTANT 5: Cold-path skips RHS generation filter (dirties clean card on MATURE -> MATURE store) ===
  action mutBlindDirtyOnMatureRhs = all {
    not(s.cardByte.get(0)),
    s.ops < 16,
    s' = {
      ...s,
      cardByte: s.cardByte.set(0, true),
      cardDirtyAny: true,
      falseDirtyMatureWrite: true,
      ops: s.ops + 1
    }
  }
  action stepMutBlindDirtyOnMatureRhs = any { mutBlindDirtyOnMatureRhs, stepSafe }

  // === INVARIANTS ===
  val invGenerationalCardSound: bool =
    not(s.missedYoungOnMinor) and
    Set(0, 1, 2, 3).forall(c => s.cardHasYoungRef.get(c) implies (s.cardDirtyAny and s.cardByte.get(c)))

  val invStillDirtySound: bool =
    not(s.missedYoungOnMinor) and
    (s.stillHasYoungRef implies (s.stillDirtyAny and s.stillMark == "MATURE_DIRTY"))

  val invSatbPreStoreSound: bool =
    not(s.missedSatbWhite) and
    ((s.satbActive and not(s.satbSnapshotWhite)) implies s.satbCapturedInBuf)

  val invNoFalseDirtyOnMatureToMature: bool =
    not(s.falseDirtyMatureWrite)

  val invAll: bool = and {
    invGenerationalCardSound,
    invStillDirtySound,
    invSatbPreStoreSound,
    invNoFalseDirtyOnMatureToMature
  }

  action step = stepSafe
}
