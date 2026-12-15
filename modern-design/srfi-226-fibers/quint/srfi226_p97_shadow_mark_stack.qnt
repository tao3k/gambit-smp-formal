// Program P97 (Stage M145 / Phase C198):
// Unbounded-State Parametric Quint Model for the SRFI-226 Two-Tier Mutable
// Shadow Mark-Slot Stack (`mark_slots`, `mark_sp`, `mark_tail`), with
// Mount-Boundary Eager Blackening (SATB), Suspend-Dirtying (Minor GC),
// Half-Window Hysteresis Spill, Invariant I-STOP (Freeze-on-Prompt-Push),
// O(1) Tail-Call Replacement, and 4 Red-Team Mutant Modules.

module srfi226_p97_shadow_mark_stack {
  pure val CAP: int = 4
  pure val HALF: int = 2
  pure val KEYS: Set[int] = Set(1, 2, 3)
  pure val VALS: Set[int] = Set(10, 20, 30)

  type Frame = { key: int, mv: int, extra: int -> int }

  pure def emptyExtra: int -> int = Map()

  pure def frameLookup(f: Frame, k: int): int =
    if (k == f.key) f.mv
    else if (f.extra.keys().contains(k)) f.extra.get(k)
    else 0

  pure def frameReplace(f: Frame, k: int, v: int): Frame =
    if (k == f.key) { key: f.key, mv: v, extra: f.extra }
    else { key: f.key, mv: f.mv, extra: f.extra.put(k, v) }

  pure val EMPTY_FRAME: Frame = { key: 0, mv: 0, extra: Map() }

  // Runtime state variables (unbounded markTail, unbounded promptStops, unbounded gcEpoch)
  var win: List[Frame]          // fixed length CAP, active prefix [0 .. markSp - 1]
  var markSp: int               // 0 .. CAP
  var markTail: List[Frame]     // unbounded immutable heap list (head = newest frozen)
  var promptStops: List[int]    // saved markTail lengths for active prompts
  var winSp: int                // prompt shadow window depth (may be 0 while markSp > 0!)
  var mounted: bool
  var satbActive: bool
  var gcEpoch: int
  var shadedEpoch: int
  var whiteInWin: bool
  var markSlotsMature: bool
  var hasYoungInWin: bool
  var markSlotsDirty: bool
  var satbViolation: bool
  var minorGcLoss: bool

  // Ghost canonical unbounded immutable mark list for exact bisimulation
  var ghostMarks: List[Frame]

  pure def listLookupUntil(xs: List[Frame], stopLen: int, k: int): int =
    xs.foldl({ rem: xs.length(), ans: 0 }, (acc, f) =>
      if (acc.ans != 0 or acc.rem <= stopLen)
        { rem: acc.rem - 1, ans: acc.ans }
      else
        { rem: acc.rem - 1, ans: frameLookup(f, k) }
    ).ans

  pure val WIN_IDXS: List[int] = [0, 1, 2, 3]

  pure def winLookup(w: List[Frame], sp: int, k: int): int =
    WIN_IDXS.foldl(0, (acc, idx) =>
      val revIdx = (CAP - 1) - idx
      if (acc != 0 or revIdx >= sp) acc
      else frameLookup(w[revIdx], k)
    )

  pure def twoTierLookup(w: List[Frame], sp: int, mtail: List[Frame], stopLen: int, k: int): int =
    val hit = winLookup(w, sp, k)
    if (hit != 0) hit else listLookupUntil(mtail, stopLen, k)

  pure def absMarksOf(w: List[Frame], sp: int, mtail: List[Frame]): List[Frame] =
    WIN_IDXS.foldl(mtail, (acc, i) =>
      if (i < sp) [w[i]].concat(acc) else acc
    )

  pure def clearAllWin: List[Frame] =
    [EMPTY_FRAME, EMPTY_FRAME, EMPTY_FRAME, EMPTY_FRAME]

  action init = all {
    win' = clearAllWin,
    markSp' = 0,
    markTail' = [],
    promptStops' = [],
    winSp' = 0,
    mounted' = true,
    satbActive' = false,
    gcEpoch' = 0,
    shadedEpoch' = 0,
    whiteInWin' = false,
    markSlotsMature' = false,
    hasYoungInWin' = false,
    markSlotsDirty' = false,
    satbViolation' = false,
    minorGcLoss' = false,
    ghostMarks' = [],
  }

  // 1. Barrier-free push onto mark_slots (0 B, 0 write barriers)
  action pushFast(k: int, v: int, isYoung: bool): bool = all {
    mounted,
    markSp < CAP,
    val fr = { key: k, mv: v, extra: emptyExtra }
    all {
      win' = win.replaceAt(markSp, fr),
      markSp' = markSp + 1,
      markTail' = markTail,
      promptStops' = promptStops,
      winSp' = winSp,
      mounted' = mounted,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,
      whiteInWin' = whiteInWin,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = (hasYoungInWin or isYoung),
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = satbViolation,
      minorGcLoss' = minorGcLoss,
      ghostMarks' = [fr].concat(ghostMarks),
    }
  }

  // 2. Half-Window Hysteresis spill (CAP -> CAP - HALF)
  action spillHalf: bool = all {
    mounted,
    markSp == CAP,
    val newTail = [win[1], win[0]].concat(markTail)
    all {
      win' = [win[2], win[3], EMPTY_FRAME, EMPTY_FRAME],
      markSp' = CAP - HALF,
      markTail' = newTail,
      promptStops' = promptStops,
      winSp' = winSp,
      mounted' = mounted,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,
      whiteInWin' = whiteInWin,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = hasYoungInWin,
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = satbViolation,
      minorGcLoss' = minorGcLoss,
      ghostMarks' = ghostMarks,
    }
  }

  // 3. O(1) barrier-free in-place tail-call replacement on mark_slots[markSp - 1]
  action tailReplaceWin(k: int, v: int, isYoung: bool): bool = all {
    mounted,
    markSp > 0,
    val topIdx = markSp - 1
    val updated = frameReplace(win[topIdx], k, v)
    all {
      win' = win.replaceAt(topIdx, updated),
      markSp' = markSp,
      markTail' = markTail,
      promptStops' = promptStops,
      winSp' = winSp,
      mounted' = mounted,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,
      whiteInWin' = whiteInWin,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = (hasYoungInWin or isYoung),
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = (satbViolation or (satbActive and whiteInWin)),
      minorGcLoss' = minorGcLoss,
      ghostMarks' = [updated].concat(ghostMarks.tail()),
    }
  }

  // 4. Immutable tail-call replacement on markTail when markSp == 0
  action tailReplaceFrozen(k: int, v: int): bool = all {
    mounted,
    markSp == 0,
    markTail.length() > 0,
    val updated = frameReplace(markTail.head(), k, v)
    all {
      win' = win,
      markSp' = 0,
      markTail' = [updated].concat(markTail.tail()),
      promptStops' = promptStops,
      winSp' = winSp,
      mounted' = mounted,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,
      whiteInWin' = whiteInWin,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = hasYoungInWin,
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = satbViolation,
      minorGcLoss' = minorGcLoss,
      ghostMarks' = [updated].concat(ghostMarks.tail()),
    }
  }

  // 5. Barrier-free pop from mark_slots[markSp - 1] with raw-clear to EMPTY_FRAME
  action popFast: bool = all {
    mounted,
    markSp > 0,
    val spNext = markSp - 1
    all {
      win' = win.replaceAt(spNext, EMPTY_FRAME),
      markSp' = spNext,
      markTail' = markTail,
      promptStops' = promptStops,
      winSp' = winSp,
      mounted' = mounted,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,
      whiteInWin' = if (spNext == 0) false else whiteInWin,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = if (spNext == 0) false else hasYoungInWin,
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = (satbViolation or (satbActive and whiteInWin)),
      minorGcLoss' = minorGcLoss,
      ghostMarks' = ghostMarks.tail(),
    }
  }

  // 6. Pop from immutable markTail when markSp == 0 (only above innermost prompt)
  action popFrozen: bool = all {
    mounted,
    markSp == 0,
    markTail.length() > 0,
    (promptStops.length() == 0 or markTail.length() > promptStops.head()),
    all {
      win' = win,
      markSp' = 0,
      markTail' = markTail.tail(),
      promptStops' = promptStops,
      winSp' = winSp,
      mounted' = mounted,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,
      whiteInWin' = whiteInWin,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = hasYoungInWin,
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = satbViolation,
      minorGcLoss' = minorGcLoss,
      ghostMarks' = ghostMarks.tail(),
    }
  }

  // 7. Prompt push (freezes mark_slots onto markTail to enforce I-STOP)
  action promptPush: bool = all {
    mounted,
    val frozen = absMarksOf(win, markSp, markTail)
    all {
      win' = clearAllWin,
      markSp' = 0,
      markTail' = frozen,
      promptStops' = [frozen.length()].concat(promptStops),
      winSp' = winSp + 1,
      mounted' = mounted,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,
      whiteInWin' = false,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = false,
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = (satbViolation or (satbActive and whiteInWin)),
      minorGcLoss' = minorGcLoss,
      ghostMarks' = ghostMarks,
    }
  }

  // 8. Prompt abort truncation (0 B, raw-clears mark_slots and truncates markTail to stop)
  action promptAbort: bool = all {
    mounted,
    promptStops.length() > 0,
    val sl = promptStops.head()
    val dropN = markTail.length() - sl
    val nextTail = markTail.slice(dropN, markTail.length())
    all {
      win' = clearAllWin,
      markSp' = 0,
      markTail' = nextTail,
      promptStops' = promptStops.tail(),
      winSp' = if (winSp > 0) winSp - 1 else 0,
      mounted' = mounted,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,
      whiteInWin' = false,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = false,
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = (satbViolation or (satbActive and whiteInWin)),
      minorGcLoss' = minorGcLoss,
      ghostMarks' = nextTail,
    }
  }

  // 9. Suspend (`___TC_SUSPEND_DIRTY` — dirties mark_slots even when winSp == 0!)
  action suspend: bool = all {
    mounted,
    win' = win,
    markSp' = markSp,
    markTail' = markTail,
    promptStops' = promptStops,
    winSp' = winSp,
    mounted' = false,
    satbActive' = satbActive,
    gcEpoch' = gcEpoch,
    shadedEpoch' = shadedEpoch,
    whiteInWin' = whiteInWin,
    markSlotsMature' = markSlotsMature,
    hasYoungInWin' = hasYoungInWin,
    markSlotsDirty' = (markSlotsDirty or (markSp > 0)),
    satbViolation' = satbViolation,
    minorGcLoss' = minorGcLoss,
    ghostMarks' = ghostMarks,
  }

  // 10. Mount / Steal (`___TC_MOUNT_BARRIER` — eager child shading on SATB active)
  action mount: bool = all {
    not(mounted),
    val needsShade = satbActive and (shadedEpoch != gcEpoch)
    all {
      win' = win,
      markSp' = markSp,
      markTail' = markTail,
      promptStops' = promptStops,
      winSp' = winSp,
      mounted' = true,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = if (needsShade) gcEpoch else shadedEpoch,
      whiteInWin' = if (needsShade) false else whiteInWin,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = hasYoungInWin,
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = satbViolation,
      minorGcLoss' = minorGcLoss,
      ghostMarks' = ghostMarks,
    }
  }

  // 11. STW Mark-Start handshake (`major_initial_mark_seed_mounted_tc`)
  action markStart: bool = all {
    not(satbActive),
    val nextEp = gcEpoch + 1
    all {
      win' = win,
      markSp' = markSp,
      markTail' = markTail,
      promptStops' = promptStops,
      winSp' = winSp,
      mounted' = mounted,
      satbActive' = true,
      gcEpoch' = nextEp,
      shadedEpoch' = if (mounted) nextEp else shadedEpoch,
      whiteInWin' = if (mounted) false else (markSp > 0),
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = hasYoungInWin,
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = satbViolation,
      minorGcLoss' = minorGcLoss,
      ghostMarks' = ghostMarks,
    }
  }

  // 12. Major GC remark completion
  action markEnd: bool = all {
    satbActive,
    win' = win,
    markSp' = markSp,
    markTail' = markTail,
    promptStops' = promptStops,
    winSp' = winSp,
    mounted' = mounted,
    satbActive' = false,
    gcEpoch' = gcEpoch,
    shadedEpoch' = shadedEpoch,
    whiteInWin' = false,
    markSlotsMature' = markSlotsMature,
    hasYoungInWin' = hasYoungInWin,
    markSlotsDirty' = markSlotsDirty,
    satbViolation' = satbViolation,
    minorGcLoss' = minorGcLoss,
    ghostMarks' = ghostMarks,
  }

  // 13. Minor GC cycle (`mark_mounted_tc_window` for mounted, remembered set for unmounted)
  action minorGc: bool = all {
    val lost = not(mounted) and markSlotsMature and hasYoungInWin and not(markSlotsDirty)
    all {
      win' = win,
      markSp' = markSp,
      markTail' = markTail,
      promptStops' = promptStops,
      winSp' = winSp,
      mounted' = mounted,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,
      whiteInWin' = whiteInWin,
      markSlotsMature' = true,
      hasYoungInWin' = false,
      markSlotsDirty' = false,
      satbViolation' = satbViolation,
      minorGcLoss' = (minorGcLoss or lost),
      ghostMarks' = ghostMarks,
    }
  }

  action step = any {
    nondet k = KEYS.oneOf()
    nondet v = VALS.oneOf()
    nondet y = Set(true, false).oneOf()
    any {
      pushFast(k, v, y),
      tailReplaceWin(k, v, y),
      tailReplaceFrozen(k, v),
    },
    spillHalf,
    popFast,
    popFrozen,
    promptPush,
    promptAbort,
    suspend,
    mount,
    markStart,
    markEnd,
    minorGc,
  }

  // === Safety Invariants ===
  val inv_refinement: bool =
    absMarksOf(win, markSp, markTail) == ghostMarks

  val inv_zero_zombies: bool =
    0.to(CAP - 1).forall(i => i < markSp or win[i] == EMPTY_FRAME)

  val inv_disjoint_extra: bool =
    0.to(CAP - 1).forall(i => i >= markSp or not(win[i].extra.keys().contains(win[i].key)))

  val inv_istop_and_lookup: bool = all {
    promptStops.foldl(true, (ok, sl) => ok and sl <= markTail.length()),
    KEYS.forall(k =>
      val stopLen = if (promptStops.length() > 0) promptStops.head() else 0
      twoTierLookup(win, markSp, markTail, stopLen, k) == listLookupUntil(ghostMarks, stopLen, k)
    ),
  }

  val inv_satb_safety: bool = all {
    not(satbViolation),
    (not(satbActive and mounted) or (shadedEpoch == gcEpoch and not(whiteInWin))),
  }

  val inv_minor_gc_safety: bool = all {
    not(minorGcLoss),
    (mounted or not(markSlotsMature and hasYoungInWin) or markSlotsDirty),
  }

  val inv_all: bool = all {
    inv_refinement,
    inv_zero_zombies,
    inv_disjoint_extra,
    inv_istop_and_lookup,
    inv_satb_safety,
    inv_minor_gc_safety,
  }
}

// === Red-Team Mutant 1: Omit raw-clear on popFast -> Zombie Retention ===
module red1_no_pop_clear {
  import srfi226_p97_shadow_mark_stack.*
  action popFast_buggy: bool = all {
    mounted,
    markSp > 0,
    val spNext = markSp - 1
    all {
      win' = win,  // BUG: zombie frame left above markSp!
      markSp' = spNext,
      markTail' = markTail,
      promptStops' = promptStops,
      winSp' = winSp,
      mounted' = mounted,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,
      whiteInWin' = if (spNext == 0) false else whiteInWin,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = if (spNext == 0) false else hasYoungInWin,
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = (satbViolation or (satbActive and whiteInWin)),
      minorGcLoss' = minorGcLoss,
      ghostMarks' = ghostMarks.tail(),
    }
  }
  action step_red = any {
    nondet k = KEYS.oneOf()
    nondet v = VALS.oneOf()
    pushFast(k, v, false),
    popFast_buggy,
  }
}

// === Red-Team Mutant 2: Omit freeze before promptPush -> I-STOP & Lookup Broken ===
module red2_no_prompt_freeze {
  import srfi226_p97_shadow_mark_stack.*
  action promptPush_buggy: bool = all {
    mounted,
    all {
      win' = win,
      markSp' = markSp,  // BUG: mark_slots NOT frozen on prompt push!
      markTail' = markTail,
      promptStops' = [ghostMarks.length()].concat(promptStops),
      winSp' = winSp + 1,
      mounted' = mounted,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,
      whiteInWin' = whiteInWin,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = hasYoungInWin,
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = satbViolation,
      minorGcLoss' = minorGcLoss,
      ghostMarks' = ghostMarks,
    }
  }
  action step_red = any {
    nondet k = KEYS.oneOf()
    nondet v = VALS.oneOf()
    pushFast(k, v, false),
    promptPush_buggy,
  }
}

// === Red-Team Mutant 3: Omit mark_slots shading in mount barrier -> SATB Leak ===
module red3_no_mount_shade {
  import srfi226_p97_shadow_mark_stack.*
  action mount_buggy: bool = all {
    not(mounted),
    all {
      win' = win,
      markSp' = markSp,
      markTail' = markTail,
      promptStops' = promptStops,
      winSp' = winSp,
      mounted' = true,
      satbActive' = satbActive,
      gcEpoch' = gcEpoch,
      shadedEpoch' = shadedEpoch,  // BUG: forgot to shade mark_slots on mount!
      whiteInWin' = whiteInWin,
      markSlotsMature' = markSlotsMature,
      hasYoungInWin' = hasYoungInWin,
      markSlotsDirty' = markSlotsDirty,
      satbViolation' = satbViolation,
      minorGcLoss' = minorGcLoss,
      ghostMarks' = ghostMarks,
    }
  }
  action step_red = any {
    nondet k = KEYS.oneOf()
    nondet v = VALS.oneOf()
    pushFast(k, v, false),
    popFast,
    suspend,
    mount_buggy,
    markStart,
  }
}

// === Red-Team Mutant 4: Early-return in tc_suspend_dirty when winSp == 0 -> Minor GC Loss ===
module red4_early_return_suspend_dirty {
  import srfi226_p97_shadow_mark_stack.*
  action suspend_buggy: bool = all {
    mounted,
    win' = win,
    markSp' = markSp,
    markTail' = markTail,
    promptStops' = promptStops,
    winSp' = winSp,
    mounted' = false,
    satbActive' = satbActive,
    gcEpoch' = gcEpoch,
    shadedEpoch' = shadedEpoch,
    whiteInWin' = whiteInWin,
    markSlotsMature' = markSlotsMature,
    hasYoungInWin' = hasYoungInWin,
    // BUG: early-return when winSp == 0 skips dirtying mark_slots!
    markSlotsDirty' = (markSlotsDirty or (winSp > 0 and markSp > 0)),
    satbViolation' = satbViolation,
    minorGcLoss' = minorGcLoss,
    ghostMarks' = ghostMarks,
  }
  action step_red = any {
    nondet k = KEYS.oneOf()
    nondet v = VALS.oneOf()
    pushFast(k, v, true),
    suspend_buggy,
    mount,
    minorGc,
  }
}
