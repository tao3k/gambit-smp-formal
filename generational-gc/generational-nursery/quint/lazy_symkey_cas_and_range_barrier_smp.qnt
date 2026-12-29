// -*- mode: Bluespec; -*-
// Multi-actor Quint specification for:
//   1. Lazy mature uninterned symbol/keyword CAS materialization via
//      `___gc_slot_cas_barrier` (`lib/gambit/symkey/symkey.scm`,
//      `include/_gambit/runtime_mem_setup_exports.h.in`).
//   2. Bulk `##subvector-move!` / `##subvalues-move!` range write barrier via
//      `___GC_WRITE_BARRIER_RANGE` (`lib/_std#.scm`,
//      `include/_gambit/gc_write_barrier_inline.h.in`,
//      `lib/_mem/write-barrier.inc.c`).

module lazy_symkey_cas_and_range_barrier_smp {
  var symMatureHasYoungName: bool
  var symCardDirty: bool
  var localYoungEscaped: bool
  var satbActive: bool
  var symOldSnapshotLive: bool
  var symOverwrittenDuringSatb: bool
  var symOldSatbShaded: bool

  var vecOldHasYoungSlice: bool
  var vecRangeCardDirty: bool
  var vecOldElemSnapshotLive: bool
  var vecOverwrittenDuringSatb: bool
  var vecOldElemSatbShaded: bool

  var enclaveActive: bool
  var enclaveViolationTrapped: bool
  var enclaveOffArenaMutated: bool

  var danglingSymNameBug: bool
  var danglingRangeElemBug: bool
  var lostSatbSnapshotBug: bool
  var rangeMoveNonAtomicRaceBug: bool
  var survRolePlainReadRaceBug: bool

  action init = all {
    symMatureHasYoungName' = false,
    symCardDirty' = false,
    localYoungEscaped' = false,
    satbActive' = false,
    symOldSnapshotLive' = false,
    symOverwrittenDuringSatb' = false,
    symOldSatbShaded' = false,
    vecOldHasYoungSlice' = false,
    vecRangeCardDirty' = false,
    vecOldElemSnapshotLive' = false,
    vecOverwrittenDuringSatb' = false,
    vecOldElemSatbShaded' = false,
    enclaveActive' = false,
    enclaveViolationTrapped' = false,
    enclaveOffArenaMutated' = false,
    danglingSymNameBug' = false,
    danglingRangeElemBug' = false,
    lostSatbSnapshotBug' = false,
    rangeMoveNonAtomicRaceBug' = false,
    survRolePlainReadRaceBug' = false,
  }

  action armConcurrentSatb = all {
    not(satbActive),
    satbActive' = true,
    symOldSnapshotLive' = true,
    symOverwrittenDuringSatb' = false,
    vecOldElemSnapshotLive' = true,
    vecOverwrittenDuringSatb' = false,
    symOldSatbShaded' = false,
    vecOldElemSatbShaded' = false,
    symMatureHasYoungName' = symMatureHasYoungName,
    symCardDirty' = symCardDirty,
    localYoungEscaped' = localYoungEscaped,
    vecOldHasYoungSlice' = vecOldHasYoungSlice,
    vecRangeCardDirty' = vecRangeCardDirty,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action casLazySymkeyBarriered = all {
    not(enclaveActive),
    not(symMatureHasYoungName),
    symMatureHasYoungName' = true,
    symCardDirty' = true,
    localYoungEscaped' = true,
    symOverwrittenDuringSatb' = (symOverwrittenDuringSatb or satbActive),
    symOldSatbShaded' = (symOldSatbShaded or satbActive),
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    vecOldHasYoungSlice' = vecOldHasYoungSlice,
    vecRangeCardDirty' = vecRangeCardDirty,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    vecOverwrittenDuringSatb' = vecOverwrittenDuringSatb,
    vecOldElemSatbShaded' = vecOldElemSatbShaded,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action subvectOrValuesMoveBarriered = all {
    not(enclaveActive),
    not(vecOldHasYoungSlice),
    vecOldHasYoungSlice' = true,
    vecRangeCardDirty' = true,
    localYoungEscaped' = true,
    vecOverwrittenDuringSatb' = (vecOverwrittenDuringSatb or satbActive),
    vecOldElemSatbShaded' = (vecOldElemSatbShaded or satbActive),
    symMatureHasYoungName' = symMatureHasYoungName,
    symCardDirty' = symCardDirty,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = symOverwrittenDuringSatb,
    symOldSatbShaded' = symOldSatbShaded,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action runLocalNurseryCollect = all {
    not(localYoungEscaped),
    danglingSymNameBug' = (danglingSymNameBug or symMatureHasYoungName),
    danglingRangeElemBug' = (danglingRangeElemBug or vecOldHasYoungSlice),
    symMatureHasYoungName' = symMatureHasYoungName,
    symCardDirty' = symCardDirty,
    localYoungEscaped' = localYoungEscaped,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = symOverwrittenDuringSatb,
    symOldSatbShaded' = symOldSatbShaded,
    vecOldHasYoungSlice' = vecOldHasYoungSlice,
    vecRangeCardDirty' = vecRangeCardDirty,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    vecOverwrittenDuringSatb' = vecOverwrittenDuringSatb,
    vecOldElemSatbShaded' = vecOldElemSatbShaded,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action runMinorGc = all {
    danglingSymNameBug' = (danglingSymNameBug or (symMatureHasYoungName and not(symCardDirty))),
    danglingRangeElemBug' = (danglingRangeElemBug or (vecOldHasYoungSlice and not(vecRangeCardDirty))),
    symMatureHasYoungName' = false,
    symCardDirty' = false,
    vecOldHasYoungSlice' = false,
    vecRangeCardDirty' = false,
    localYoungEscaped' = false,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = symOverwrittenDuringSatb,
    symOldSatbShaded' = symOldSatbShaded,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    vecOverwrittenDuringSatb' = vecOverwrittenDuringSatb,
    vecOldElemSatbShaded' = vecOldElemSatbShaded,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action finishMajorSatbRemark = all {
    satbActive,
    lostSatbSnapshotBug' = (
      lostSatbSnapshotBug
      or (symOldSnapshotLive and symOverwrittenDuringSatb and not(symOldSatbShaded))
      or (vecOldElemSnapshotLive and vecOverwrittenDuringSatb and not(vecOldElemSatbShaded))
    ),
    satbActive' = false,
    symOldSnapshotLive' = false,
    symOverwrittenDuringSatb' = false,
    symOldSatbShaded' = false,
    vecOldElemSnapshotLive' = false,
    vecOverwrittenDuringSatb' = false,
    vecOldElemSatbShaded' = false,
    symMatureHasYoungName' = symMatureHasYoungName,
    symCardDirty' = symCardDirty,
    localYoungEscaped' = localYoungEscaped,
    vecOldHasYoungSlice' = vecOldHasYoungSlice,
    vecRangeCardDirty' = vecRangeCardDirty,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action enterEnclaveAndAttemptOffArenaRangeMove = all {
    enclaveActive' = true,
    enclaveViolationTrapped' = true,
    enclaveOffArenaMutated' = false,
    symMatureHasYoungName' = symMatureHasYoungName,
    symCardDirty' = symCardDirty,
    localYoungEscaped' = localYoungEscaped,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = symOverwrittenDuringSatb,
    symOldSatbShaded' = symOldSatbShaded,
    vecOldHasYoungSlice' = vecOldHasYoungSlice,
    vecRangeCardDirty' = vecRangeCardDirty,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    vecOverwrittenDuringSatb' = vecOverwrittenDuringSatb,
    vecOldElemSatbShaded' = vecOldElemSatbShaded,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action exitEnclave = all {
    enclaveActive,
    enclaveActive' = false,
    enclaveViolationTrapped' = false,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    symMatureHasYoungName' = symMatureHasYoungName,
    symCardDirty' = symCardDirty,
    localYoungEscaped' = localYoungEscaped,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = symOverwrittenDuringSatb,
    symOldSatbShaded' = symOldSatbShaded,
    vecOldHasYoungSlice' = vecOldHasYoungSlice,
    vecRangeCardDirty' = vecRangeCardDirty,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    vecOverwrittenDuringSatb' = vecOverwrittenDuringSatb,
    vecOldElemSatbShaded' = vecOldElemSatbShaded,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action step = any {
    armConcurrentSatb,
    casLazySymkeyBarriered,
    subvectOrValuesMoveBarriered,
    runLocalNurseryCollect,
    runMinorGc,
    finishMajorSatbRemark,
    enterEnclaveAndAttemptOffArenaRangeMove,
    exitEnclave,
  }

  // --- Adversarial mutant actions (must refute `invAll`) ---

  action rawMutSymkeyCasNoBarrier = all {
    not(symMatureHasYoungName),
    symMatureHasYoungName' = true,
    symCardDirty' = false,
    localYoungEscaped' = localYoungEscaped,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = (symOverwrittenDuringSatb or satbActive),
    symOldSatbShaded' = symOldSatbShaded,
    vecOldHasYoungSlice' = vecOldHasYoungSlice,
    vecRangeCardDirty' = vecRangeCardDirty,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    vecOverwrittenDuringSatb' = vecOverwrittenDuringSatb,
    vecOldElemSatbShaded' = vecOldElemSatbShaded,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action rawMutSymkeyCardDirtyNoEscape = all {
    not(symMatureHasYoungName),
    symMatureHasYoungName' = true,
    symCardDirty' = true,
    localYoungEscaped' = false,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = (symOverwrittenDuringSatb or satbActive),
    symOldSatbShaded' = (symOldSatbShaded or satbActive),
    vecOldHasYoungSlice' = vecOldHasYoungSlice,
    vecRangeCardDirty' = vecRangeCardDirty,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    vecOverwrittenDuringSatb' = vecOverwrittenDuringSatb,
    vecOldElemSatbShaded' = vecOldElemSatbShaded,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action rawMutSymkeyOverwriteNoSatb = all {
    satbActive,
    not(symMatureHasYoungName),
    symMatureHasYoungName' = true,
    symCardDirty' = true,
    localYoungEscaped' = true,
    symOverwrittenDuringSatb' = true,
    symOldSatbShaded' = false,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    vecOldHasYoungSlice' = vecOldHasYoungSlice,
    vecRangeCardDirty' = vecRangeCardDirty,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    vecOverwrittenDuringSatb' = vecOverwrittenDuringSatb,
    vecOldElemSatbShaded' = vecOldElemSatbShaded,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action rawMutSubvectMoveSkipRangeWb = all {
    not(vecOldHasYoungSlice),
    vecOldHasYoungSlice' = true,
    vecRangeCardDirty' = false,
    localYoungEscaped' = localYoungEscaped,
    symMatureHasYoungName' = symMatureHasYoungName,
    symCardDirty' = symCardDirty,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = symOverwrittenDuringSatb,
    symOldSatbShaded' = symOldSatbShaded,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    vecOverwrittenDuringSatb' = (vecOverwrittenDuringSatb or satbActive),
    vecOldElemSatbShaded' = vecOldElemSatbShaded,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action rawMutRangeWbSkipSatbPreShade = all {
    satbActive,
    not(vecOldHasYoungSlice),
    vecOldHasYoungSlice' = true,
    vecRangeCardDirty' = true,
    localYoungEscaped' = true,
    vecOverwrittenDuringSatb' = true,
    vecOldElemSatbShaded' = false,
    symMatureHasYoungName' = symMatureHasYoungName,
    symCardDirty' = symCardDirty,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = symOverwrittenDuringSatb,
    symOldSatbShaded' = symOldSatbShaded,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action rawMutRangeWbAllowOffArenaEnclave = all {
    enclaveActive' = true,
    enclaveViolationTrapped' = false,
    enclaveOffArenaMutated' = true,
    symMatureHasYoungName' = symMatureHasYoungName,
    symCardDirty' = symCardDirty,
    localYoungEscaped' = localYoungEscaped,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = symOverwrittenDuringSatb,
    symOldSatbShaded' = symOldSatbShaded,
    vecOldHasYoungSlice' = vecOldHasYoungSlice,
    vecRangeCardDirty' = vecRangeCardDirty,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    vecOverwrittenDuringSatb' = vecOverwrittenDuringSatb,
    vecOldElemSatbShaded' = vecOldElemSatbShaded,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
  }

  action stepMutRawSymkeyCasNoBarrier = any { step, rawMutSymkeyCasNoBarrier }
  action stepMutSymkeyCardDirtyNoEscape = any { step, rawMutSymkeyCardDirtyNoEscape }
  action stepMutSymkeyOverwriteNoSatb = any { step, rawMutSymkeyOverwriteNoSatb }
  action stepMutSubvectMoveSkipRangeWb = any { step, rawMutSubvectMoveSkipRangeWb }
  action stepMutRangeWbSkipSatbPreShade = any { step, rawMutRangeWbSkipSatbPreShade }
  action stepMutRangeWbAllowOffArenaEnclave = any { step, rawMutRangeWbAllowOffArenaEnclave }

  action rawMutRangeMoveNonAtomicUnderSatb = all {
    satbActive,
    not(enclaveActive),
    vecOldHasYoungSlice' = true,
    vecRangeCardDirty' = true,
    localYoungEscaped' = true,
    vecOverwrittenDuringSatb' = true,
    vecOldElemSatbShaded' = true,
    rangeMoveNonAtomicRaceBug' = true,
    survRolePlainReadRaceBug' = survRolePlainReadRaceBug,
    symMatureHasYoungName' = symMatureHasYoungName,
    symCardDirty' = symCardDirty,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = symOverwrittenDuringSatb,
    symOldSatbShaded' = symOldSatbShaded,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
  }

  action rawMutSurvBudgetPlainRoleRead = all {
    survRolePlainReadRaceBug' = true,
    rangeMoveNonAtomicRaceBug' = rangeMoveNonAtomicRaceBug,
    symMatureHasYoungName' = symMatureHasYoungName,
    symCardDirty' = symCardDirty,
    localYoungEscaped' = localYoungEscaped,
    satbActive' = satbActive,
    symOldSnapshotLive' = symOldSnapshotLive,
    symOverwrittenDuringSatb' = symOverwrittenDuringSatb,
    symOldSatbShaded' = symOldSatbShaded,
    vecOldHasYoungSlice' = vecOldHasYoungSlice,
    vecRangeCardDirty' = vecRangeCardDirty,
    vecOldElemSnapshotLive' = vecOldElemSnapshotLive,
    vecOverwrittenDuringSatb' = vecOverwrittenDuringSatb,
    vecOldElemSatbShaded' = vecOldElemSatbShaded,
    enclaveActive' = enclaveActive,
    enclaveViolationTrapped' = enclaveViolationTrapped,
    enclaveOffArenaMutated' = enclaveOffArenaMutated,
    danglingSymNameBug' = danglingSymNameBug,
    danglingRangeElemBug' = danglingRangeElemBug,
    lostSatbSnapshotBug' = lostSatbSnapshotBug,
  }

  action stepMutRangeMoveNonAtomicUnderSatb = any { step, rawMutRangeMoveNonAtomicUnderSatb }
  action stepMutSurvBudgetPlainRoleRead = any { step, rawMutSurvBudgetPlainRoleRead }

  // --- Safety invariants ---

  val invNoDanglingSymkeyName = not(danglingSymNameBug)
  val invNoDanglingRangeElem = not(danglingRangeElemBug)
  val invNoLostSatbSnapshot = not(lostSatbSnapshotBug)
  val invNoOffArenaEnclaveMutation = not(enclaveOffArenaMutated)
  val invNoRangeMoveNonAtomicRace = not(rangeMoveNonAtomicRaceBug)
  val invNoSurvRolePlainReadRace = not(survRolePlainReadRaceBug)
  val invMatureYoungEdgesTracked = (
    (not(symMatureHasYoungName) or (symCardDirty and localYoungEscaped))
    and (not(vecOldHasYoungSlice) or (vecRangeCardDirty and localYoungEscaped))
  )

  val invAll = (
    invNoDanglingSymkeyName
    and invNoDanglingRangeElem
    and invNoLostSatbSnapshot
    and invNoOffArenaEnclaveMutation
    and invNoRangeMoveNonAtomicRace
    and invNoSurvRolePlainReadRace
    and invMatureYoungEdgesTracked
  )
}
