// -*- mode: quint -*-
// Adversarial SMP specification for safe compiler specialization of `vector-inc!`
// and unified GC/Enclave barriers on `vector-cas!` / `##unchecked-structure-cas!`
// (`gsc/_prims/expanders-chars-and-vectors.scm`, `lib/gambit/vector/vector.scm`,
//  `include/_gambit/runtime_mem_setup_exports.h.in`, `include/_gambit/gvm_operations_objects.h.in`).
//
// Models:
//   - Hardened safe `vector-inc!` CAS loop (atomic tag validation + enclave trap)
//   - Hardened unified `___gc_slot_cas_barrier` (SATB + evac_tracked inbound + enclave trap)
//   - Concurrent SMP `vector-set!` flipper racing against atomic operations
//   - Adversarial mutant actions reproducing:
//       1. TOCTOU check-then-fetch-add pointer tag corruption
//       2. Selective Immix evacuation lost inbound forwarding pointer
//       3. Zero-GC Enclave external mutation / arena-pointer escape

module atomic_vector_cas_inc_barrier_smp {

  val SLOT_FIXNUM    = 0
  val SLOT_HEAP_PTR  = 1
  val SLOT_CORRUPTED = 2

  var slotKind        : int
  var fixnumVal       : int
  var checkedFixnum   : bool
  var evacTracked     : bool
  var evacRecorded    : bool
  var satbActive      : bool
  var satbShadedOld   : bool
  var enclaveActive   : bool
  var enclaveTrapped  : bool
  var tagCorrupted    : bool
  var evacDangling    : bool
  var enclaveEscaped  : bool
  var satbLostObj     : bool

  action init = all {
    slotKind'       = SLOT_FIXNUM,
    fixnumVal'      = 0,
    checkedFixnum'  = false,
    evacTracked'    = false,
    evacRecorded'   = false,
    satbActive'     = false,
    satbShadedOld'  = true,
    enclaveActive'  = false,
    enclaveTrapped' = false,
    tagCorrupted'   = false,
    evacDangling'   = false,
    enclaveEscaped' = false,
    satbLostObj'    = false,
  }

  // Concurrent thread flips slot between fixnum and mature/evac-tracked heap pointer.
  action concurrentFlipToPtr = all {
    not(enclaveActive),
    slotKind == SLOT_FIXNUM,
    slotKind'       = SLOT_HEAP_PTR,
    fixnumVal'      = fixnumVal,
    checkedFixnum'  = checkedFixnum,
    evacTracked'    = evacTracked,
    evacRecorded'   = if (evacTracked) true else evacRecorded,
    satbActive'     = satbActive,
    satbShadedOld'  = satbShadedOld,
    enclaveActive'  = enclaveActive,
    enclaveTrapped' = enclaveTrapped,
    tagCorrupted'   = tagCorrupted,
    evacDangling'   = evacDangling,
    enclaveEscaped' = enclaveEscaped,
    satbLostObj'    = satbLostObj,
  }

  action concurrentFlipToFixnum = all {
    not(enclaveActive),
    slotKind == SLOT_HEAP_PTR,
    slotKind'       = SLOT_FIXNUM,
    fixnumVal'      = fixnumVal,
    checkedFixnum'  = checkedFixnum,
    evacTracked'    = evacTracked,
    evacRecorded'   = evacRecorded,
    satbActive'     = satbActive,
    satbShadedOld'  = if (satbActive) true else satbShadedOld,
    enclaveActive'  = enclaveActive,
    enclaveTrapped' = enclaveTrapped,
    tagCorrupted'   = tagCorrupted,
    evacDangling'   = evacDangling,
    enclaveEscaped' = enclaveEscaped,
    satbLostObj'    = satbLostObj,
  }

  action startEvacTracking = all {
    not(evacTracked),
    not(enclaveActive),
    slotKind'       = slotKind,
    fixnumVal'      = fixnumVal,
    checkedFixnum'  = checkedFixnum,
    evacTracked'    = true,
    evacRecorded'   = (slotKind == SLOT_HEAP_PTR),
    satbActive'     = satbActive,
    satbShadedOld'  = satbShadedOld,
    enclaveActive'  = enclaveActive,
    enclaveTrapped' = enclaveTrapped,
    tagCorrupted'   = tagCorrupted,
    evacDangling'   = evacDangling,
    enclaveEscaped' = enclaveEscaped,
    satbLostObj'    = satbLostObj,
  }

  action startSatb = all {
    not(satbActive),
    slotKind'       = slotKind,
    fixnumVal'      = fixnumVal,
    checkedFixnum'  = checkedFixnum,
    evacTracked'    = evacTracked,
    evacRecorded'   = evacRecorded,
    satbActive'     = true,
    satbShadedOld'  = true,
    enclaveActive'  = enclaveActive,
    enclaveTrapped' = enclaveTrapped,
    tagCorrupted'   = tagCorrupted,
    evacDangling'   = evacDangling,
    enclaveEscaped' = enclaveEscaped,
    satbLostObj'    = satbLostObj,
  }

  action enterEnclave = all {
    not(enclaveActive),
    slotKind'       = slotKind,
    fixnumVal'      = fixnumVal,
    checkedFixnum'  = false,
    evacTracked'    = evacTracked,
    evacRecorded'   = evacRecorded,
    satbActive'     = satbActive,
    satbShadedOld'  = satbShadedOld,
    enclaveActive'  = true,
    enclaveTrapped' = false,
    tagCorrupted'   = tagCorrupted,
    evacDangling'   = evacDangling,
    enclaveEscaped' = enclaveEscaped,
    satbLostObj'    = satbLostObj,
  }

  action exitEnclave = all {
    enclaveActive,
    slotKind'       = slotKind,
    fixnumVal'      = fixnumVal,
    checkedFixnum'  = false,
    evacTracked'    = evacTracked,
    evacRecorded'   = evacRecorded,
    satbActive'     = satbActive,
    satbShadedOld'  = satbShadedOld,
    enclaveActive'  = false,
    enclaveTrapped' = false,
    tagCorrupted'   = tagCorrupted,
    evacDangling'   = evacDangling,
    enclaveEscaped' = enclaveEscaped,
    satbLostObj'    = satbLostObj,
  }

  // Hardened safe vector-inc!: traps enclave writes; atomically validates fixnum in CAS loop.
  action safeVectorIncCas = all {
    if (enclaveActive) all {
      slotKind'       = slotKind,
      fixnumVal'      = fixnumVal,
      checkedFixnum'  = false,
      evacTracked'    = evacTracked,
      evacRecorded'   = evacRecorded,
      satbActive'     = satbActive,
      satbShadedOld'  = satbShadedOld,
      enclaveActive'  = enclaveActive,
      enclaveTrapped' = true,
      tagCorrupted'   = tagCorrupted,
      evacDangling'   = evacDangling,
      enclaveEscaped' = enclaveEscaped,
      satbLostObj'    = satbLostObj,
    } else if (slotKind == SLOT_FIXNUM) all {
      slotKind'       = SLOT_FIXNUM,
      fixnumVal'      = fixnumVal + 1,
      checkedFixnum'  = false,
      evacTracked'    = evacTracked,
      evacRecorded'   = evacRecorded,
      satbActive'     = satbActive,
      satbShadedOld'  = satbShadedOld,
      enclaveActive'  = enclaveActive,
      enclaveTrapped' = enclaveTrapped,
      tagCorrupted'   = tagCorrupted,
      evacDangling'   = evacDangling,
      enclaveEscaped' = enclaveEscaped,
      satbLostObj'    = satbLostObj,
    } else all {
      // Non-fixnum slot rejected atomically without mutating memory.
      slotKind'       = slotKind,
      fixnumVal'      = fixnumVal,
      checkedFixnum'  = false,
      evacTracked'    = evacTracked,
      evacRecorded'   = evacRecorded,
      satbActive'     = satbActive,
      satbShadedOld'  = satbShadedOld,
      enclaveActive'  = enclaveActive,
      enclaveTrapped' = enclaveTrapped,
      tagCorrupted'   = tagCorrupted,
      evacDangling'   = evacDangling,
      enclaveEscaped' = enclaveEscaped,
      satbLostObj'    = satbLostObj,
    }
  }

  // Hardened unified vector-cas! / structure-cas! barrier.
  action safeVectorCasUnified = all {
    if (enclaveActive) all {
      slotKind'       = slotKind,
      fixnumVal'      = fixnumVal,
      checkedFixnum'  = checkedFixnum,
      evacTracked'    = evacTracked,
      evacRecorded'   = evacRecorded,
      satbActive'     = satbActive,
      satbShadedOld'  = satbShadedOld,
      enclaveActive'  = enclaveActive,
      enclaveTrapped' = true,
      tagCorrupted'   = tagCorrupted,
      evacDangling'   = evacDangling,
      enclaveEscaped' = enclaveEscaped,
      satbLostObj'    = satbLostObj,
    } else all {
      slotKind'       = SLOT_HEAP_PTR,
      fixnumVal'      = fixnumVal,
      checkedFixnum'  = checkedFixnum,
      evacTracked'    = evacTracked,
      evacRecorded'   = if (evacTracked) true else evacRecorded,
      satbActive'     = satbActive,
      satbShadedOld'  = if (satbActive) true else satbShadedOld,
      enclaveActive'  = enclaveActive,
      enclaveTrapped' = enclaveTrapped,
      tagCorrupted'   = tagCorrupted,
      evacDangling'   = evacDangling,
      enclaveEscaped' = enclaveEscaped,
      satbLostObj'    = satbLostObj,
    }
  }

  // Minor evacuation pass verifies every mature->evac_tracked slot was recorded.
  action runMinorEvac = all {
    evacTracked,
    slotKind'       = slotKind,
    fixnumVal'      = fixnumVal,
    checkedFixnum'  = checkedFixnum,
    evacTracked'    = false,
    evacRecorded'   = false,
    satbActive'     = satbActive,
    satbShadedOld'  = satbShadedOld,
    enclaveActive'  = enclaveActive,
    enclaveTrapped' = enclaveTrapped,
    tagCorrupted'   = tagCorrupted,
    evacDangling'   = (slotKind == SLOT_HEAP_PTR and not(evacRecorded)),
    enclaveEscaped' = enclaveEscaped,
    satbLostObj'    = satbLostObj,
  }

  action step = any {
    concurrentFlipToPtr,
    concurrentFlipToFixnum,
    startEvacTracking,
    startSatb,
    enterEnclave,
    exitEnclave,
    safeVectorIncCas,
    safeVectorCasUnified,
    runMinorEvac,
  }

  // --- Adversarial Mutant Actions (for refutation / negative testing) ---

  action checkFixnumBeforeFetchAdd = all {
    not(enclaveActive),
    slotKind == SLOT_FIXNUM,
    slotKind'       = slotKind,
    fixnumVal'      = fixnumVal,
    checkedFixnum'  = true,
    evacTracked'    = evacTracked,
    evacRecorded'   = evacRecorded,
    satbActive'     = satbActive,
    satbShadedOld'  = satbShadedOld,
    enclaveActive'  = enclaveActive,
    enclaveTrapped' = enclaveTrapped,
    tagCorrupted'   = tagCorrupted,
    evacDangling'   = evacDangling,
    enclaveEscaped' = enclaveEscaped,
    satbLostObj'    = satbLostObj,
  }

  action buggySafeIncToctou = all {
    checkedFixnum,
    slotKind == SLOT_HEAP_PTR,
    slotKind'       = SLOT_CORRUPTED,
    fixnumVal'      = fixnumVal,
    checkedFixnum'  = false,
    evacTracked'    = evacTracked,
    evacRecorded'   = evacRecorded,
    satbActive'     = satbActive,
    satbShadedOld'  = satbShadedOld,
    enclaveActive'  = enclaveActive,
    enclaveTrapped' = enclaveTrapped,
    tagCorrupted'   = true,
    evacDangling'   = evacDangling,
    enclaveEscaped' = enclaveEscaped,
    satbLostObj'    = satbLostObj,
  }

  action buggyCasSkipEvacTracked = all {
    evacTracked,
    not(enclaveActive),
    slotKind == SLOT_FIXNUM,
    slotKind'       = SLOT_HEAP_PTR,
    fixnumVal'      = fixnumVal,
    checkedFixnum'  = checkedFixnum,
    evacTracked'    = evacTracked,
    evacRecorded'   = false,
    satbActive'     = satbActive,
    satbShadedOld'  = satbShadedOld,
    enclaveActive'  = enclaveActive,
    enclaveTrapped' = enclaveTrapped,
    tagCorrupted'   = tagCorrupted,
    evacDangling'   = evacDangling,
    enclaveEscaped' = enclaveEscaped,
    satbLostObj'    = satbLostObj,
  }

  action buggyAtomicBypassEnclave = all {
    enclaveActive,
    slotKind'       = SLOT_HEAP_PTR,
    fixnumVal'      = fixnumVal,
    checkedFixnum'  = checkedFixnum,
    evacTracked'    = evacTracked,
    evacRecorded'   = evacRecorded,
    satbActive'     = satbActive,
    satbShadedOld'  = satbShadedOld,
    enclaveActive'  = enclaveActive,
    enclaveTrapped' = false,
    tagCorrupted'   = tagCorrupted,
    evacDangling'   = evacDangling,
    enclaveEscaped' = true,
    satbLostObj'    = satbLostObj,
  }

  val invNoTagCorruption = not(tagCorrupted) and slotKind != SLOT_CORRUPTED
  val invNoEvacDangling  = not(evacDangling)
  val invNoEnclaveEscape = not(enclaveEscaped)
  val invNoSatbLost      = not(satbLostObj)

  val invAll =
    invNoTagCorruption and
    invNoEvacDangling and
    invNoEnclaveEscape and
    invNoSatbLost

  val safety = invAll
}
