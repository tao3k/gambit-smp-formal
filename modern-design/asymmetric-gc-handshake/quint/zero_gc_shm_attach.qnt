// External Shared-Memory Region Attach Custody (`zero_gc_shm_attach.qnt`).
// Models cross-process external SHM buffer attach/init/pin/detach/unmap custody
// for `lib/_zero_gc/` (`ring`, `broadcast`, `slab`) without OS naming policy.

module zero_gc_shm_attach {
  val MAX_PINS = 3
  val EXPECTED_ABI = 1
  val HDR_BYTES = 192
  val SLOT_COUNT = 8
  val SLOT_STRIDE = 64
  val REQUIRED_BYTES = HDR_BYTES + SLOT_COUNT * SLOT_STRIDE

  var baseAligned : bool
  var byteLen : int
  var abiVer : int
  var headerFieldsReady : bool
  var magicPublished : bool
  var attached : bool
  var detached : bool
  var activePins : int
  var unmapped : bool
  var faultCode : int

  action init = all {
    baseAligned' = true,
    byteLen' = REQUIRED_BYTES,
    abiVer' = EXPECTED_ABI,
    headerFieldsReady' = false,
    magicPublished' = false,
    attached' = false,
    detached' = false,
    activePins' = 0,
    unmapped' = false,
    faultCode' = 0
  }

  action creatorInitFields = all {
    not(headerFieldsReady),
    not(unmapped),
    faultCode == 0,
    headerFieldsReady' = true,
    baseAligned' = baseAligned,
    byteLen' = byteLen,
    abiVer' = abiVer,
    magicPublished' = magicPublished,
    attached' = attached,
    detached' = detached,
    activePins' = activePins,
    unmapped' = unmapped,
    faultCode' = faultCode
  }

  action creatorPublishMagicRel = all {
    headerFieldsReady,
    not(magicPublished),
    not(unmapped),
    faultCode == 0,
    magicPublished' = true,
    baseAligned' = baseAligned,
    byteLen' = byteLen,
    abiVer' = abiVer,
    headerFieldsReady' = headerFieldsReady,
    attached' = attached,
    detached' = detached,
    activePins' = activePins,
    unmapped' = unmapped,
    faultCode' = faultCode
  }

  action peerAttachValid = all {
    baseAligned,
    byteLen >= REQUIRED_BYTES,
    abiVer == EXPECTED_ABI,
    magicPublished,
    not(attached),
    not(detached),
    not(unmapped),
    faultCode == 0,
    attached' = true,
    baseAligned' = baseAligned,
    byteLen' = byteLen,
    abiVer' = abiVer,
    headerFieldsReady' = headerFieldsReady,
    magicPublished' = magicPublished,
    detached' = detached,
    activePins' = activePins,
    unmapped' = unmapped,
    faultCode' = faultCode
  }

  action peerPinOp = all {
    attached,
    not(detached),
    not(unmapped),
    activePins < MAX_PINS,
    faultCode == 0,
    activePins' = activePins + 1,
    baseAligned' = baseAligned,
    byteLen' = byteLen,
    abiVer' = abiVer,
    headerFieldsReady' = headerFieldsReady,
    magicPublished' = magicPublished,
    attached' = attached,
    detached' = detached,
    unmapped' = unmapped,
    faultCode' = faultCode
  }

  action peerUnpinOp = all {
    activePins > 0,
    faultCode == 0,
    activePins' = activePins - 1,
    baseAligned' = baseAligned,
    byteLen' = byteLen,
    abiVer' = abiVer,
    headerFieldsReady' = headerFieldsReady,
    magicPublished' = magicPublished,
    attached' = attached,
    detached' = detached,
    unmapped' = unmapped,
    faultCode' = faultCode
  }

  action markDetach = all {
    attached,
    not(detached),
    faultCode == 0,
    detached' = true,
    baseAligned' = baseAligned,
    byteLen' = byteLen,
    abiVer' = abiVer,
    headerFieldsReady' = headerFieldsReady,
    magicPublished' = magicPublished,
    attached' = attached,
    activePins' = activePins,
    unmapped' = unmapped,
    faultCode' = faultCode
  }

  action callerUnmap = all {
    detached,
    activePins == 0,
    not(unmapped),
    faultCode == 0,
    unmapped' = true,
    attached' = false,
    baseAligned' = baseAligned,
    byteLen' = byteLen,
    abiVer' = abiVer,
    headerFieldsReady' = headerFieldsReady,
    magicPublished' = magicPublished,
    detached' = detached,
    activePins' = activePins,
    faultCode' = faultCode
  }

  action step = any {
    creatorInitFields,
    creatorPublishMagicRel,
    peerAttachValid,
    peerPinOp,
    peerUnpinOp,
    markDetach,
    callerUnmap
  }

  // Calibrated adversarial mutants (all must be killed by `invAll`)
  action mutantAttachSkipAlign = all {
    not(attached),
    baseAligned' = false,
    attached' = true,
    faultCode' = 1,
    byteLen' = byteLen,
    abiVer' = abiVer,
    headerFieldsReady' = headerFieldsReady,
    magicPublished' = magicPublished,
    detached' = detached,
    activePins' = activePins,
    unmapped' = unmapped
  }

  action mutantAttachUndersized = all {
    not(attached),
    byteLen' = HDR_BYTES,
    attached' = true,
    faultCode' = 2,
    baseAligned' = baseAligned,
    abiVer' = abiVer,
    headerFieldsReady' = headerFieldsReady,
    magicPublished' = magicPublished,
    detached' = detached,
    activePins' = activePins,
    unmapped' = unmapped
  }

  action mutantAttachAbiMismatch = all {
    not(attached),
    abiVer' = 99,
    attached' = true,
    faultCode' = 3,
    baseAligned' = baseAligned,
    byteLen' = byteLen,
    headerFieldsReady' = headerFieldsReady,
    magicPublished' = magicPublished,
    detached' = detached,
    activePins' = activePins,
    unmapped' = unmapped
  }

  action mutantAttachBeforeMagic = all {
    not(headerFieldsReady),
    not(attached),
    attached' = true,
    faultCode' = 4,
    baseAligned' = baseAligned,
    byteLen' = byteLen,
    abiVer' = abiVer,
    headerFieldsReady' = headerFieldsReady,
    magicPublished' = magicPublished,
    detached' = detached,
    activePins' = activePins,
    unmapped' = unmapped
  }

  action mutantUnmapWhilePinned = all {
    detached,
    activePins > 0,
    not(unmapped),
    unmapped' = true,
    faultCode' = 5,
    baseAligned' = baseAligned,
    byteLen' = byteLen,
    abiVer' = abiVer,
    headerFieldsReady' = headerFieldsReady,
    magicPublished' = magicPublished,
    attached' = attached,
    detached' = detached,
    activePins' = activePins
  }

  action mutantPinAfterDetach = all {
    detached,
    activePins < MAX_PINS,
    activePins' = activePins + 1,
    faultCode' = 6,
    baseAligned' = baseAligned,
    byteLen' = byteLen,
    abiVer' = abiVer,
    headerFieldsReady' = headerFieldsReady,
    magicPublished' = magicPublished,
    attached' = attached,
    detached' = detached,
    unmapped' = unmapped
  }

  action stepMut1 = any { step, mutantAttachSkipAlign }
  action stepMut2 = any { step, mutantAttachUndersized }
  action stepMut3 = any { step, mutantAttachAbiMismatch }
  action stepMut4 = any { step, mutantAttachBeforeMagic }
  action stepMut5 = any { step, mutantUnmapWhilePinned }
  action stepMut6 = any { step, mutantPinAfterDetach }

  val invAll = and {
    faultCode == 0,
    attached implies (baseAligned and byteLen >= REQUIRED_BYTES and abiVer == EXPECTED_ABI and headerFieldsReady and magicPublished),
    unmapped implies (activePins == 0 and not(attached)),
    activePins >= 0 and activePins <= MAX_PINS
  }
}
