// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintMemoryExtensions.lean)

module gc_fromspace_reclaim_ext {
  import gc_fromspace_reclaim.* from "./gc_fromspace_reclaim"

  action stepNeg_reclaim_custom_alloc_section = any { step, buggy_reclaim_custom_alloc_section }
  action stepNeg_reclaim_while_source_pinned = any { step, buggy_reclaim_while_source_pinned }

  action buggy_reclaim_custom_alloc_section: bool = all {
    (phase == "DRAINING"),
    customAlloc,
    lastReclaimedHalf' = (1 - destHalf),
    reclaimOps' = (reclaimOps + 1),
    phase' = phase, destHalf' = destHalf, allDrained' = allDrained, sourcePins' = sourcePins, customAlloc' = customAlloc, nbSections' = nbSections,
    pageSize' = pageSize, baseOffset' = baseOffset, policy' = policy, physMemBytes' = physMemBytes, cpuCount' = cpuCount, minHeapBytes' = minHeapBytes,
    maxHeapBytes' = maxHeapBytes, headerIntact' = headerIntact, destDataIntact' = destDataIntact, metadataIntact' = metadataIntact, liveSourceIntact' = liveSourceIntact, lastPlo' = lastPlo,
    lastPhi' = lastPhi,
  }

  action buggy_reclaim_while_source_pinned: bool = all {
    (phase == "DRAINING"),
    (sourcePins > 0),
    liveSourceIntact' = false,
    lastReclaimedHalf' = (1 - destHalf),
    phase' = phase, destHalf' = destHalf, allDrained' = allDrained, sourcePins' = sourcePins, customAlloc' = customAlloc, nbSections' = nbSections,
    pageSize' = pageSize, baseOffset' = baseOffset, policy' = policy, physMemBytes' = physMemBytes, cpuCount' = cpuCount, minHeapBytes' = minHeapBytes,
    maxHeapBytes' = maxHeapBytes, headerIntact' = headerIntact, destDataIntact' = destDataIntact, metadataIntact' = metadataIntact, reclaimOps' = reclaimOps, lastPlo' = lastPlo,
    lastPhi' = lastPhi,
  }

  run safeStwDrainRetireResumeTest =
    init
      .then(beginStwCollection(1))
      .then(releaseSourcePin)
      .then(finishDrain)
      .then(retireAndMaybeReclaim)
      .then(resumeMutators(64))
      .expect((safetyInv and (phase == "MUTATING")))

  run redTeamCustomAllocReclaimKilledTest =
    init
      .then(configureGeometry(16384, 40, true, 64, 0, 34359738368, 12, 2097152, 0))
      .then(beginStwCollection(0))
      .then(buggy_reclaim_custom_alloc_section)
      .expect(not(safetyInv))

  run redTeamPinnedSourceReclaimKilledTest =
    init
      .then(beginStwCollection(1))
      .then(buggy_reclaim_while_source_pinned)
      .expect(not(safetyInv))
}
