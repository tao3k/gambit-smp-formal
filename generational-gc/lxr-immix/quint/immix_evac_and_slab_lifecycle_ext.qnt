// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintMemoryExtensions.lean)

module immix_evac_and_slab_lifecycle_ext {
  import immix_evac_and_slab_lifecycle.* from "./immix_evac_and_slab_lifecycle"

  action stepNeg_evac_during_marking = any { step, buggyEvacDuringMarking }
  action stepNeg_slab_munmap_live = any { step, buggySlabMunmapLiveChunk }

  run redTeamEvacDuringMarkingKilledTest =
    init
      .then(safeEnterMarking)
      .then(buggyEvacDuringMarking)
      .expect(not(inv))

  run redTeamSlabMunmapLiveKilledTest =
    init
      .then(safeSlabAlloc(0))
      .then(buggySlabMunmapLiveChunk)
      .expect(not(inv))

  run safeMarkEvacAndSlabCycleTest =
    init
      .then(safeEnterMarking)
      .then(safeFinishMarkingToIdle)
      .then(safeSelectiveEvacuate)
      .then(safeSlabAlloc(0))
      .then(safeSlabFree(0))
      .then(safeSlabPurgeEmpty)
      .expect(inv)
}
