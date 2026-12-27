import PooQuintTraits

/-!
  POO-Managed Split PR Tracks Domain Quint Specification (`GambitProductionQuint`):
  Immix Selective Evacuation, Adaptive Major Trigger Pacing, Sub-Linear
  Generational Nursery Sizing, and Medium Still Page-Backed Slabs
  (`immix_evac_and_slab_contracts`).

  Flattens the legacy `var s: State` record into 3 C4-MOP layers with automatic
  frame synthesis, typed `pure def` helpers, and 10 POO-derived negative mutants
  verified exhaustively by TLC.
-/

namespace Gambit.Common.PooQuintModernLxrImmix

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name
@[inline] private def setContains (s x : QntExpr) : QntExpr := .method s "contains" [x]

inductive LxrImmixSuite
  | immixEvacAndSlab
  deriving DecidableEq

instance : C4Dispatch LxrImmixSuite where
  precedence
    | .immixEvacAndSlab =>
        ["immix_medium_slab", "immix_selective_evac", "immix_pacing_and_nursery"]

private def isqrtDef : QntPureDef :=
  { name := "isqrt",
    params := [("n", .int)],
    retTy := .int,
    body :=
      QntExpr.ite ((v "n").le (.int 1)) (v "n") <|
      QntExpr.ite ((v "n").le (.int 3)) (.int 1) <|
      QntExpr.ite ((v "n").le (.int 8)) (.int 2) <|
      QntExpr.ite ((v "n").le (.int 15)) (.int 3) <|
      QntExpr.ite ((v "n").le (.int 24)) (.int 4) <|
      QntExpr.ite ((v "n").le (.int 35)) (.int 5) <|
      QntExpr.ite ((v "n").le (.int 99)) (.int 9) <|
      QntExpr.ite ((v "n").le (.int 255)) (.int 15) (.int 20) }

private def adaptiveMajorTriggerDef : QntPureDef :=
  { name := "adaptiveMajorTrigger",
    params := [("mcnt", .int), ("effPct", .int)],
    retTy := .int,
    body :=
      QntExpr.ite ((v "mcnt").le (.int 0)) (.int 8)
        (.letIn "raw"
          (QntExpr.ite ((v "effPct").eq (.int 50))
            ((((v "mcnt").mul (.int 100)).add (.int 49)).div (.int 50))
            (QntExpr.ite ((v "effPct").eq (.int 65))
              ((((v "mcnt").mul (.int 100)).add (.int 64)).div (.int 65))
              ((((v "mcnt").mul (.int 100)).add (.int 79)).div (.int 80))))
          (QntExpr.ite ((v "raw").lt ((v "mcnt").add (.int 8)))
            ((v "mcnt").add (.int 8)) (v "raw"))) }

private def genNurseryHeadroomCapDef : QntPureDef :=
  { name := "genNurseryHeadroomCap",
    params := [("mcnt", .int)],
    retTy := .int,
    body :=
      .letIn "sub"
        ((QntExpr.int 16).add ((QntExpr.int 4).mul (.call "isqrt" [v "mcnt"])))
        (QntExpr.ite ((v "sub").lt (.int 32)) (.int 32) (v "sub")) }

def immixPacingAndNurseryLayer : QntSpec.Mixin :=
  let mParam : QntParam :=
    { name := "newMature", ty := .int, domain := .setLit [.int 40, .int 200, .int 400] }
  let pParam : QntParam :=
    { name := "newPct", ty := .int, domain := .setLit [.int 50, .int 65, .int 80] }
  let mcntParam : QntParam :=
    { name := "mcnt", ty := .int, domain := .setLit [.int 40, .int 200, .int 400] }
  composeMixins
    [ QntSpec.addConsts
        [ { name := "MATURE_SECTIONS", value := .setLit [.int 0, .int 1, .int 2, .int 3] },
          { name := "SLAB_SLOTS", value := .setLit [.int 0, .int 1, .int 2, .int 3] } ],
      QntSpec.addPureDefs [isqrtDef, adaptiveMajorTriggerDef, genNurseryHeadroomCapDef],
      QntSpec.addInvariants
        [ { name := "inv_opp_half_release",
            expr := ((v "stranded_opp_half_bug").not).and
              (((v "released_claimed_half_bug").not).and
                ((v "opp_half_claimed").or
                  ((v "new_mat_opp_half_released").eq (v "new_mat_promoted_count")))) },
          { name := "inv_adaptive_major_trigger",
            expr := ((v "major_trigger").ge ((v "mature_count").add (.int 8))).and
              ((((v "eff_live_pct").lt (.int 80)).or ((v "mature_count").lt (.int 40))).or
                ((v "major_trigger").lt ((v "mature_count").mul (.int 2)))) },
          { name := "inv_sublinear_nursery_sizing",
            expr := ((v "linear_nursery_bloat_bug").not).and
              (((v "under_lower_bound_bug").not).and
                (((v "total_sections").ge (v "lower_bound_sections")).and
                  ((((v "mature_count").lt (.int 200)).or (v "explicit_live_pct")).or
                    ((v "nursery_free_sections").lt (v "mature_count"))))) } ],
      QntSpec.addActions
        [ { name := "safe_promote_new_mat",
            guards :=
              [ (v "opp_half_claimed").not,
                (v "new_mat_promoted_count").lt (.int 2) ],
            updates :=
              [ ("new_mat_promoted_count", (v "new_mat_promoted_count").add (.int 1)),
                ("new_mat_opp_half_released", (v "new_mat_opp_half_released").add (.int 1)),
                ("mature_count", (v "mature_count").add (.int 1)),
                ("major_trigger",
                  .call "adaptiveMajorTrigger" [(v "mature_count").add (.int 1), v "eff_live_pct"]) ] },
          { name := "safe_update_adaptive_trigger",
            params := [mParam, pParam],
            guards := [],
            updates :=
              [ ("mature_count", v "newMature"),
                ("eff_live_pct", v "newPct"),
                ("major_trigger", .call "adaptiveMajorTrigger" [v "newMature", v "newPct"]) ] },
          { name := "safe_resize_generational",
            params := [mcntParam],
            lets :=
              [ ("cap", .call "genNurseryHeadroomCap" [v "mcnt"]),
                ("lb", (v "mcnt").add (.int 8)),
                ("target", QntExpr.ite (((v "mcnt").add (v "cap")).ge (v "lb"))
                  ((v "mcnt").add (v "cap")) (v "lb")) ],
            guards := [(v "explicit_live_pct").not],
            updates :=
              [ ("mature_count", v "mcnt"),
                ("major_trigger", .call "adaptiveMajorTrigger" [v "mcnt", v "eff_live_pct"]),
                ("lower_bound_sections", v "lb"),
                ("nursery_free_sections", (v "target").sub (v "mcnt")),
                ("total_sections", v "target") ] } ],
      QntSpec.addVars
        [ { name := "new_mat_promoted_count", ty := .int, init := .int 0 },
          { name := "new_mat_opp_half_released", ty := .int, init := .int 0 },
          { name := "opp_half_claimed", ty := .bool, init := .bool false },
          { name := "released_claimed_half_bug", ty := .bool, init := .bool false },
          { name := "stranded_opp_half_bug", ty := .bool, init := .bool false },
          { name := "mature_count", ty := .int, init := .int 40 },
          { name := "eff_live_pct", ty := .int, init := .int 50 },
          { name := "major_trigger", ty := .int, init := .call "adaptiveMajorTrigger" [.int 40, .int 50] },
          { name := "explicit_live_pct", ty := .bool, init := .bool false },
          { name := "nursery_free_sections", ty := .int, init := .int 40 },
          { name := "lower_bound_sections", ty := .int, init := .int 48 },
          { name := "total_sections", ty := .int, init := .int 80 },
          { name := "linear_nursery_bloat_bug", ty := .bool, init := .bool false },
          { name := "under_lower_bound_bug", ty := .bool, init := .bool false } ] ]

def immixSelectiveEvacLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_selective_evac",
            expr := ((v "evac_during_marking_bug").not).and
              (((v "evac_promo_overlap_bug").not).and
                (((v "evac_hole_recycle_bug").not).and
                  (((v "dangling_pinned_ref_bug").not).and
                    ((((v "evac_set").intersect (v "promo_tail_set")).eq .emptySet).and
                      ((((v "evac_unlinked_and_freed").not).or
                        (((v "pinned_clean_ref_to_evac").not).or (v "pinned_ref_updated"))).and
                        ((v "dense_sections_copied").eq (.int 0))))))) } ],
      QntSpec.addActions
        [ { name := "safe_enter_marking",
            guards :=
              [ (v "major_phase").eq (.str "IDLE"),
                (v "evac_set").eq .emptySet ],
            updates := [("major_phase", .str "MARKING")] },
          { name := "safe_finish_marking_to_idle",
            guards := [(v "major_phase").eq (.str "MARKING")],
            updates :=
              [ ("major_phase", .str "IDLE"),
                ("pinned_clean_ref_to_evac", .bool true),
                ("pinned_ref_updated", .bool false),
                ("evac_unlinked_and_freed", .bool false) ] },
          { name := "safe_selective_evacuate",
            lets :=
              [ ("chosenEvac", .setLit [.int 2, .int 3]),
                ("chosenPromo", .setLit [.int 0]) ],
            guards :=
              [ (v "major_phase").eq (.str "IDLE"),
                ((v "chosenEvac").intersect (v "chosenPromo")).eq .emptySet ],
            updates :=
              [ ("evac_set", v "chosenEvac"),
                ("promo_tail_set", v "chosenPromo"),
                ("pinned_ref_updated", .bool true),
                ("evac_unlinked_and_freed", .bool true),
                ("dense_sections_copied", .int 0) ] } ],
      QntSpec.addVars
        [ { name := "major_phase", ty := .str, init := .str "IDLE" },
          { name := "evac_set", ty := .set .int, init := .emptySet },
          { name := "promo_tail_set", ty := .set .int, init := .emptySet },
          { name := "pinned_clean_ref_to_evac", ty := .bool, init := .bool true },
          { name := "pinned_ref_updated", ty := .bool, init := .bool false },
          { name := "evac_unlinked_and_freed", ty := .bool, init := .bool false },
          { name := "dense_sections_copied", ty := .int, init := .int 0 },
          { name := "evac_during_marking_bug", ty := .bool, init := .bool false },
          { name := "evac_promo_overlap_bug", ty := .bool, init := .bool false },
          { name := "evac_hole_recycle_bug", ty := .bool, init := .bool false },
          { name := "dangling_pinned_ref_bug", ty := .bool, init := .bool false } ] ]

def immixMediumSlabLayer : QntSpec.Mixin :=
  let slotParam : QntParam := { name := "slot", ty := .int, domain := v "SLAB_SLOTS" }
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_medium_slab",
            expr := ((v "slab_double_free_bug").not).and
              (((v "slab_munmap_live_bug").not).and
                (((v "slab_empty_leak_bug").not).and
                  ((v "chunk_mapped").or ((v "live_slots").eq .emptySet)))) } ],
      QntSpec.addActions
        [ { name := "safe_slab_alloc",
            params := [slotParam],
            guards := [(setContains (v "live_slots") (v "slot")).not],
            updates :=
              [ ("chunk_mapped", .bool true),
                ("chunk_cached_empty", .bool false),
                ("live_slots", (v "live_slots").union (.setLit [v "slot"])) ] },
          { name := "safe_slab_free",
            params := [slotParam],
            lets :=
              [ ("nextLive", (v "live_slots").exclude (.setLit [v "slot"])),
                ("nowEmpty", (v "nextLive").eq .emptySet) ],
            guards :=
              [ v "chunk_mapped",
                setContains (v "live_slots") (v "slot") ],
            updates :=
              [ ("live_slots", v "nextLive"),
                ("chunk_cached_empty", v "nowEmpty") ] },
          { name := "safe_slab_purge_empty",
            guards :=
              [ v "chunk_mapped",
                (v "live_slots").eq .emptySet,
                v "chunk_cached_empty" ],
            updates :=
              [ ("chunk_mapped", .bool false),
                ("chunk_cached_empty", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "chunk_mapped", ty := .bool, init := .bool false },
          { name := "chunk_cached_empty", ty := .bool, init := .bool false },
          { name := "live_slots", ty := .set .int, init := .emptySet },
          { name := "slab_double_free_bug", ty := .bool, init := .bool false },
          { name := "slab_munmap_live_bug", ty := .bool, init := .bool false },
          { name := "slab_empty_leak_bug", ty := .bool, init := .bool false } ] ]

def lxrImmixLayers : List (String × QntSpec.Mixin) :=
  [ ("immix_pacing_and_nursery", immixPacingAndNurseryLayer),
    ("immix_selective_evac", immixSelectiveEvacLayer),
    ("immix_medium_slab", immixMediumSlabLayer) ]

def immixEvacAndSlabSpec : QntSpec :=
  composeSpecByC4 lxrImmixLayers LxrImmixSuite.immixEvacAndSlab
    (QntSpec.empty "immix_evac_and_slab_contracts")

private def addBugMutant (mutName : String) (bugAction : QntAction) : QntSpec :=
  QntSpec.stack [QntSpec.renameModule mutName, QntSpec.addActions [bugAction]] immixEvacAndSlabSpec

def negImmixSkipOppRelease : QntSpec :=
  addBugMutant "neg_immix_skip_opp_release"
    { name := "bug_promote_without_opp_release",
      guards := [(v "new_mat_promoted_count").lt (.int 2)],
      updates :=
        [ ("new_mat_promoted_count", (v "new_mat_promoted_count").add (.int 1)),
          ("stranded_opp_half_bug", .bool true) ] }

def negImmixReleaseClaimedHalf : QntSpec :=
  addBugMutant "neg_immix_release_claimed_half"
    { name := "bug_release_claimed_half",
      guards := [],
      updates := [("opp_half_claimed", .bool true), ("released_claimed_half_bug", .bool true)] }

def negImmixEvacDuringMarking : QntSpec :=
  addBugMutant "neg_immix_evac_during_marking"
    { name := "bug_evac_during_marking",
      guards := [(v "major_phase").eq (.str "MARKING")],
      updates := [("evac_set", .setLit [.int 2]), ("evac_during_marking_bug", .bool true)] }

def negImmixEvacOverlapPromoTail : QntSpec :=
  addBugMutant "neg_immix_evac_overlap_promo_tail"
    { name := "bug_evac_overlap_promo_tail",
      guards := [(v "major_phase").eq (.str "IDLE")],
      updates :=
        [ ("evac_set", .setLit [.int 2]),
          ("promo_tail_set", .setLit [.int 2]),
          ("evac_promo_overlap_bug", .bool true) ] }

def negImmixEvacDirtyCardsOnly : QntSpec :=
  addBugMutant "neg_immix_evac_dirty_cards_only"
    { name := "bug_evac_dirty_cards_only",
      guards := [(v "major_phase").eq (.str "IDLE"), v "pinned_clean_ref_to_evac"],
      updates :=
        [ ("evac_set", .setLit [.int 2]),
          ("pinned_ref_updated", .bool false),
          ("evac_unlinked_and_freed", .bool true),
          ("dangling_pinned_ref_bug", .bool true) ] }

def negImmixLinearNurseryBloat : QntSpec :=
  addBugMutant "neg_immix_linear_nursery_bloat"
    { name := "bug_linear_nursery_bloat",
      guards := [],
      updates :=
        [ ("mature_count", .int 400),
          ("nursery_free_sections", .int 400),
          ("total_sections", .int 800),
          ("linear_nursery_bloat_bug", .bool true) ] }

def negImmixSlabDoubleFree : QntSpec :=
  addBugMutant "neg_immix_slab_double_free"
    { name := "bug_slab_double_free",
      params := [{ name := "slot", ty := .int, domain := v "SLAB_SLOTS" }],
      guards := [v "chunk_mapped", (setContains (v "live_slots") (v "slot")).not],
      updates := [("slab_double_free_bug", .bool true)] }

def negImmixSlabMunmapLive : QntSpec :=
  addBugMutant "neg_immix_slab_munmap_live"
    { name := "bug_slab_munmap_live",
      guards := [v "chunk_mapped", (v "live_slots").ne .emptySet],
      updates := [("chunk_mapped", .bool false), ("slab_munmap_live_bug", .bool true)] }

def negImmixSlabEmptyLeak : QntSpec :=
  addBugMutant "neg_immix_slab_empty_leak"
    { name := "bug_slab_empty_leak",
      guards := [v "chunk_mapped", (v "live_slots").eq .emptySet, v "chunk_cached_empty"],
      updates := [("slab_empty_leak_bug", .bool true)] }

def negImmixEvacHoleRecycle : QntSpec :=
  addBugMutant "neg_immix_evac_hole_recycle"
    { name := "bug_evac_hole_recycle",
      guards := [(v "major_phase").eq (.str "IDLE")],
      updates :=
        [ ("evac_set", .setLit [.int 2, .int 3]),
          ("promo_tail_set", .setLit [.int 0]),
          ("evac_hole_recycle_bug", .bool true) ] }

def immixEvacAndSlabProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := immixEvacAndSlabSpec
  mutants :=
    [ negImmixSkipOppRelease, negImmixReleaseClaimedHalf,
      negImmixEvacDuringMarking, negImmixEvacOverlapPromoTail,
      negImmixEvacDirtyCardsOnly, negImmixLinearNurseryBloat,
      negImmixSlabDoubleFree, negImmixSlabMunmapLive,
      negImmixSlabEmptyLeak, negImmixEvacHoleRecycle ]
  header :=
    "// AUTO-GENERATED BY `lake exe gambit-quint-emit` FROM `LeanPoo.Quint`.\n// Immix selective evacuation, adaptive pacing, nursery sizing & medium slabs (10 POO mutants)."

theorem immix_evac_slab_frames_sound :
    ∀ a ∈ immixEvacAndSlabSpec.actions, ∀ vr ∈ immixEvacAndSlabSpec.vars,
      vr.name ∈ a.updatedVars ∨ vr.name ∈ immixEvacAndSlabSpec.frameVars a :=
  fun a _ vr hv => frameVars_cover_all_vars immixEvacAndSlabSpec a vr hv

theorem immix_evac_slab_mutants_preserve_oracles :
    ∀ m ∈ immixEvacAndSlabProjection.mutants,
      m.vars = immixEvacAndSlabSpec.vars ∧ m.invariants = immixEvacAndSlabSpec.invariants := by
  intro m hm
  simp only [immixEvacAndSlabProjection, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

end Gambit.Common.PooQuintModernLxrImmix
