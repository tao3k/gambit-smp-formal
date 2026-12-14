import PooContracts
import PooObjectSystem
import UnifiedSurfaceCoverage

/-!
  Modern Design instantiation of the top-level `GambitCommon` LeanPoo bug-class
  object system (`UnifiedSurfaceCoverage`).

  Demonstrates zero-boilerplate reuse of all 6 systemic SMP bug classes directly
  from `common/lean/` for Modern Design (one-shot continuations, bootstrap/host
  admission, split-refcount/Immix-slab, asymmetric GC handshake, reactor signal/fork
  boundary, and per-domain nursery / Chase-Lev worker deque).
-/

namespace Gambit.ModernDesign.ModernSurfaceReuse

open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open Gambit.PooContracts
open Gambit.PooObjectSystem
open Gambit.Common.AtomicLifecycleClasses
open Gambit.Common.IsolationAndBoundaryClasses
open Gambit.Common.UnifiedSurfaceCoverage

/-- One-line LeanPoo `Proof.Reuse` transport for Modern Design across all 6
    top-level systemic SMP bug classes. -/
theorem modern_surface_class_patch_preserves_certificate
    (obj : ProofObject SmpBugClass SmpBugClassState)
    (hObls : obj.obligations = unifiedSurfaceObligations)
    (cert : Certificate obj)
    (cPatch : SmpBugClass) (nextVal : SmpBugClassState cPatch)
    (hNextInv : smpBugClassInv cPatch nextVal) :
    Certificate (append obj (Patch.set cPatch nextVal)) :=
  unified_surface_patch_preserves_certificate obj hObls cert cPatch nextVal hNextInv

/-- Modern Design inherits the joint atomic-lifecycle product protocol
    (`SRFI-226 one-shot claim × bootstrap/admission once-init × split-refcount drain`)
    in ONE line from `GambitCommon`. -/
theorem modern_atomic_lifecycle_inherited_trace_sound
    {s0 s1 : (SingleWinnerState × OnceInitState) × RefcountDrainState}
    {tr : List ((SingleWinnerEffect ⊕ OnceInitEffect) ⊕ RefcountDrainEffect)}
    (hInit : (singleWinnerInv s0.1.1 ∧ onceInitInv s0.1.2) ∧ refcountDrainInv s0.2)
    (hTr : AuthorizedTrace jointAtomicLifecycleProtocol.toEffectSystem s0 tr s1) :
    (singleWinnerInv s1.1.1 ∧ onceInitInv s1.1.2) ∧ refcountDrainInv s1.2 :=
  joint_atomic_lifecycle_trace_sound hInit hTr

/-- Modern Design inherits the joint isolation/boundary product protocol
    (`asymmetric GC handshake × reactor signal/fork × per-domain nursery`)
    in ONE line from `GambitCommon`. -/
theorem modern_isolation_boundary_inherited_trace_sound
    {s0 s1 : (LeafSafepointState × SignalForkState) × PerOwnerState}
    {tr : List ((LeafSafepointEffect ⊕ SignalForkEffect) ⊕ PerOwnerEffect)}
    (hInit : (leafSafepointInv s0.1.1 ∧ signalForkInv s0.1.2) ∧ perOwnerInv s0.2)
    (hTr : AuthorizedTrace jointIsolationBoundaryProtocol.toEffectSystem s0 tr s1) :
    (leafSafepointInv s1.1.1 ∧ signalForkInv s1.1.2) ∧ perOwnerInv s1.2 :=
  joint_isolation_boundary_trace_sound hInit hTr

/-- Every top-level SMP bug class has concrete verified coverage on `modernDesign`. -/
theorem modern_design_all_six_bug_classes_covered :
    ∀ c : SmpBugClass, (trackInstances .modernDesign c).length > 0 :=
  fun c => every_bug_class_covered_on_both_tracks .modernDesign c

end Gambit.ModernDesign.ModernSurfaceReuse
