import PooContracts

/-! # Lazy Split & Node Pool Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for lazy continuation splitting (`LazySplit`) composed
with node-pool storage custody (`NodePool`) via `LeanPoo` `SmpProtocol.product`:
1. Copy publication ordering: `copyReady → copyInited → copyAllocated → splitClaimed`,
   and `splitCommitted → copyReady ∧ ¬aborted`.
2. Descriptor retirement discipline: descriptor retirement requires all `n` task roots
   retired (`retiredRoots = taskRoots`) and zero active GC scan (`gcScanning = false`).
3. Node-pool conservation: `activeNodes + freeNodes = poolCap` for arbitrary `poolCap : Nat`,
   and pool teardown requires `activeNodes = 0`.
4. `SmpProtocol.product` trace soundness and `LeanPoo.Proof.Reuse` patch preservation.

Finite-state interleavings live strictly in `lazy_split_node_pool_interleaving.qnt`. -/

namespace Gambit.ModernDesign.LazySplitAndNodePool

open Gambit.PooContracts
open LeanPoo.Functional.Transformation
open LeanPoo.Proof

structure LazySplitState where
  taskRoots     : Nat
  retiredRoots  : Nat
  splitClaimed  : Bool
  copyAllocated : Bool
  copyInited    : Bool
  copyReady     : Bool
  splitCommitted : Bool
  aborted       : Bool
  gcScanning    : Bool
  descRetired   : Bool

def LazySplitInv (s : LazySplitState) : Prop :=
  s.retiredRoots ≤ s.taskRoots ∧
  (s.copyAllocated = true → s.splitClaimed = true) ∧
  (s.copyInited = true → s.copyAllocated = true) ∧
  (s.copyReady = true → s.copyInited = true ∧ s.aborted = false) ∧
  (s.splitCommitted = true → s.copyReady = true ∧ s.aborted = false) ∧
  (s.descRetired = true → s.retiredRoots = s.taskRoots ∧ s.gcScanning = false)

inductive LazySplitAct where
  | claimSplit
  | allocateCopy
  | initCopy
  | publishReady
  | commitSplit
  | abortPrivate
  | beginScan
  | endScan
  | retireRoot
  | retireDesc
  deriving DecidableEq, Repr

def lazySplitStep (s : LazySplitState) : LazySplitAct → LazySplitState
  | .claimSplit => { s with splitClaimed := true }
  | .allocateCopy => if s.splitClaimed then { s with copyAllocated := true } else s
  | .initCopy => if s.copyAllocated then { s with copyInited := true } else s
  | .publishReady =>
      if s.copyInited && !s.aborted then { s with copyReady := true } else s
  | .commitSplit =>
      if s.copyReady && !s.aborted then { s with splitCommitted := true } else s
  | .abortPrivate =>
      if !s.copyReady && !s.splitCommitted then { s with aborted := true } else s
  | .beginScan => if !s.descRetired then { s with gcScanning := true } else s
  | .endScan => { s with gcScanning := false }
  | .retireRoot =>
      if s.retiredRoots < s.taskRoots then { s with retiredRoots := s.retiredRoots + 1 } else s
  | .retireDesc =>
      if s.retiredRoots = s.taskRoots && !s.gcScanning then { s with descRetired := true } else s

@[instance_reducible]
def lazySplitProtocol : SmpProtocol LazySplitState LazySplitAct where
  inv := LazySplitInv
  authorized := fun s a =>
    match a with
    | .claimSplit => True
    | .allocateCopy => s.splitClaimed = true
    | .initCopy => s.copyAllocated = true
    | .publishReady => s.copyInited = true ∧ s.aborted = false
    | .commitSplit => s.copyReady = true ∧ s.aborted = false
    | .abortPrivate => s.copyReady = false ∧ s.splitCommitted = false
    | .beginScan => s.descRetired = false
    | .endScan => True
    | .retireRoot => s.retiredRoots < s.taskRoots
    | .retireDesc => s.retiredRoots = s.taskRoots ∧ s.gcScanning = false
  transition s a s' := s' = lazySplitStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hR, hA, hI, hP, hC, hD⟩
    cases a <;> dsimp [lazySplitStep, LazySplitInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

structure NodePoolState where
  poolCap     : Nat
  activeNodes : Nat
  freeNodes   : Nat
  tornDown    : Bool

def NodePoolInv (s : NodePoolState) : Prop :=
  s.activeNodes + s.freeNodes = s.poolCap ∧
  (s.tornDown = true → s.activeNodes = 0)

inductive NodePoolAct where
  | allocNode
  | releaseNode
  | tearDown
  deriving DecidableEq, Repr

def nodePoolStep (s : NodePoolState) : NodePoolAct → NodePoolState
  | .allocNode =>
      if !s.tornDown && s.freeNodes > 0 then
        { s with activeNodes := s.activeNodes + 1, freeNodes := s.freeNodes - 1 }
      else s
  | .releaseNode =>
      if s.activeNodes > 0 then
        { s with activeNodes := s.activeNodes - 1, freeNodes := s.freeNodes + 1 }
      else s
  | .tearDown =>
      if s.activeNodes = 0 then { s with tornDown := true } else s

@[instance_reducible]
def nodePoolProtocol : SmpProtocol NodePoolState NodePoolAct where
  inv := NodePoolInv
  authorized := fun s a =>
    match a with
    | .allocNode => s.tornDown = false ∧ s.freeNodes > 0
    | .releaseNode => s.activeNodes > 0
    | .tearDown => s.activeNodes = 0
  transition s a s' := s' = nodePoolStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hSum, hTd⟩
    cases a <;> dsimp [nodePoolStep, NodePoolInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

@[instance_reducible]
def jointSplitPoolProtocol := SmpProtocol.product lazySplitProtocol nodePoolProtocol

theorem lazy_split_node_pool_product_trace_sound
    (nRoots cap : Nat)
    {s1 : LazySplitState × NodePoolState}
    {tr : List (LazySplitAct ⊕ NodePoolAct)}
    (hTr : AuthorizedTrace jointSplitPoolProtocol.toEffectSystem
      ({ taskRoots := nRoots, retiredRoots := 0, splitClaimed := false,
         copyAllocated := false, copyInited := false, copyReady := false,
         splitCommitted := false, aborted := false, gcScanning := false,
         descRetired := false },
       { poolCap := cap, activeNodes := 0, freeNodes := cap, tornDown := false })
      tr s1) :
    LazySplitInv s1.1 ∧ NodePoolInv s1.2 := by
  have hInit : LazySplitInv
      { taskRoots := nRoots, retiredRoots := 0, splitClaimed := false,
        copyAllocated := false, copyInited := false, copyReady := false,
        splitCommitted := false, aborted := false, gcScanning := false,
        descRetired := false } ∧
      NodePoolInv { poolCap := cap, activeNodes := 0, freeNodes := cap, tornDown := false } := by
    refine ⟨⟨Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩, ⟨by simp, ?_⟩⟩ <;> simp
  exact SmpProtocol.product_trace_sound lazySplitProtocol nodePoolProtocol hInit hTr

theorem lazy_split_registry_patch_preserves_certificate
    {Key : Type} {Value : Key → Type} [DecidableEq Key]
    (keys : List Key) (invs : ∀ k, Value k → Prop)
    (obj : ProofObject Key Value)
    (hObls : obj.obligations = registryObligations keys invs)
    (hCert : Certificate obj) (kPatch : Key) (nextVal : Value kPatch)
    (hNext : invs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate keys invs obj hObls hCert kPatch nextVal hNext

end Gambit.ModernDesign.LazySplitAndNodePool
