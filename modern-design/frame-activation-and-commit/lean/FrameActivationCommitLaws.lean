import PooContracts

/-! # Frame Activation & Split Commit Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for frame activation, split commit, and GC forwarding
(`FrameCommit` + `FrameActivation`):
1. Single return grant: `localGrants + remoteGrants ≤ 1`, and once split commit
   decides (`decision = .committed`), `localGrants = 0`.
2. Root custody conservation: `sourceRoot + destRoot ≥ 1 ∧ childRoot = 1`.
3. Single copy bound across arbitrary GC forwarding cycles (`copyOps ≤ 1`).
4. Runtime vs GC forwarding mutual exclusion (`runtimeGate = true → ¬ gcForwarding`),
   and relocation updates private copy revision to match current revision.
5. `LeanPoo` `SmpProtocol.product` composition with an independent domain reset gate.

Finite-state interleavings live strictly in `frame_activation_commit_interleaving.qnt`. -/

namespace Gambit.ModernDesign.FrameActivationAndCommit

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

inductive SplitDecision where
  | undecided
  | aborted
  | committed
  deriving DecidableEq, Repr

structure FrameCommitState where
  runtimeGate  : Bool
  gcActive     : Bool
  sourceRoot   : Nat
  destRoot     : Nat
  childRoot    : Nat
  copyOps      : Nat
  copyRev      : Nat
  revision     : Nat
  localGrants  : Nat
  remoteGrants : Nat
  decision     : SplitDecision

def FrameCommitInv (s : FrameCommitState) : Prop :=
  !(s.runtimeGate && s.gcActive) ∧
  s.sourceRoot + s.destRoot ≥ 1 ∧
  s.childRoot = 1 ∧
  s.copyOps ≤ 1 ∧
  s.localGrants + s.remoteGrants ≤ 1 ∧
  (s.decision = .committed → s.localGrants = 0) ∧
  (s.copyOps = 1 → s.copyRev = s.revision)

inductive FrameCommitAct where
  | enterRuntime
  | leaveRuntime
  | allocateCopy
  | commitSplit
  | abortSplit
  | grantLocal
  | grantRemote
  | enterGc
  | forwardGc
  | leaveGc
  deriving DecidableEq, Repr

def frameCommitStep (s : FrameCommitState) : FrameCommitAct → FrameCommitState
  | .enterRuntime =>
      if !s.gcActive then { s with runtimeGate := true } else s
  | .leaveRuntime => { s with runtimeGate := false }
  | .allocateCopy =>
      if s.runtimeGate && s.copyOps = 0 then
        { s with copyOps := 1, copyRev := s.revision, destRoot := 1 }
      else s
  | .commitSplit =>
      if s.runtimeGate && s.copyOps = 1 && s.localGrants = 0 && s.decision = .undecided then
        { s with decision := .committed }
      else s
  | .abortSplit =>
      if s.runtimeGate && s.decision = .undecided then
        { s with decision := .aborted }
      else s
  | .grantLocal =>
      if s.runtimeGate && s.decision ≠ .committed && s.localGrants + s.remoteGrants = 0 then
        { s with localGrants := 1 }
      else s
  | .grantRemote =>
      if s.runtimeGate && s.decision = .committed && s.localGrants + s.remoteGrants = 0 then
        { s with remoteGrants := 1 }
      else s
  | .enterGc =>
      if !s.runtimeGate then { s with gcActive := true } else s
  | .forwardGc =>
      if s.gcActive then
        { s with revision := s.revision + 1
               , copyRev := if s.copyOps = 1 then s.revision + 1 else s.copyRev }
      else s
  | .leaveGc => { s with gcActive := false }

@[instance_reducible]
def frameCommitProtocol : SmpProtocol FrameCommitState FrameCommitAct where
  inv := FrameCommitInv
  authorized := fun s a =>
    match a with
    | .enterRuntime => s.gcActive = false
    | .leaveRuntime => true
    | .allocateCopy => s.runtimeGate = true ∧ s.copyOps = 0
    | .commitSplit =>
        s.runtimeGate = true ∧ s.copyOps = 1 ∧ s.localGrants = 0 ∧ s.decision = .undecided
    | .abortSplit => s.runtimeGate = true ∧ s.decision = .undecided
    | .grantLocal =>
        s.runtimeGate = true ∧ s.decision ≠ .committed ∧ s.localGrants + s.remoteGrants = 0
    | .grantRemote =>
        s.runtimeGate = true ∧ s.decision = .committed ∧ s.localGrants + s.remoteGrants = 0
    | .enterGc => s.runtimeGate = false
    | .forwardGc => s.gcActive = true
    | .leaveGc => true
  transition s a s' := s' = frameCommitStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hExcl, hRoots, hChild, hCopy, hGrant, hNoLoc, hRev⟩
    cases a <;> dsimp [frameCommitStep, FrameCommitInv] at hG ⊢ <;>
      (try rcases hG with ⟨h1, h2⟩) <;> simp_all <;>
      (repeat' apply And.intro) <;> (try intro h) <;> (try simp_all) <;> try omega

structure DomainResetState where
  epoch : Nat
  closed : Bool

def DomainResetInv (s : DomainResetState) : Prop := s.epoch ≥ 0

@[instance_reducible]
def domainResetProtocol : SmpProtocol DomainResetState Unit where
  inv := DomainResetInv
  authorized _ _ := true
  transition s _ s' := s' = { epoch := s.epoch + 1, closed := false }
  step_sound := by
    intro _ _ _ _ _ hEq; subst hEq; simp [DomainResetInv]

theorem frame_commit_single_grant_and_single_copy
    {s0 s1 : FrameCommitState} {tr : List FrameCommitAct}
    (hInit : FrameCommitInv s0)
    (hTr : AuthorizedTrace frameCommitProtocol.toEffectSystem s0 tr s1) :
    s1.localGrants + s1.remoteGrants ≤ 1 ∧
    s1.copyOps ≤ 1 ∧
    (s1.decision = .committed → s1.localGrants = 0) ∧
    s1.sourceRoot + s1.destRoot ≥ 1 ∧ s1.childRoot = 1 := by
  have hInv := frameCommitProtocol.trace_sound hInit hTr
  rcases hInv with ⟨_, hR, hC, hCp, hG, hNL, _⟩
  exact ⟨hG, hCp, hNL, hR, hC⟩

theorem frame_commit_and_domain_reset_product_sound
    {p0 p1 : FrameCommitState × DomainResetState}
    {tr : List (Sum FrameCommitAct Unit)}
    (hInit : FrameCommitInv p0.1 ∧ DomainResetInv p0.2)
    (hTr : AuthorizedTrace (SmpProtocol.product frameCommitProtocol domainResetProtocol).toEffectSystem
      p0 tr p1) :
    FrameCommitInv p1.1 ∧ DomainResetInv p1.2 :=
  (SmpProtocol.product frameCommitProtocol domainResetProtocol).trace_sound hInit hTr

end Gambit.ModernDesign.FrameActivationAndCommit
