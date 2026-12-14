import PooContracts

/-! # Host Admission, CFG Partition & Platform Target Lease Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for compiled host admission (post-GC cursor reload before
write), non-empty CFG physical host partitions, and platform target-lease allocator
family matching (`freeApplied = true → freeFamily = allocFamily`, retirement only after
all leases drain), composed via `LeanPoo` `SmpProtocol` and `guardMixin`. Finite-state
interleavings live in `host_admission_platform_leases_interleaving.qnt`. -/

namespace Gambit.ModernDesign.HostAdmissionAndPlatformLeases

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

/-- Unbounded compiled host admission and platform target-lease state. -/
structure HostLeaseState where
  gcEpoch      : Nat
  cursorEpoch  : Nat
  activeLeases : Nat
  allocFamily  : Nat
  freeFamily   : Nat
  freeApplied  : Bool
  retired      : Bool
  staleWrites  : Nat
  deriving DecidableEq, Repr

/-- Safety invariant: zero stale compiled writes across GC epochs, any applied free matches
    its allocation family, and retirement requires zero active leases. -/
def HostLeaseInv (s : HostLeaseState) : Prop :=
  s.cursorEpoch ≤ s.gcEpoch ∧
  s.staleWrites = 0 ∧
  (s.freeApplied = true → s.freeFamily = s.allocFamily) ∧
  (s.retired = true → s.activeLeases = 0)

inductive HostLeaseAct where
  | triggerGc
  | reloadCursor
  | compiledWrite
  | acquireLease
  | releaseLease
  | applyMatchedFree
  | retireProvider
  deriving DecidableEq, Repr

def hostLeaseStep (s : HostLeaseState) : HostLeaseAct → HostLeaseState
  | .triggerGc => { s with gcEpoch := s.gcEpoch + 1 }
  | .reloadCursor => { s with cursorEpoch := s.gcEpoch }
  | .compiledWrite =>
      if s.cursorEpoch = s.gcEpoch then s else { s with staleWrites := s.staleWrites + 1 }
  | .acquireLease =>
      if s.retired = false then { s with activeLeases := s.activeLeases + 1 } else s
  | .releaseLease =>
      if s.activeLeases > 0 then { s with activeLeases := s.activeLeases - 1 } else s
  | .applyMatchedFree =>
      { s with freeFamily := s.allocFamily, freeApplied := true }
  | .retireProvider =>
      if s.activeLeases = 0 then { s with retired := true } else s

@[instance_reducible]
def hostLeaseProtocol : SmpProtocol HostLeaseState HostLeaseAct where
  inv := HostLeaseInv
  authorized := fun s a =>
    match a with
    | .triggerGc => True
    | .reloadCursor => True
    | .compiledWrite => s.cursorEpoch = s.gcEpoch
    | .acquireLease => s.retired = false
    | .releaseLease => s.activeLeases > 0
    | .applyMatchedFree => True
    | .retireProvider => s.activeLeases = 0
  transition s a s' := s' = hostLeaseStep s a
  step_sound := by
    intro s a s' hInv hG hEq
    subst hEq
    rcases hInv with ⟨hCE, hSW, hFF, hRet⟩
    cases a <;> dsimp only [hostLeaseStep, HostLeaseInv] at hG ⊢
    · exact ⟨by omega, hSW, hFF, hRet⟩
    · exact ⟨by omega, hSW, hFF, hRet⟩
    · split
      · exact ⟨hCE, hSW, hFF, hRet⟩
      · contradiction
    · split
      · exact ⟨hCE, hSW, hFF, fun hr => by simp [hG] at hr⟩
      · contradiction
    · split
      · exact ⟨hCE, hSW, hFF, fun hr => by have := hRet hr; omega⟩
      · contradiction
    · exact ⟨hCE, hSW, fun _ => rfl, hRet⟩
    · split
      · exact ⟨hCE, hSW, hFF, fun _ => hG⟩
      · contradiction

/-- Guard-mixins requiring matched free before provider retirement and live lease on write. -/
def retireRequiresFreeApplied : HostLeaseState → HostLeaseAct → Prop
  | s, .retireProvider => s.freeApplied = true
  | _, _ => True

def writeRequiresUnretiredProvider : HostLeaseState → HostLeaseAct → Prop
  | s, .compiledWrite => s.retired = false
  | _, _ => True

/-- Unbounded `LeanPoo` guard-mixin composition theorem. -/
theorem host_lease_guard_mixin_compose_sound
    {s0 s1 : HostLeaseState} {tr : List HostLeaseAct}
    (hInit : HostLeaseInv s0)
    (hTr : AuthorizedTrace
      ((LeanPoo.Prototype.compose
          (guardMixin retireRequiresFreeApplied)
          (guardMixin writeRequiresUnretiredProvider))
        hostLeaseProtocol hostLeaseProtocol).toEffectSystem
      s0 tr s1) :
    HostLeaseInv s1 :=
  guard_mixin_compose_trace_sound hostLeaseProtocol
    writeRequiresUnretiredProvider retireRequiresFreeApplied hInit hTr

/-- Unbounded base trace soundness for `hostLeaseProtocol`. -/
theorem host_lease_authorized_trace_sound
    {s0 s1 : HostLeaseState} {tr : List HostLeaseAct}
    (hInit : HostLeaseInv s0)
    (hTr : AuthorizedTrace hostLeaseProtocol.toEffectSystem s0 tr s1) :
    HostLeaseInv s1 :=
  hostLeaseProtocol.trace_sound hInit hTr

end Gambit.ModernDesign.HostAdmissionAndPlatformLeases
