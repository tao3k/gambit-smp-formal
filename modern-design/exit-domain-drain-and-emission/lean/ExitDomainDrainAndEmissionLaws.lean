import PooContracts

/-! # Exit-Domain Drain & Emission-Pipe Algebra Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for exit-domain shutdown phases (unknown-callback custody
retention, live lookup-pin retention of the TSD key, zero-allocation absent lookup,
key retirement requiring cache + roster drain), emission-pipe chunk conservation
across arbitrary chunk lists, and `LeanPoo` `SmpProtocol` product composition.
Multi-actor interleavings live strictly in `exit_domain_drain_interleaving.qnt`
(Zero-Mirror separation). -/

namespace Gambit.ModernDesign.ExitDomainDrainAndEmission

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

/-- Unbounded exit-domain drain state over arbitrary lookup pins and pending callbacks. -/
structure ExitDrainState where
  phase         : Nat   -- 0..6: 0=active, 1=draining, 2=callbacks_done, 3=slot_detached, 4=data_freed, 5=receipt, 6=key_retired
  lookupPins    : Nat
  unknownActive : Bool
  slotAttached  : Bool
  tsdDataLive   : Bool
  keyLive       : Bool
  rosterDrained : Bool
  deriving DecidableEq, Repr

/-- Core exit-domain drain invariant across unbounded lookup pins:
    1. Unknown callback custody holds `phase ≤ 1`.
    2. Live lookup pins keep the key alive and hold `phase ≤ 2`.
    3. `phase ≥ 3` implies slot detached and zero lookup pins.
    4. `phase ≥ 4` implies TSD data freed.
    5. Key retirement (`keyLive = false`) requires `phase = 6 ∧ rosterDrained = true ∧ lookupPins = 0`. -/
def ExitDrainInv (s : ExitDrainState) : Prop :=
  (s.unknownActive = true → s.phase ≤ 1) ∧
  (s.lookupPins > 0 → s.keyLive = true ∧ s.phase ≤ 2) ∧
  (s.phase ≥ 3 → s.slotAttached = false ∧ s.lookupPins = 0) ∧
  (s.phase ≥ 4 → s.tsdDataLive = false) ∧
  (s.keyLive = false → s.phase = 6 ∧ s.rosterDrained = true ∧ s.lookupPins = 0)

/-- Any unknown callback or live lookup pin prevents premature key retirement
    for ALL unbounded lookup pin counts. -/
theorem live_lookup_and_unknown_prevent_key_retirement
    (s : ExitDrainState) (hInv : ExitDrainInv s) :
    (s.lookupPins > 0 → s.keyLive = true ∧ s.phase ≤ 2) ∧
    (s.unknownActive = true → s.phase ≤ 1 ∧ s.keyLive = true) := by
  rcases hInv with ⟨hUnk, hPin, _, _, hKey⟩
  refine ⟨hPin, ?_⟩
  intro hU
  have hP := hUnk hU
  refine ⟨hP, ?_⟩
  cases hk : s.keyLive with
  | true => rfl
  | false =>
    have ⟨h6, _, _⟩ := hKey hk
    omega

/-- Emission-pipe chunk algebra: concatenating emitted chunks across arbitrary
    bounded/unbounded batches preserves exact total payload byte length (conservation law). -/
def totalEmittedBytes (chunks : List Nat) : Nat :=
  chunks.foldl (· + ·) 0

theorem emission_pipe_chunk_conservation (a b : List Nat) :
    totalEmittedBytes (a ++ b) = totalEmittedBytes a + totalEmittedBytes b := by
  have hGen : ∀ (xs : List Nat) (acc : Nat),
      xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + x), ih x]
      omega
  unfold totalEmittedBytes
  rw [List.foldl_append, hGen b]

/-- Actions for the `LeanPoo` `SmpProtocol` over `ExitDrainState`. -/
inductive ExitDrainAct where
  | pinLookup
  | unpinLookup
  | detachSlot
  | freeTsdData
  | retireKey
  deriving DecidableEq

def exitStep (s : ExitDrainState) : ExitDrainAct → ExitDrainState
  | .pinLookup   => { s with lookupPins := s.lookupPins + 1 }
  | .unpinLookup => { s with lookupPins := s.lookupPins - 1 }
  | .detachSlot  => { s with phase := 3, slotAttached := false }
  | .freeTsdData => { s with phase := 4, tsdDataLive := false }
  | .retireKey   => { s with phase := 6, keyLive := false, rosterDrained := true }

def exitAuth (s : ExitDrainState) : ExitDrainAct → Prop
  | .pinLookup   => s.phase ≤ 2 ∧ s.keyLive = true
  | .unpinLookup => s.lookupPins > 0
  | .detachSlot  => s.phase = 2 ∧ s.lookupPins = 0 ∧ s.unknownActive = false ∧ s.keyLive = true
  | .freeTsdData => s.phase = 3 ∧ s.slotAttached = false ∧ s.lookupPins = 0 ∧ s.unknownActive = false ∧ s.keyLive = true
  | .retireKey   => s.phase = 5 ∧ s.slotAttached = false ∧ s.tsdDataLive = false ∧ s.lookupPins = 0 ∧ s.unknownActive = false

@[instance_reducible]
def exitDrainProtocol : SmpProtocol ExitDrainState ExitDrainAct where
  inv := ExitDrainInv
  authorized := exitAuth
  transition s a s' := s' = exitStep s a
  step_sound := by
    intro s a s' hInv hAuth hEq
    subst hEq
    rcases hInv with ⟨hUnk, hPin, hP3, hP4, hKey⟩
    cases a with
    | pinLookup =>
      rcases hAuth with ⟨hP2, hK⟩
      simp only [exitStep, ExitDrainInv]
      refine ⟨hUnk, fun _ => ⟨hK, hP2⟩, fun h3 => by omega, fun h4 => by omega, fun hKF => by rw [hK] at hKF; cases hKF⟩
    | unpinLookup =>
      simp only [exitStep, ExitDrainInv]
      refine ⟨hUnk, fun hPos => hPin (by omega), fun h3 => ⟨(hP3 h3).1, by have := (hP3 h3).2; omega⟩, hP4, ?_⟩
      intro hKF
      have ⟨h6, hR, hZ⟩ := hKey hKF
      exact ⟨h6, hR, by omega⟩
    | detachSlot =>
      rcases hAuth with ⟨_, hZ, hNU, hK⟩
      simp only [exitStep, ExitDrainInv]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hU; rw [hNU] at hU; cases hU
      · intro hPos; omega
      · intro _; exact ⟨trivial, hZ⟩
      · intro h4; omega
      · intro hKF; rw [hK] at hKF; cases hKF
    | freeTsdData =>
      rcases hAuth with ⟨_, hSA, hZ, hNU, hK⟩
      simp only [exitStep, ExitDrainInv]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hU; rw [hNU] at hU; cases hU
      · intro hPos; omega
      · intro _; exact ⟨hSA, hZ⟩
      · intro _; trivial
      · intro hKF; rw [hK] at hKF; cases hKF
    | retireKey =>
      rcases hAuth with ⟨_, hSA, hTD, hZ, hNU⟩
      simp only [exitStep, ExitDrainInv]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hU; rw [hNU] at hU; cases hU
      · intro hPos; omega
      · intro _; exact ⟨hSA, hZ⟩
      · intro _; exact hTD
      · intro _; exact ⟨trivial, trivial, hZ⟩

/-- `LeanPoo` product composition: two independent exit domains running concurrently
    preserve their joint `ExitDrainInv` across arbitrary unbounded interleaved traces. -/
theorem exit_domain_product_trace_sound
    {s0 sN : ExitDrainState × ExitDrainState}
    {tr : List (ExitDrainAct ⊕ ExitDrainAct)}
    (hInit : ExitDrainInv s0.1 ∧ ExitDrainInv s0.2)
    (hTr : AuthorizedTrace (exitDrainProtocol.product exitDrainProtocol).toEffectSystem s0 tr sN) :
    ExitDrainInv sN.1 ∧ ExitDrainInv sN.2 :=
  SmpProtocol.product_trace_sound exitDrainProtocol exitDrainProtocol hInit hTr

end Gambit.ModernDesign.ExitDomainDrainAndEmission
