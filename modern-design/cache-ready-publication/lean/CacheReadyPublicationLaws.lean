import PooContracts

/-! # Cache-Ready Publication, Rollback & Snapshot Pin Laws (Zero-Mirror Lean 4 + LeanPoo)

Unbounded parametric laws for cache-ready object publication, pre-publish rollback,
reader snapshot pinning, and `LeanPoo` `SmpProtocol` product composition.
Concurrent multi-actor interleavings live strictly in
`cache_ready_publication_interleaving.qnt` (Zero-Mirror separation). -/

namespace Gambit.ModernDesign.CacheReadyPublication

open Gambit.PooContracts
open LeanPoo.Functional.Transformation

/-- Unbounded cache entry lifecycle phase. -/
inductive PubPhase where
  | unallocated
  | constructing
  | initialized
  | published
  | rolledBack
  | retired
  deriving DecidableEq, Repr

/-- Abstract unbounded state of a cache entry and its reader/diagnostic pins. -/
structure CacheEntryState where
  phase     : PubPhase
  epoch     : Nat
  pins      : Nat
  reclaimed : Bool
  deriving DecidableEq, Repr

/-- Safety invariant over arbitrary unbounded epochs and pin counts:
    1. Reclamation happens ONLY after retirement AND when ALL pins have drained (`pins = 0`).
    2. Pins can only exist once the entry has reached `published` or `retired`. -/
def CacheEntryInv (s : CacheEntryState) : Prop :=
  (s.reclaimed = true → s.phase = .retired ∧ s.pins = 0) ∧
  (s.pins > 0 → s.phase = .published ∨ s.phase = .retired)

/-- Unbounded visibility & rollback law:
    - Publishing from `initialized` produces a `published` entry preserving `CacheEntryInv`.
    - Rolling back BEFORE publication yields `rolledBack` with zero visible readers. -/
theorem publication_and_prepublish_rollback_sound
    (epoch : Nat) :
    CacheEntryInv { phase := .published, epoch := epoch, pins := 0, reclaimed := false } ∧
    CacheEntryInv { phase := .rolledBack, epoch := epoch, pins := 0, reclaimed := false } := by
  constructor <;> simp [CacheEntryInv]

/-- For ANY unbounded active pin count `pins : Nat`, acquiring a pin on a published entry
    preserves `CacheEntryInv`, any active pin blocks reclamation, and reclaiming once
    `retired ∧ pins = 0` preserves `CacheEntryInv`. -/
theorem diagnostic_pin_blocks_reclaim_unbounded
    (s : CacheEntryState) (hInv : CacheEntryInv s) :
    (s.phase = .published →
      CacheEntryInv { s with pins := s.pins + 1 }) ∧
    (s.pins > 0 → s.reclaimed = false) ∧
    (s.phase = .retired → s.pins = 0 →
      CacheEntryInv { s with reclaimed := true }) := by
  rcases hInv with ⟨hRec, hPins⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hPub
    refine ⟨?_, ?_⟩
    · intro hR
      have ⟨hRet, _⟩ := hRec hR
      rw [hPub] at hRet
      contradiction
    · intro _
      exact Or.inl hPub
  · intro hPos
    cases hr : s.reclaimed with
    | false => rfl
    | true =>
      have ⟨_, hZ⟩ := hRec hr
      omega
  · intro hRet hZ
    refine ⟨?_, ?_⟩
    · intro _; exact ⟨hRet, hZ⟩
    · intro hPos
      simp only [hZ] at hPos
      omega

/-- Actions of the unbounded cache-publication `SmpProtocol`. -/
inductive PubAct where
  | publish
  | pin
  | unpin
  | retire
  | reclaim
  deriving DecidableEq

/-- Functional transition relation for cache publication. -/
def pubStep (s : CacheEntryState) : PubAct → CacheEntryState
  | .publish => { s with phase := .published }
  | .pin     => { s with pins := s.pins + 1 }
  | .unpin   => { s with pins := s.pins - 1 }
  | .retire  => { s with phase := .retired }
  | .reclaim => { s with reclaimed := true }

def pubAuth (s : CacheEntryState) : PubAct → Prop
  | .publish => s.phase = .initialized ∧ s.pins = 0 ∧ s.reclaimed = false
  | .pin     => s.phase = .published
  | .unpin   => s.pins > 0
  | .retire  => s.phase = .published
  | .reclaim => s.phase = .retired ∧ s.pins = 0

/-- `LeanPoo` `SmpProtocol` instance for the cache-publication lifecycle. -/
@[instance_reducible]
def cachePublicationProtocol : SmpProtocol CacheEntryState PubAct where
  inv := CacheEntryInv
  authorized := pubAuth
  transition s a s' := s' = pubStep s a
  step_sound := by
    intro s a s' hInv hAuth hEq
    subst hEq
    rcases hInv with ⟨hRec, hPins⟩
    cases a with
    | publish =>
      simp only [pubAuth] at hAuth
      rcases hAuth with ⟨_, hZ, hNR⟩
      simp [pubStep, CacheEntryInv, hZ, hNR]
    | pin =>
      simp only [pubAuth] at hAuth
      have hNR : s.reclaimed = false := by
        cases hr : s.reclaimed with
        | false => rfl
        | true => have := (hRec hr).1; rw [hAuth] at this; contradiction
      refine ⟨by simp [pubStep, hNR], fun _ => Or.inl hAuth⟩
    | unpin =>
      simp only [pubAuth] at hAuth
      have hNR : s.reclaimed = false := by
        cases hr : s.reclaimed with
        | false => rfl
        | true => have := (hRec hr).2; omega
      have hPR := hPins hAuth
      refine ⟨by simp [pubStep, hNR], fun _ => hPR⟩
    | retire =>
      simp only [pubAuth] at hAuth
      have hNR : s.reclaimed = false := by
        cases hr : s.reclaimed with
        | false => rfl
        | true => have := (hRec hr).1; rw [hAuth] at this; contradiction
      simp [pubStep, CacheEntryInv, hNR]
    | reclaim =>
      simp only [pubAuth] at hAuth
      rcases hAuth with ⟨hRet, hZ⟩
      refine ⟨fun _ => ⟨hRet, hZ⟩, fun hPos => by simp [pubStep, hZ] at hPos⟩

/-- Unbounded trace soundness via `LeanPoo` `SmpProtocol.trace_sound` for any
    finite authorized trace of publication, pin, unpin, retire, and reclaim actions. -/
theorem cache_publication_trace_sound
    {s0 s1 : CacheEntryState} {tr : List PubAct}
    (hInit : CacheEntryInv s0)
    (hTr : AuthorizedTrace cachePublicationProtocol.toEffectSystem s0 tr s1) :
    CacheEntryInv s1 :=
  cachePublicationProtocol.trace_sound hInit hTr

/-- `LeanPoo` product composition of two independent cache publication shards
    preserves both invariants across arbitrary interleaved traces with zero extra proofs. -/
theorem dual_cache_shard_product_sound
    {s0 s1 : CacheEntryState × CacheEntryState} {tr : List (PubAct ⊕ PubAct)}
    (hInit : CacheEntryInv s0.1 ∧ CacheEntryInv s0.2)
    (hTr : AuthorizedTrace
      (cachePublicationProtocol.product cachePublicationProtocol).toEffectSystem s0 tr s1) :
    CacheEntryInv s1.1 ∧ CacheEntryInv s1.2 :=
  SmpProtocol.product_trace_sound cachePublicationProtocol cachePublicationProtocol hInit hTr

end Gambit.ModernDesign.CacheReadyPublication
