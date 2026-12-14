import PooContracts

/-!
  Top-level reusable LeanPoo `SmpProtocol` classes for the three atomic
  lifecycle bug classes shared by BOTH Official Gambit SMP and Modern Design:

    1. `SingleWinnerClaimClass` — monotonic single-winner CAS claim
       (Official: `___release_foreign`, `##will-execute!`, `##exiting-box`;
        Modern: one-shot continuations, fiber waiter completion, collector ticket claim).
    2. `ThreeStateOnceInitClass` — lock-free 3-state (`0/1/2`) once-init with rollback
       (Official: `openssl_initialized`, `##exit-cleanup` latch, lazy caches;
        Modern: runtime bootstrap, host admission, cache-ready publication).
    3. `AtomicRefcountDrainClass` — atomic borrow/drop refcount with zero UAF/double-free
       (Official: `___rc_header`, `___device`, `___still_obj_refcount`;
        Modern: split I/O reactor refcount, Immix slab/line refcounts, nursery leases).
-/

namespace Gambit.Common.AtomicLifecycleClasses

open LeanPoo.Functional.Transformation
open Gambit.PooContracts

/-! ## Class 1: Single-Winner Monotonic CAS Claim -/

structure SingleWinnerState where
  fnActive   : Bool
  ptrLive    : Bool
  execCount  : Nat
  nullCall   : Bool
  deriving DecidableEq, Repr

def singleWinnerInv (s : SingleWinnerState) : Prop :=
  s.execCount ≤ 1 ∧
  s.nullCall = false ∧
  (s.fnActive = true → s.execCount = 0 ∧ s.ptrLive = true) ∧
  (s.fnActive = false → s.execCount = 1 ∧ s.ptrLive = false)

inductive SingleWinnerEffect where
  | claimWin
  | claimLose
  | readReleased

@[instance_reducible] def singleWinnerClaimProtocol :
    SmpProtocol SingleWinnerState SingleWinnerEffect where
  inv := singleWinnerInv
  authorized := fun s e =>
    match e with
    | .claimWin     => s.fnActive = true ∧ s.ptrLive = true
    | .claimLose    => s.fnActive = false
    | .readReleased => True
  transition := fun s e s' =>
    match e with
    | .claimWin     => s' = { fnActive := false, ptrLive := false, execCount := s.execCount + 1, nullCall := false }
    | .claimLose    => s' = s
    | .readReleased => s' = s
  step_sound := by
    intro s e s' hInv hAuth hTr
    rcases hInv with ⟨hExec, hNull, hAct, hDone⟩
    cases e with
    | claimWin =>
      dsimp only at hAuth hTr
      subst hTr
      have h0 := (hAct hAuth.1).1
      refine ⟨by dsimp only; omega, rfl, ?_, ?_⟩
      · intro h; cases h
      · intro _; exact ⟨by dsimp only; omega, rfl⟩
    | claimLose =>
      dsimp only at hTr
      subst hTr
      exact ⟨hExec, hNull, hAct, hDone⟩
    | readReleased =>
      dsimp only at hTr
      subst hTr
      exact ⟨hExec, hNull, hAct, hDone⟩

theorem single_winner_claim_trace_sound
    {s0 s1 : SingleWinnerState} {tr : List SingleWinnerEffect}
    (hInit : singleWinnerInv s0)
    (hTr : AuthorizedTrace singleWinnerClaimProtocol.toEffectSystem s0 tr s1) :
    singleWinnerInv s1 :=
  singleWinnerClaimProtocol.trace_sound hInit hTr

/-! ## Class 2: Lock-Free 3-State Once-Init with Rollback -/

structure OnceInitState where
  phase      : Nat    -- 0 = uninit, 1 = initializing, 2 = ready
  activeInit : Nat
  readyEver  : Bool
  dataReady  : Bool
  deriving DecidableEq, Repr

def onceInitInv (s : OnceInitState) : Prop :=
  s.phase ≤ 2 ∧
  (s.phase = 0 → s.activeInit = 0 ∧ s.readyEver = false ∧ s.dataReady = false) ∧
  (s.phase = 1 → s.activeInit = 1 ∧ s.readyEver = false) ∧
  (s.phase = 2 → s.activeInit = 0 ∧ s.readyEver = true ∧ s.dataReady = true) ∧
  (s.readyEver = true → s.phase = 2 ∧ s.dataReady = true)

inductive OnceInitEffect where
  | beginInit
  | commitReady
  | rollbackOnErr
  | fastPathRead

@[instance_reducible] def threeStateOnceInitProtocol :
    SmpProtocol OnceInitState OnceInitEffect where
  inv := onceInitInv
  authorized := fun s e =>
    match e with
    | .beginInit     => s.phase = 0
    | .commitReady   => s.phase = 1
    | .rollbackOnErr => s.phase = 1
    | .fastPathRead  => s.phase = 2
  transition := fun s e s' =>
    match e with
    | .beginInit     => s' = { phase := 1, activeInit := 1, readyEver := false, dataReady := false }
    | .commitReady   => s' = { phase := 2, activeInit := 0, readyEver := true, dataReady := true }
    | .rollbackOnErr => s' = { phase := 0, activeInit := 0, readyEver := false, dataReady := false }
    | .fastPathRead  => s' = s
  step_sound := by
    intro s e s' hInv hAuth hTr
    cases e with
    | beginInit =>
      dsimp only at hTr
      subst hTr
      refine ⟨by decide, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro _; exact ⟨rfl, rfl⟩
      · intro h; cases h
      · intro h; cases h
    | commitReady =>
      dsimp only at hTr
      subst hTr
      refine ⟨by decide, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · intro _; exact ⟨rfl, rfl, rfl⟩
      · intro _; exact ⟨rfl, rfl⟩
    | rollbackOnErr =>
      dsimp only at hTr
      subst hTr
      refine ⟨by decide, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨rfl, rfl, rfl⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
    | fastPathRead =>
      dsimp only at hTr
      subst hTr
      exact hInv

theorem three_state_once_init_trace_sound
    {s0 s1 : OnceInitState} {tr : List OnceInitEffect}
    (hInit : onceInitInv s0)
    (hTr : AuthorizedTrace threeStateOnceInitProtocol.toEffectSystem s0 tr s1) :
    onceInitInv s1 :=
  threeStateOnceInitProtocol.trace_sound hInit hTr

/-! ## Class 3: Atomic Refcount Borrow / Release / Grace-Drain -/

structure RefcountDrainState where
  baseAlive : Bool
  borrows   : Nat
  refcount  : Nat
  freed     : Bool
  freeCount : Nat
  uaf       : Bool
  deriving DecidableEq, Repr

def refcountDrainInv (s : RefcountDrainState) : Prop :=
  s.uaf = false ∧
  s.freeCount ≤ 1 ∧
  s.refcount = (if s.baseAlive then 1 else 0) + s.borrows ∧
  (s.freed = true ↔ s.freeCount = 1) ∧
  (s.freed = true → s.refcount = 0 ∧ s.baseAlive = false ∧ s.borrows = 0) ∧
  (s.freed = false → s.refcount > 0)

inductive RefcountDrainEffect where
  | borrowIfAlive
  | dropBorrowKeep
  | dropBorrowLastFree
  | dropBaseKeep
  | dropBaseLastFree

@[instance_reducible] def atomicRefcountDrainProtocol :
    SmpProtocol RefcountDrainState RefcountDrainEffect where
  inv := refcountDrainInv
  authorized := fun s e =>
    match e with
    | .borrowIfAlive      => s.freed = false ∧ s.refcount > 0
    | .dropBorrowKeep     => s.freed = false ∧ s.borrows > 0 ∧ s.refcount > 1
    | .dropBorrowLastFree => s.freed = false ∧ s.borrows = 1 ∧ s.baseAlive = false
    | .dropBaseKeep       => s.freed = false ∧ s.baseAlive = true ∧ s.borrows > 0
    | .dropBaseLastFree   => s.freed = false ∧ s.baseAlive = true ∧ s.borrows = 0
  transition := fun s e s' =>
    match e with
    | .borrowIfAlive =>
        s' = { s with borrows := s.borrows + 1, refcount := s.refcount + 1 }
    | .dropBorrowKeep =>
        s' = { s with borrows := s.borrows - 1, refcount := s.refcount - 1 }
    | .dropBorrowLastFree =>
        s' = { s with borrows := 0, refcount := 0, freed := true, freeCount := s.freeCount + 1 }
    | .dropBaseKeep =>
        s' = { s with baseAlive := false, refcount := s.refcount - 1 }
    | .dropBaseLastFree =>
        s' = { s with baseAlive := false, refcount := 0, freed := true, freeCount := s.freeCount + 1 }
  step_sound := by
    intro s e s' hInv hAuth hTr
    rcases hInv with ⟨hUaf, hFc, hRc, hIff, hFreed, hLive⟩
    cases e with
    | borrowIfAlive =>
      dsimp only at hAuth hTr
      subst hTr
      refine ⟨hUaf, hFc, by dsimp only; omega, hIff, ?_, ?_⟩
      · intro hf; dsimp only at hf; rw [hAuth.1] at hf; cases hf
      · intro _; dsimp only; omega
    | dropBorrowKeep =>
      dsimp only at hAuth hTr
      subst hTr
      refine ⟨hUaf, hFc, ?_, hIff, ?_, ?_⟩
      · dsimp only
        cases hb : s.baseAlive <;> simp [hb] at hRc ⊢ <;> omega
      · intro hf; dsimp only at hf; rw [hAuth.1] at hf; cases hf
      · intro _; dsimp only; omega
    | dropBorrowLastFree =>
      dsimp only at hAuth hTr
      subst hTr
      have hFc0 : s.freeCount = 0 := by
        cases hfc : s.freeCount with
        | zero => rfl
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0
          have hf : s.freed = true := hIff.mpr hfc
          rw [hAuth.1] at hf; cases hf
      refine ⟨hUaf, by dsimp only; omega, by dsimp only; simp [hAuth.2.2], ?_, ?_, ?_⟩
      · dsimp only; simp [hFc0]
      · intro _; exact ⟨rfl, hAuth.2.2, rfl⟩
      · intro h; cases h
    | dropBaseKeep =>
      dsimp only at hAuth hTr
      subst hTr
      refine ⟨hUaf, hFc, ?_, hIff, ?_, ?_⟩
      · dsimp only; simp [hAuth.2.1] at hRc ⊢; omega
      · intro hf; dsimp only at hf; rw [hAuth.1] at hf; cases hf
      · intro _; dsimp only; simp [hAuth.2.1] at hRc; omega
    | dropBaseLastFree =>
      dsimp only at hAuth hTr
      subst hTr
      have hFc0 : s.freeCount = 0 := by
        cases hfc : s.freeCount with
        | zero => rfl
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0
          have hf : s.freed = true := hIff.mpr hfc
          rw [hAuth.1] at hf; cases hf
      refine ⟨hUaf, by dsimp only; omega, by dsimp only; simp [hAuth.2.2], ?_, ?_, ?_⟩
      · dsimp only; simp [hFc0]
      · intro _; exact ⟨rfl, rfl, hAuth.2.2⟩
      · intro h; cases h

theorem atomic_refcount_drain_trace_sound
    {s0 s1 : RefcountDrainState} {tr : List RefcountDrainEffect}
    (hInit : refcountDrainInv s0)
    (hTr : AuthorizedTrace atomicRefcountDrainProtocol.toEffectSystem s0 tr s1) :
    refcountDrainInv s1 :=
  atomicRefcountDrainProtocol.trace_sound hInit hTr

end Gambit.Common.AtomicLifecycleClasses
