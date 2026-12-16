/-
  Lean 4 Inductive Safety Proof ():
  Sharded Multi-Driver Cooperative OS I/O Reactor (arbitrary S >= 1 shards)
  Proves:
    1. Per-shard mutual exclusion & disjoint carrier ownership across shards
    2. Sleeping shards always have a valid carrier owner
    3. External CPU wakeup guarantees not all shards remain asleep (state 1)
    4. Shutdown wake-all transitions every sleeping shard (1 -> 2), leaving 0 stranded drivers
    5. Deterministic FD-to-shard mapping `(fd / 2) % S < S` for all S >= 1
-/

namespace FiberShardedIoReactorProof

structure State (S : Nat) where
  owner : Fin S → Option Nat
  sleeping : Fin S → Nat -- 0 = awake, 1 = sleeping, 2 = woken
  extTaskPending : Bool
  shutdownWokeAll : Bool

def initState (S : Nat) : State S :=
  { owner := fun _ => none,
    sleeping := fun _ => 0,
    extTaskPending := false,
    shutdownWokeAll := false }

def SafeInv {S : Nat} (st : State S) : Prop :=
  (∀ i j : Fin S, i ≠ j → st.owner i ≠ none → st.owner i ≠ st.owner j) ∧
  (∀ i : Fin S, st.sleeping i > 0 → st.owner i ≠ none) ∧
  (st.shutdownWokeAll = true → ∀ i : Fin S, st.sleeping i ≠ 1) ∧
  (st.extTaskPending = true → (∃ i : Fin S, st.sleeping i ≠ 1) ∨ S = 0)

inductive Step {S : Nat} : State S → State S → Prop where
  | acquireSleep (st : State S) (s : Fin S) (c : Nat)
      (hNotShut : st.shutdownWokeAll = false)
      (hNotExt : st.extTaskPending = false)
      (hFree : st.owner s = none)
      (hFresh : ∀ j : Fin S, st.owner j ≠ some c) :
      Step st { st with
        owner := fun k => if k = s then some c else st.owner k,
        sleeping := fun k => if k = s then 1 else st.sleeping k }
  | releaseShard (st : State S) (s : Fin S) :
      Step st { st with
        owner := fun k => if k = s then none else st.owner k,
        sleeping := fun k => if k = s then 0 else st.sleeping k,
        extTaskPending := false }
  | extTaskWake (st : State S) (s : Fin S) (hSleep : st.sleeping s = 1) :
      Step st { st with
        sleeping := fun k => if k = s then 2 else st.sleeping k,
        extTaskPending := true }
  | extTaskAwake (st : State S) (s : Fin S) (hNotSleep : st.sleeping s ≠ 1) :
      Step st { st with extTaskPending := true }
  | shutdownWakeAll (st : State S) :
      Step st { st with
        sleeping := fun k => if st.sleeping k = 1 then 2 else st.sleeping k,
        shutdownWokeAll := true }

theorem fd_shard_in_bounds (fd S : Nat) (hS : S > 0) : (fd / 2) % S < S :=
  Nat.mod_lt (fd / 2) hS

theorem init_safe (S : Nat) : SafeInv (initState S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _ _ h; exact absurd rfl h
  · intro i h; simp [initState] at h
  · intro h; simp [initState] at h
  · intro h; simp [initState] at h

theorem step_preserves_safe {S : Nat} {st st' : State S}
    (hInv : SafeInv st) (hStep : Step st st') : SafeInv st' := by
  rcases hInv with ⟨hDisj, hOwn, hShut, hExt⟩
  cases hStep with
  | acquireSleep s c hNotShut hNotExt hFree hFresh =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij hi
      by_cases his : i = s
      · subst his
        have hjs : j ≠ i := hij.symm
        simp [hjs]
        exact (hFresh j).symm
      · by_cases hjs : j = s
        · subst hjs
          simp [his]
          exact hFresh i
        · simp [his, hjs] at hi ⊢
          exact hDisj i j hij hi
    · intro i hgt
      by_cases his : i = s
      · subst his; simp
      · simp [his] at hgt ⊢; exact hOwn i hgt
    · intro h; rw [hNotShut] at h; cases h
    · intro h; rw [hNotExt] at h; cases h
  | releaseShard s =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij hi
      by_cases his : i = s
      · subst his; simp at hi
      · by_cases hjs : j = s
        · subst hjs; simp [his] at hi ⊢; exact hi
        · simp [his, hjs] at hi ⊢; exact hDisj i j hij hi
    · intro i hgt
      by_cases his : i = s
      · subst his; simp at hgt
      · simp [his] at hgt ⊢; exact hOwn i hgt
    · intro h i
      by_cases his : i = s
      · subst his; simp
      · simp [his]; exact hShut h i
    · intro h; cases h
  | extTaskWake s hSleep =>
    refine ⟨hDisj, ?_, ?_, ?_⟩
    · intro i hgt
      by_cases his : i = s
      · subst his; exact hOwn i (by omega)
      · simp [his] at hgt; exact hOwn i hgt
    · intro h i
      by_cases his : i = s
      · subst his; simp
      · simp [his]; exact hShut h i
    · intro _; left; exact ⟨s, by simp⟩
  | extTaskAwake s hNotSleep =>
    refine ⟨hDisj, hOwn, hShut, ?_⟩
    intro _; left; exact ⟨s, hNotSleep⟩
  | shutdownWakeAll =>
    refine ⟨hDisj, ?_, ?_, ?_⟩
    · intro i hgt
      by_cases h1 : st.sleeping i = 1
      · exact hOwn i (by omega)
      · simp [h1] at hgt; exact hOwn i hgt
    · intro _ i
      by_cases h1 : st.sleeping i = 1
      · simp [h1]
      · simp [h1]
    · intro hE
      rcases hExt hE with ⟨i, hi⟩ | hZ
      · left; exact ⟨i, by simp [hi]⟩
      · right; exact hZ

inductive Reachable {S : Nat} : State S → Prop where
  | init : Reachable (initState S)
  | step {st st' : State S} : Reachable st → Step st st' → Reachable st'

theorem all_reachable_safe {S : Nat} {st : State S} (h : Reachable st) : SafeInv st := by
  induction h with
  | init => exact init_safe S
  | step _ hs ih => exact step_preserves_safe ih hs

end FiberShardedIoReactorProof
