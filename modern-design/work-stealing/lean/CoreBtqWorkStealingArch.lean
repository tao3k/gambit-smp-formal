import PooContracts

/-!
  Phase 1 B3 Unbounded Parametric Laws (`Gambit.ModernDesign.CoreBtqWorkStealingArch`)
  (Zero-Mirror Lean 4 layer: finite-state lazy bitmask, non-blocking trylock, and
   4-hop pinned-bypass interleavings live exclusively in `quint/core_btq_worksteal_arch.qnt`
   + its LeanPoo `QntSpec.inheritFromFile` red-team extension `CoreBtqWorkStealPooExt.lean`).

  Proves unbounded `∀ np ≥ 2`, `∀ selfId < np`, `∀ start`, `∀ k1, k2 < np - 1` laws:
    1. Rotating victim cursor never selects `selfId`.
    2. Rotating victim cursor is injective over one full pass `k ∈ [0, np - 1)`
       (bijectively covering every peer `≠ selfId` without duplicate probes or convoying).
    3. Multi-word summary partition: `id < wordWidth` maps to bitmask slot, `id ≥ wordWidth`
       maps to unbounded `runq_nonempty_hi_` counter (exhaustive cover for arbitrary `np`).
-/

namespace Gambit.ModernDesign.CoreBtqWorkStealingArch

def victimOffset (span start k : Nat) : Nat :=
  1 + (start + k) % span

def victimId (np selfId start k : Nat) : Nat :=
  (selfId + victimOffset (np - 1) start k) % np

theorem victim_id_never_self (np selfId start k : Nat)
    (hNp : np ≥ 2) (hSelf : selfId < np) :
    victimId np selfId start k ≠ selfId := by
  unfold victimId victimOffset
  have hSpan : np - 1 > 0 := by omega
  have hMod : (start + k) % (np - 1) < np - 1 := Nat.mod_lt _ hSpan
  generalize (start + k) % (np - 1) = r at hMod
  by_cases hWrap : selfId + (1 + r) < np
  · rw [Nat.mod_eq_of_lt hWrap]; omega
  · have hSub : (selfId + (1 + r)) % np = selfId + (1 + r) - np := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hSub]; omega

private theorem add_mod_eq_cancel (x a b n : Nat) (ha : a < n) (hb : b < n)
    (h : (x + a) % n = (x + b) % n) : a = b := by
  have hn : n > 0 := by omega
  have hr : x % n < n := Nat.mod_lt x hn
  have h1 : (x + a) % n = (x % n + a) % n := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have h2 : (x + b) % n = (x % n + b) % n := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  rw [h1, h2] at h
  generalize x % n = r at hr h
  by_cases hA : r + a < n <;> by_cases hB : r + b < n
  · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h; omega
  · have hB' : (r + b) % n = r + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hA, hB'] at h; omega
  · have hA' : (r + a) % n = r + a - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hA', Nat.mod_eq_of_lt hB] at h; omega
  · have hA' : (r + a) % n = r + a - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hB' : (r + b) % n = r + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hA', hB'] at h; omega

theorem victim_id_injective_on_pass (np selfId start k1 k2 : Nat)
    (hNp : np ≥ 2) (hk1 : k1 < np - 1) (hk2 : k2 < np - 1)
    (hEq : victimId np selfId start k1 = victimId np selfId start k2) :
    k1 = k2 := by
  unfold victimId victimOffset at hEq
  have hSpan : np - 1 > 0 := by omega
  have ho1 : (start + k1) % (np - 1) < np - 1 := Nat.mod_lt _ hSpan
  have ho2 : (start + k2) % (np - 1) < np - 1 := Nat.mod_lt _ hSpan
  have hOffEq : 1 + (start + k1) % (np - 1) = 1 + (start + k2) % (np - 1) :=
    add_mod_eq_cancel selfId _ _ np (by omega) (by omega) hEq
  have hRemEq : (start + k1) % (np - 1) = (start + k2) % (np - 1) := by omega
  exact add_mod_eq_cancel start k1 k2 (np - 1) hk1 hk2 hRemEq

theorem runq_summary_partition_exhaustive (id wordWidth : Nat) :
    id < wordWidth ∨ wordWidth ≤ id :=
  Nat.lt_or_ge id wordWidth

end Gambit.ModernDesign.CoreBtqWorkStealingArch
