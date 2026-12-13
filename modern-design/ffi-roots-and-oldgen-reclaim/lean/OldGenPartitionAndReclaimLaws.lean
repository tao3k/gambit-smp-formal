import PooContracts

/-!
  Chez/Immix Big-OldGen Partitioning, From-Space Page-Aligned Interior Reclaim,
  and Contiguous Worker-Prefix Unbounded Laws (Zero-Mirror Lean 4 + LeanPoo
  layer; multi-actor FFI drain / GC / raw-F64 interleavings live exclusively in
  `quint/ffi_drain_and_scrub_interleaving.qnt`).

  Proves unbounded `∀ W`, `∀ s`, `∀ ps > 0`, `∀ n` mathematical theorems:
    1. Chez-style owner routing disjointness & parallel mark shard completeness.
    2. Multi-hole Immix non-overlapping interval disjointness.
    3. Page-aligned interior reclaim bounds disjoint from leading header and
       destination half for arbitrary page size `ps > 0`.
    4. Aggregate dead from-space fraction bound across arbitrary core counts.
    5. Contiguous live-worker prefix assignment guarantees every assigned
       executor is healthy for arbitrary worker arrays.
    6. Zero-boilerplate `LeanPoo.Proof.Reuse` certificate transport across
       old-gen & reclaim policy parameters.
-/

namespace Gambit.ModernDesign.OldGenPartitionAndReclaimLaws

open LeanPoo.Proof
open Gambit.PooContracts

theorem chez_owner_routing_disjoint (W s w1 w2 : Nat)
    (h1 : s % W = w1) (h2 : s % W = w2) : w1 = w2 := by
  omega

theorem multi_hole_immix_disjoint (a1 b1 a2 b2 : Nat)
    (hOrd : b1 ≤ a2) (x : Nat) (hx1 : a1 ≤ x ∧ x < b1) :
    ¬ (a2 ≤ x ∧ x < b2) := by
  omega

theorem parallel_init_mark_partition_complete (W s : Nat) (hW : W > 0) :
    ∃ w : Nat, w < W ∧ s % W = w :=
  ⟨s % W, Nat.mod_lt s hW, rfl⟩

def roundDown (hi ps : Nat) : Nat := (hi / ps) * ps
def roundUp (lo ps : Nat) : Nat := ((lo + ps - 1) / ps) * ps

theorem roundDown_le (hi ps : Nat) : roundDown hi ps ≤ hi := by
  unfold roundDown
  exact Nat.div_mul_le_self hi ps

theorem le_roundUp (lo ps : Nat) (hPs : 0 < ps) : lo ≤ roundUp lo ps := by
  unfold roundUp
  have hMod := Nat.div_add_mod (lo + ps - 1) ps
  have hLt := Nat.mod_lt (lo + ps - 1) hPs
  have hComm : ps * ((lo + ps - 1) / ps) = ((lo + ps - 1) / ps) * ps := Nat.mul_comm _ _
  omega

theorem reclaim_interior_bounds_and_disjoint_from_header
    (headerEnd halfEnd ps addr : Nat) (hPs : 0 < ps)
    (hIn : roundUp headerEnd ps ≤ addr ∧ addr < roundDown halfEnd ps) :
    headerEnd ≤ addr ∧ addr < halfEnd := by
  have h1 := le_roundUp headerEnd ps hPs
  have h2 := roundDown_le halfEnd ps
  omega

theorem reclaim_disjoint_from_destination_half
    (base halfBytes ps addr : Nat) (_hPs : 0 < ps)
    (hIn : roundUp base ps ≤ addr ∧ addr < roundDown (base + halfBytes) ps) :
    ¬ (base + halfBytes ≤ addr) := by
  have h2 := roundDown_le (base + halfBytes) ps
  omega

theorem aggregate_dead_fromspace_bounded (phys cores : Nat) (_hCores : cores ≥ 1) :
    cores * (phys / (8 * cores)) ≤ phys / 8 := by
  have h1 : cores * (phys / (8 * cores)) = cores * (phys / 8 / cores) := by
    rw [Nat.div_div_eq_div_mul]
  have h2 : cores * (phys / 8 / cores) ≤ phys / 8 := Nat.mul_div_le (phys / 8) cores
  omega

/-- Count the longest contiguous live prefix of a worker health predicate. -/
def contiguousLivePrefix (isLive : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let p := contiguousLivePrefix isLive n
    if p = n ∧ isLive n = true then n + 1 else p

theorem contiguous_prefix_all_healthy (isLive : Nat → Bool) (n : Nat) :
    ∀ i, i < contiguousLivePrefix isLive n → isLive i = true := by
  induction n with
  | zero => intro i hi; simp [contiguousLivePrefix] at hi
  | succ n ih =>
    intro i hi
    simp only [contiguousLivePrefix] at hi
    split at hi
    · rename_i hCond
      by_cases hLt : i < n
      · exact ih i (by omega)
      · have hEq : i = n := by omega
        subst hEq; exact hCond.2
    · exact ih i hi

inductive ReclaimPolicyKey where
  | pageAlign | workerShards
  deriving DecidableEq

abbrev ReclaimPolicyValue : ReclaimPolicyKey → Type
  | .pageAlign    => Nat × Nat × Nat   -- (headerEnd, halfEnd, ps)
  | .workerShards => Nat               -- W

def reclaimPolicyInvs : ∀ k : ReclaimPolicyKey, ReclaimPolicyValue k → Prop
  | .pageAlign    => fun ⟨lo, hi, ps⟩ => 0 < ps ∧ lo ≤ hi
  | .workerShards => fun W            => 0 < W

theorem oldgen_policy_patch_reuses_reclaim_certificate
    (obj : ProofObject ReclaimPolicyKey ReclaimPolicyValue)
    (hObls : obj.obligations =
      registryObligations [.pageAlign, .workerShards] reclaimPolicyInvs)
    (cert : Certificate obj)
    (kPatch : ReclaimPolicyKey) (nextVal : ReclaimPolicyValue kPatch)
    (hNext : reclaimPolicyInvs kPatch nextVal) :
    Certificate (append obj (Patch.set kPatch nextVal)) :=
  registry_patch_preserves_certificate [.pageAlign, .workerShards] reclaimPolicyInvs
    obj hObls cert kPatch nextVal hNext

end Gambit.ModernDesign.OldGenPartitionAndReclaimLaws
