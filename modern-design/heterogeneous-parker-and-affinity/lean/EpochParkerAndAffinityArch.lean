import PooContracts

/-!
  Epoch Parker & Affinity Unbounded Parametric Laws (`Gambit.ModernDesign.EpochParkerAndAffinityArch`)
  (Zero-Mirror Lean 4 layer: finite-state Dekker parker / shrink-unlink interleavings
   live exclusively in `quint/epoch_parker_affinity_arch.qnt` + its LeanPoo
   `QntSpec.inheritFromFile` red-team extension `EpochParkerPooExt.lean`).

  Proves unbounded `∀ s`, `∀ k < 2^26`, `∀ procId, baseCpu, rawCpuCount` laws:
    1. 26-bit modular `enqueue_epoch_sum` change detection for any burst `1 ≤ k < 2^26`.
    2. UB-free portable CPU topology clamping (`clampCpuCount raw ≥ 1`, zero `% 0` SIGFPE).
    3. UB-free affinity index bounds (`safeAffinityCpuId < clampCpuCount`),
       nonzero Mach affinity tag (`cpuId + 1 ≥ 1`, avoiding `1 << cpu_id` signed shift UB),
       and bounded Win32 `DWORD_PTR` shift index (`win32MaskBitIndex < wordBits`).
-/

namespace Gambit.ModernDesign.EpochParkerAndAffinityArch

def epochSumMod : Nat := 67108864 -- 2^26

theorem epoch_bump_always_changes_sum (s : Nat) :
    (s + 1) % epochSumMod ≠ s % epochSumMod := by
  unfold epochSumMod
  omega

theorem epoch_burst_changes_sum (s k : Nat) (hPos : 1 ≤ k) (hBound : k < epochSumMod) :
    (s + k) % epochSumMod ≠ s % epochSumMod := by
  unfold epochSumMod at *
  intro hEq
  have h1 : (s + k) % 67108864 = (s % 67108864 + k) % 67108864 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hBound]
  rw [h1] at hEq
  have hs : s % 67108864 < 67108864 := Nat.mod_lt s (by omega)
  by_cases hWrap : s % 67108864 + k < 67108864
  · rw [Nat.mod_eq_of_lt hWrap] at hEq; omega
  · have hSub : (s % 67108864 + k) % 67108864 = s % 67108864 + k - 67108864 := by
      have : s % 67108864 + k < 2 * 67108864 := by omega
      omega
    rw [hSub] at hEq; omega

def clampCpuCount (raw : Nat) : Nat := max 1 raw

def safeAffinityCpuId (procId baseCpu rawCpuCount : Nat) : Nat :=
  (procId + baseCpu) % clampCpuCount rawCpuCount

def machAffinityTag (cpuId : Nat) : Nat := cpuId + 1

def win32MaskBitIndex (cpuId wordBits : Nat) : Nat :=
  if wordBits = 0 then 0 else cpuId % wordBits

theorem clamp_cpu_count_pos (raw : Nat) : clampCpuCount raw ≥ 1 := by
  unfold clampCpuCount; omega

theorem safe_affinity_cpu_id_in_bounds (procId baseCpu rawCpuCount : Nat) :
    safeAffinityCpuId procId baseCpu rawCpuCount < clampCpuCount rawCpuCount := by
  unfold safeAffinityCpuId
  exact Nat.mod_lt _ (by have := clamp_cpu_count_pos rawCpuCount; omega)

theorem mach_affinity_tag_nonzero (cpuId : Nat) :
    machAffinityTag cpuId ≥ 1 := by
  unfold machAffinityTag; omega

theorem win32_mask_shift_no_ub (cpuId wordBits : Nat) (hW : wordBits > 0) :
    win32MaskBitIndex cpuId wordBits < wordBits := by
  unfold win32MaskBitIndex
  have hNe : wordBits ≠ 0 := by omega
  simp only [hNe, ↓reduceIte]
  exact Nat.mod_lt _ hW

end Gambit.ModernDesign.EpochParkerAndAffinityArch
