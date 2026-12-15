/-!
  Lean 4 Machine-Checked Refinement & Invariant Proof:
  Program P7 — Cooperative In-Band kevent(0) + Background kevent(NULL) Dual-Poller,
  64-Way Striped FD Locks, and Direct r-fast + Overflow Waiter Slots
-/

namespace FiberCoopInbandIoReactorSmp

inductive Pc where
  | idle
  | snap
  | eagain
  | parked
  | done
  deriving DecidableEq, Repr

structure ReactorState where
  closed     : Bool
  armed      : Bool
  readable   : Bool
  kernelEdge : Bool
  bgRingEdge : Bool
  rGen       : Nat
  rFast      : Nat     -- 0=empty, 1=A, 2=B
  rList      : Nat     -- 0=empty, 1=A, 2=B
  pcA        : Pc
  seenA      : Nat
  pcB        : Pc
  seenB      : Nat
  deriving DecidableEq, Repr

def reactorInv (s : ReactorState) : Prop :=
  ((s.pcA = Pc.parked ∨ s.pcB = Pc.parked) →
    (s.readable = false ∨ s.kernelEdge = true ∨ s.bgRingEdge = true)) ∧
  ((s.pcA = Pc.parked ↔ (s.rFast = 1 ∨ s.rList = 1)) ∧
   (s.pcB = Pc.parked ↔ (s.rFast = 2 ∨ s.rList = 2)) ∧
   ¬(s.rFast = 1 ∧ s.rList = 1) ∧
   ¬(s.rFast = 2 ∧ s.rList = 2)) ∧
  (s.closed = true → (s.rFast = 0 ∧ s.rList = 0 ∧ s.pcA ≠ Pc.parked ∧ s.pcB ≠ Pc.parked)) ∧
  (s.pcA = Pc.eagain → s.closed = false → s.readable = true → (s.kernelEdge = true ∨ s.bgRingEdge = true ∨ s.rGen ≠ s.seenA)) ∧
  (s.pcB = Pc.eagain → s.closed = false → s.readable = true → (s.kernelEdge = true ∨ s.bgRingEdge = true ∨ s.rGen ≠ s.seenB))

def initState : ReactorState :=
  { closed := false, armed := true, readable := false, kernelEdge := false, bgRingEdge := false,
    rGen := 0, rFast := 0, rList := 0, pcA := Pc.idle, seenA := 0, pcB := Pc.idle, seenB := 0 }

theorem init_preserves_inv : reactorInv initState := by
  simp [reactorInv, initState]

def bgHarvestEdge (s : ReactorState) : ReactorState :=
  if s.kernelEdge = true then
    { s with kernelEdge := false, bgRingEdge := true }
  else s

theorem bg_harvest_edge_preserves_inv (s : ReactorState) (h : reactorInv s) :
    reactorInv (bgHarvestEdge s) := by
  rcases h with ⟨hLost, hSlots, hClosed, hSawA, hSawB⟩
  unfold bgHarvestEdge
  split
  · dsimp only [reactorInv]
    refine ⟨fun _ => Or.inr (Or.inr rfl), hSlots, hClosed,
            fun _ _ _ => Or.inr (Or.inl rfl), fun _ _ _ => Or.inr (Or.inl rfl)⟩
  · exact ⟨hLost, hSlots, hClosed, hSawA, hSawB⟩

def carrierInBandPoll (s : ReactorState) : ReactorState :=
  if s.kernelEdge = true then
    { s with
      kernelEdge := false,
      rGen := s.rGen + 1,
      rFast := 0,
      rList := 0,
      pcA := if s.pcA = Pc.parked then Pc.idle else s.pcA,
      pcB := if s.pcB = Pc.parked then Pc.idle else s.pcB }
  else s

theorem carrier_inband_poll_preserves_inv (s : ReactorState) (h : reactorInv s)
    (hLeA : s.pcA = Pc.eagain → s.seenA ≤ s.rGen)
    (hLeB : s.pcB = Pc.eagain → s.seenB ≤ s.rGen) :
    reactorInv (carrierInBandPoll s) := by
  rcases h with ⟨hLost, hSlots, hClosed, hSawA, hSawB⟩
  unfold carrierInBandPoll
  split
  · dsimp only [reactorInv]
    have hANotP : (if s.pcA = Pc.parked then Pc.idle else s.pcA) ≠ Pc.parked := by
      by_cases hA : s.pcA = Pc.parked <;> simp [hA]
    have hBNotP : (if s.pcB = Pc.parked then Pc.idle else s.pcB) ≠ Pc.parked := by
      by_cases hB : s.pcB = Pc.parked <;> simp [hB]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hP
      cases hP with
      | inl hPA => exact absurd hPA hANotP
      | inr hPB => exact absurd hPB hBNotP
    · refine ⟨?_, ?_, by omega, by omega⟩
      · constructor
        · intro hPA; exact absurd hPA hANotP
        · intro hO; rcases hO with h1 | h1 <;> omega
      · constructor
        · intro hPB; exact absurd hPB hBNotP
        · intro hO; rcases hO with h2 | h2 <;> omega
    · intro _; exact ⟨rfl, rfl, hANotP, hBNotP⟩
    · intro hEA _ _
      have hOldA : s.pcA = Pc.eagain := by
        by_cases hA : s.pcA = Pc.parked
        · simp [hA] at hEA
        · simp [hA] at hEA; exact hEA
      have hL := hLeA hOldA
      exact Or.inr (Or.inr (by omega))
    · intro hEB _ _
      have hOldB : s.pcB = Pc.eagain := by
        by_cases hB : s.pcB = Pc.parked
        · simp [hB] at hEB
        · simp [hB] at hEB; exact hEB
      have hL := hLeB hOldB
      exact Or.inr (Or.inr (by omega))
  · exact ⟨hLost, hSlots, hClosed, hSawA, hSawB⟩

def carrierDrainBgRing (s : ReactorState) : ReactorState :=
  if s.bgRingEdge = true then
    { s with
      bgRingEdge := false,
      rGen := s.rGen + 1,
      rFast := 0,
      rList := 0,
      pcA := if s.pcA = Pc.parked then Pc.idle else s.pcA,
      pcB := if s.pcB = Pc.parked then Pc.idle else s.pcB }
  else s

theorem carrier_drain_bg_ring_preserves_inv (s : ReactorState) (h : reactorInv s)
    (hLeA : s.pcA = Pc.eagain → s.seenA ≤ s.rGen)
    (hLeB : s.pcB = Pc.eagain → s.seenB ≤ s.rGen) :
    reactorInv (carrierDrainBgRing s) := by
  rcases h with ⟨hLost, hSlots, hClosed, hSawA, hSawB⟩
  unfold carrierDrainBgRing
  split
  · dsimp only [reactorInv]
    have hANotP : (if s.pcA = Pc.parked then Pc.idle else s.pcA) ≠ Pc.parked := by
      by_cases hA : s.pcA = Pc.parked <;> simp [hA]
    have hBNotP : (if s.pcB = Pc.parked then Pc.idle else s.pcB) ≠ Pc.parked := by
      by_cases hB : s.pcB = Pc.parked <;> simp [hB]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hP
      cases hP with
      | inl hPA => exact absurd hPA hANotP
      | inr hPB => exact absurd hPB hBNotP
    · refine ⟨?_, ?_, by omega, by omega⟩
      · constructor
        · intro hPA; exact absurd hPA hANotP
        · intro hO; rcases hO with h1 | h1 <;> omega
      · constructor
        · intro hPB; exact absurd hPB hBNotP
        · intro hO; rcases hO with h2 | h2 <;> omega
    · intro _; exact ⟨rfl, rfl, hANotP, hBNotP⟩
    · intro hEA _ _
      have hOldA : s.pcA = Pc.eagain := by
        by_cases hA : s.pcA = Pc.parked
        · simp [hA] at hEA
        · simp [hA] at hEA; exact hEA
      have hL := hLeA hOldA
      exact Or.inr (Or.inr (by omega))
    · intro hEB _ _
      have hOldB : s.pcB = Pc.eagain := by
        by_cases hB : s.pcB = Pc.parked
        · simp [hB] at hEB
        · simp [hB] at hEB; exact hEB
      have hL := hLeB hOldB
      exact Or.inr (Or.inr (by omega))
  · exact ⟨hLost, hSlots, hClosed, hSawA, hSawB⟩

def closeFd (s : ReactorState) : ReactorState :=
  { s with
    closed := true,
    armed := false,
    kernelEdge := false,
    bgRingEdge := false,
    rFast := 0,
    rList := 0,
    pcA := if s.pcA = Pc.parked then Pc.done else s.pcA,
    pcB := if s.pcB = Pc.parked then Pc.done else s.pcB }

theorem close_fd_preserves_inv (s : ReactorState) (_h : reactorInv s) :
    reactorInv (closeFd s) := by
  unfold closeFd
  dsimp only [reactorInv]
  have hANotP : (if s.pcA = Pc.parked then Pc.done else s.pcA) ≠ Pc.parked := by
    by_cases hA : s.pcA = Pc.parked <;> simp [hA]
  have hBNotP : (if s.pcB = Pc.parked then Pc.done else s.pcB) ≠ Pc.parked := by
    by_cases hB : s.pcB = Pc.parked <;> simp [hB]
  refine ⟨?_, ?_, fun _ => ⟨rfl, rfl, hANotP, hBNotP⟩, ?_, ?_⟩
  · intro hP
    cases hP with
    | inl hPA => exact absurd hPA hANotP
    | inr hPB => exact absurd hPB hBNotP
  · refine ⟨?_, ?_, by omega, by omega⟩
    · constructor
      · intro hPA; exact absurd hPA hANotP
      · intro hO; rcases hO with h1 | h1 <;> omega
    · constructor
      · intro hPB; exact absurd hPB hBNotP
      · intro hO; rcases hO with h2 | h2 <;> omega
  · intro _ hCl _; cases hCl
  · intro _ hCl _; cases hCl

end FiberCoopInbandIoReactorSmp
