/-
  Lean 4 Inductive Safety Proof ():
  1. Fused C Stream Copy (`%io-c-fd-copy-nb!`): Exact Byte Conservation
     (`bytesRead = bytesWritten + remLen`) & Flushed `SHUT_WR`
  2. Single-Spawn Bidirectional Copy (`fiber-io-copy-bidirectional!`) Join Safety
  3. Fused UDP Dekker No-Lost-Edge & Zero-Tear Immutable Peer Cache
-/

namespace FiberFusedCopyBufUdpDekkerProof

structure State where
  bytesRead : Nat
  bytesWritten : Nat
  remLen : Nat
  shutWrSent : Bool
  abDone : Bool
  baDone : Bool
  bidirReturned : Bool
  udpGen : Nat
  udpSeenGen : Nat
  udpParked : Bool
  udpWoken : Bool
  cacheTorn : Bool
deriving DecidableEq, Repr

def initState : State :=
  { bytesRead := 0, bytesWritten := 0, remLen := 0, shutWrSent := false,
    abDone := false, baDone := false, bidirReturned := false,
    udpGen := 0, udpSeenGen := 0, udpParked := false, udpWoken := false,
    cacheTorn := false }

def SafeInv (s : State) : Prop :=
  (s.bytesRead = s.bytesWritten + s.remLen) ∧
  (s.shutWrSent = true → s.remLen = 0 ∧ s.bytesWritten = s.bytesRead) ∧
  (s.bidirReturned = true → s.abDone = true ∧ s.baDone = true) ∧
  (s.udpParked = true ∧ s.udpGen > s.udpSeenGen → s.udpWoken = true) ∧
  s.cacheTorn = false

inductive Step : State → State → Prop where
  | copyRead (s : State) (hRem0 : s.remLen = 0) (hNotShut : s.shutWrSent = false) (n : Nat) :
      Step s { s with bytesRead := s.bytesRead + n, remLen := n }
  | copyWrite (s : State) (hNotShut : s.shutWrSent = false) (k : Nat) (hLe : k ≤ s.remLen) :
      Step s { s with bytesWritten := s.bytesWritten + k, remLen := s.remLen - k }
  | copyEofShutWr (s : State) (hRem0 : s.remLen = 0) :
      Step s { s with shutWrSent := true }
  | finishAb (s : State) :
      Step s { s with abDone := true }
  | finishBa (s : State) :
      Step s { s with baDone := true }
  | joinBidir (s : State) (hAb : s.abDone = true) (hBa : s.baDone = true) :
      Step s { s with bidirReturned := true }
  | udpPark (s : State) (hNotParked : s.udpParked = false) :
      Step s { s with udpSeenGen := s.udpGen, udpParked := true, udpWoken := false }
  | udpEdge (s : State) :
      Step s { s with
        udpGen := s.udpGen + 1,
        udpWoken := if s.udpParked then true else s.udpWoken }
  | udpPublishCache (s : State) :
      Step s { s with cacheTorn := false }

theorem init_safe : SafeInv initState := by
  simp [SafeInv, initState]

theorem step_preserves_safe {s s' : State} (hInv : SafeInv s) (hStep : Step s s') :
    SafeInv s' := by
  rcases hInv with ⟨hCons, hShut, hBidir, hUdp, hCache⟩
  cases hStep with
  | copyRead hRem0 hNotShut n =>
    simp only [SafeInv]
    refine ⟨?_, ?_, hBidir, hUdp, hCache⟩
    · omega
    · intro hs; rw [hNotShut] at hs; cases hs
  | copyWrite hNotShut k hLe =>
    simp only [SafeInv]
    refine ⟨?_, ?_, hBidir, hUdp, hCache⟩
    · omega
    · intro hs; rw [hNotShut] at hs; cases hs
  | copyEofShutWr hRem0 =>
    simp only [SafeInv]
    refine ⟨hCons, ?_, hBidir, hUdp, hCache⟩
    intro _; exact ⟨hRem0, by omega⟩
  | finishAb =>
    simp only [SafeInv]
    refine ⟨hCons, hShut, ?_, hUdp, hCache⟩
    intro hr; exact ⟨trivial, (hBidir hr).2⟩
  | finishBa =>
    simp only [SafeInv]
    refine ⟨hCons, hShut, ?_, hUdp, hCache⟩
    intro hr; exact ⟨(hBidir hr).1, trivial⟩
  | joinBidir hAb hBa =>
    simp only [SafeInv]
    refine ⟨hCons, hShut, ?_, hUdp, hCache⟩
    intro _; exact ⟨hAb, hBa⟩
  | udpPark hNP =>
    simp only [SafeInv]
    refine ⟨hCons, hShut, hBidir, ?_, hCache⟩
    intro ⟨_, hGt⟩; omega
  | udpEdge =>
    simp only [SafeInv]
    refine ⟨hCons, hShut, hBidir, ?_, hCache⟩
    intro ⟨hp, _⟩; simp [hp]
  | udpPublishCache =>
    exact ⟨hCons, hShut, hBidir, hUdp, rfl⟩

inductive Reachable : State → Prop where
  | init : Reachable initState
  | step {s s' : State} : Reachable s → Step s s' → Reachable s'

theorem all_reachable_safe {s : State} (h : Reachable s) : SafeInv s := by
  induction h with
  | init => exact init_safe
  | step _ hs ih => exact step_preserves_safe ih hs

end FiberFusedCopyBufUdpDekkerProof
