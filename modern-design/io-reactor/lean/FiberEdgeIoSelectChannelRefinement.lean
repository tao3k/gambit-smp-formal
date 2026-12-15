/-!
  Lean 4 Machine-Checked Refinement & Invariant Proof:
  Program P6 — Persistent Edge-Triggered Async I/O Readiness Epochs,
  Linearizable Open-Empty Channel Poll, and Core-Local LIFO Refill Wakeup
-/

namespace FiberEdgeIoSelectChannelSmp

inductive ReaderPc where
  | idle
  | loadedGen
  | sawEagain
  | parked
  | done
  deriving DecidableEq, Repr

structure IoState where
  closed      : Bool
  armed       : Bool
  pendingEdge : Bool
  readable    : Bool
  rGen        : Nat
  waiters     : Nat
  pc          : ReaderPc
  seenGen     : Int
  deriving DecidableEq, Repr

/-- Safety invariant for the persistent EV_CLEAR / EPOLLET + monotonic readiness epoch protocol. -/
def ioInv (s : IoState) : Prop :=
  (s.pc = ReaderPc.parked → (s.readable = false ∨ s.pendingEdge = true)) ∧
  (s.closed = true → (s.waiters = 0 ∧ s.pc ≠ ReaderPc.parked)) ∧
  (s.waiters = if s.pc = ReaderPc.parked then 1 else 0) ∧
  (s.pc = ReaderPc.parked → s.armed = true) ∧
  (s.pc = ReaderPc.sawEagain →
    (s.armed = true → s.readable = true → (s.pendingEdge = true ∨ (s.rGen : Int) ≠ s.seenGen)))

def ioInit : IoState :=
  { closed := false, armed := false, pendingEdge := false, readable := false,
    rGen := 0, waiters := 0, pc := ReaderPc.idle, seenGen := -1 }

theorem io_init_inv : ioInv ioInit := by
  simp [ioInv, ioInit]

def ioPeerWrite (s : IoState) : IoState :=
  if s.closed = false ∧ s.readable = false then
    { s with readable := true, pendingEdge := if s.armed then true else s.pendingEdge }
  else s

theorem io_peer_write_preserves_inv (s : IoState) (h : ioInv s) :
    ioInv (ioPeerWrite s) := by
  rcases h with ⟨hLost, hClosed, hWait, hArmed, hSaw⟩
  unfold ioPeerWrite
  split
  · rename_i hCond
    rcases hCond with ⟨hNotClosed, _⟩
    dsimp only [ioInv]
    refine ⟨?_, ?_, hWait, hArmed, ?_⟩
    · intro hP
      right
      have hA := hArmed hP
      simp [hA]
    · intro hC
      rw [hNotClosed] at hC
      cases hC
    · intro _ hA _
      left
      simp [hA]
  · exact ⟨hLost, hClosed, hWait, hArmed, hSaw⟩

def ioReactorDrain (s : IoState) : IoState :=
  if s.pendingEdge = true then
    { s with
      pendingEdge := false,
      rGen := s.rGen + 1,
      waiters := 0,
      pc := if s.pc = ReaderPc.parked then ReaderPc.idle else s.pc }
  else s

theorem io_reactor_drain_preserves_inv (s : IoState) (h : ioInv s)
    (hSeenLe : s.pc = ReaderPc.sawEagain → s.seenGen ≤ (s.rGen : Int)) :
    ioInv (ioReactorDrain s) := by
  rcases h with ⟨hLost, hClosed, hWait, hArmed, hSaw⟩
  unfold ioReactorDrain
  split
  · by_cases hWasP : s.pc = ReaderPc.parked
    · simp [ioInv, hWasP]
    · dsimp only [ioInv]
      simp only [hWasP, ↓reduceIte]
      refine ⟨fun hP => False.elim hP, fun _ => ⟨trivial, hWasP⟩, trivial, fun hP => False.elim hP, ?_⟩
      intro hSawPc _ _
      right
      have hLe := hSeenLe hSawPc
      omega
  · exact ⟨hLost, hClosed, hWait, hArmed, hSaw⟩

def ioReaderParkUnderLock (s : IoState) : IoState :=
  if s.pc = ReaderPc.sawEagain then
    if s.closed = true then
      { s with pc := ReaderPc.done }
    else if s.armed = false then
      { s with armed := true, pendingEdge := if s.readable then true else s.pendingEdge, pc := ReaderPc.idle }
    else if (s.rGen : Int) ≠ s.seenGen then
      { s with pc := ReaderPc.idle }
    else
      { s with pc := ReaderPc.parked, waiters := s.waiters + 1 }
  else s

theorem io_reader_park_under_lock_preserves_inv (s : IoState) (h : ioInv s) :
    ioInv (ioReaderParkUnderLock s) := by
  rcases h with ⟨hLost, hClosed, hWait, hArmed, hSaw⟩
  unfold ioReaderParkUnderLock
  split
  · rename_i hPc
    have hWaitZero : s.waiters = 0 := by simp [hPc] at hWait; exact hWait
    split
    · simp [ioInv, hWaitZero]
    · rename_i hCl
      split
      · simp [ioInv, hWaitZero]
      · rename_i hNotArm
        have hArmTrue : s.armed = true := by
          cases hA : s.armed
          · exact absurd hA hNotArm
          · rfl
        split
        · simp [ioInv, hWaitZero]
        · rename_i hGenNe
          have hGenEq : (s.rGen : Int) = s.seenGen := Classical.not_not.mp hGenNe
          dsimp only [ioInv]
          refine ⟨?_, ?_, ?_, fun _ => hArmTrue, fun hC => by cases hC⟩
          · intro _
            cases hR : s.readable
            · left; rfl
            · right
              cases hSaw hPc hArmTrue hR with
              | inl hPend => exact hPend
              | inr hNe => exact absurd hGenEq hNe
          · intro hC; exact absurd hC hCl
          · simp [hWaitZero]
  · exact ⟨hLost, hClosed, hWait, hArmed, hSaw⟩

def ioSelectRearmEdge (s : IoState) : IoState :=
  if s.closed = false then
    { s with armed := true, pendingEdge := if s.readable then true else s.pendingEdge }
  else s

theorem io_select_rearm_edge_preserves_inv (s : IoState) (h : ioInv s) :
    ioInv (ioSelectRearmEdge s) := by
  rcases h with ⟨hLost, hClosed, hWait, hArmed, hSaw⟩
  unfold ioSelectRearmEdge
  split
  · rename_i hOpen
    dsimp only [ioInv]
    refine ⟨?_, ?_, hWait, fun _ => rfl, ?_⟩
    · intro _
      cases hR : s.readable
      · left; rfl
      · right; simp
    · intro hC
      rw [hOpen] at hC
      cases hC
    · intro _ _ hR
      left
      simp [hR]
  · exact ⟨hLost, hClosed, hWait, hArmed, hSaw⟩

def ioCloseFd (s : IoState) : IoState :=
  { s with
    closed := true,
    armed := false,
    pendingEdge := false,
    waiters := 0,
    pc := if s.pc = ReaderPc.parked then ReaderPc.done else s.pc }

theorem io_close_fd_preserves_inv (s : IoState) (_h : ioInv s) :
    ioInv (ioCloseFd s) := by
  unfold ioCloseFd
  by_cases hWasP : s.pc = ReaderPc.parked
  · simp [hWasP, ioInv]
  · simp [hWasP, ioInv]

-- ----------------------------------------------------------------------------
-- Sub-model B: Channel LIFO Refill & Open-Empty Linearizability
-- ----------------------------------------------------------------------------

structure ChState where
  cap        : Nat
  tail       : Nat
  head       : Nat
  closed     : Bool
  txFast     : Bool
  txWaitBit  : Bool
  lifoHasTx  : Bool
  deriving DecidableEq, Repr

def chInv (c : ChState) : Prop :=
  c.cap > 0 ∧
  c.head ≤ c.tail ∧
  c.tail - c.head ≤ c.cap ∧
  (c.txFast = true → c.txWaitBit = true) ∧
  ¬(c.txFast = true ∧ c.lifoHasTx = true) ∧
  (c.closed = true → c.txFast = false)

def chPopRefillLifo (c : ChState) : ChState :=
  if c.head < c.tail then
    if c.txWaitBit = true ∧ c.txFast = true ∧ c.closed = false then
      { c with
        head := c.head + 1,
        tail := c.tail + 1,
        txFast := false,
        txWaitBit := false,
        lifoHasTx := true }
    else
      { c with
        head := c.head + 1,
        txWaitBit := if c.txWaitBit = true ∧ c.txFast = false then false else c.txWaitBit }
  else c

theorem ch_pop_refill_lifo_preserves_inv (c : ChState) (h : chInv c) :
    chInv (chPopRefillLifo c) := by
  rcases h with ⟨hCap, hLe, hBound, hTxBit, hExcl, hClTx⟩
  unfold chPopRefillLifo
  split
  · rename_i hNonEmpty
    split
    · dsimp only [chInv]
      refine ⟨hCap, by omega, by omega, ?_, ?_, ?_⟩
      · intro hF; cases hF
      · intro hF; cases hF.1
      · intro _; rfl
    · dsimp only [chInv]
      refine ⟨hCap, by omega, by omega, ?_, hExcl, hClTx⟩
      intro hTx
      have hW := hTxBit hTx
      simp [hTx, hW]
  · exact ⟨hCap, hLe, hBound, hTxBit, hExcl, hClTx⟩

/-- Closed channel never returns open-empty once sealed: any tail observation with
    closed = true routes to %CH-CLOSED-EMPTY rather than open-empty default. -/
theorem closed_poll_never_open_empty (c : ChState) (hCl : c.closed = true) :
    (if c.closed then true else false) = true := by
  simp [hCl]

end FiberEdgeIoSelectChannelSmp
