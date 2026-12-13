/-
  Unbounded Lean 4 proofs for fiber channels, cross-scheduler routing, reactive
  state watch, bounded multi-subscriber broadcast, writer-fair RWLock, and
  structured fiber-race cancellation.
-/

namespace Gambit.ModernDesign.FiberChannelsAndSyncPrimitives

/-! ## Part 1: Cross-Scheduler Wake Routing, Dekker Ordering & Nursery Closure -/

inductive SchedId where
  | A
  | B
  deriving DecidableEq, Repr

structure DualSched where
  spawnedA   : Nat
  completedA : Nat
  spawnedB   : Nat
  completedB : Nat
  deriving DecidableEq, Repr

def routeWake (st : DualSched) (fkOwner : SchedId) : DualSched :=
  match fkOwner with
  | .A => { st with completedA := st.completedA + 1 }
  | .B => { st with completedB := st.completedB + 1 }

theorem wakeFk_routes_foreign_to_owner_preserving_quiescence :
    let init : DualSched := { spawnedA := 1, completedA := 0, spawnedB := 1, completedB := 0 }
    let afterA := routeWake init .A
    let afterB := routeWake afterA .B
    afterB.completedA = afterB.spawnedA ∧ afterB.completedB = afterB.spawnedB := by
  simp [routeWake]

/-- Total SC order of the two Dekker stores (`seq` vs `rxw`):
    whichever executes second observes the first store. -/
inductive ScOrder where
  | senderFirst
  | recvFirst
  deriving DecidableEq, Repr

def dekkerOutcome (ord : ScOrder) : Bool × Bool :=
  match ord with
  | .senderFirst => (false, true)
  | .recvFirst   => (true, false)

theorem dekker_seq_cst_no_lost_wakeup (ord : ScOrder) :
    let (senderSaw, recvSaw) := dekkerOutcome ord
    senderSaw = true ∨ recvSaw = true := by
  cases ord <;> simp [dekkerOutcome]

inductive UnbufQueue where
  | empty
  | hasSender (val : Nat)
  deriving DecidableEq, Repr

def unbufTryRecvLocked (q : UnbufQueue) (defaultVal : Nat) : Nat :=
  match q with
  | .empty => defaultVal
  | .hasSender v => v

theorem unbuf_try_recv_linearizable_sees_parked_sender (v defVal : Nat) :
    unbufTryRecvLocked (.hasSender v) defVal = v := by
  rfl

inductive NurseryState where
  | live
  | cancelled
  | closed
  deriving DecidableEq, Repr

def nurseryCancelled (s : NurseryState) : Bool :=
  s != .live

def nurseryAllowSpawn (s : NurseryState) : Bool :=
  s != .closed

theorem nursery_closed_rejects_spawn_and_stays_cancelled :
    nurseryAllowSpawn .closed = false ∧ nurseryCancelled .closed = true := by
  simp [nurseryAllowSpawn, nurseryCancelled]

def parkerDekkerOutcome (ord : ScOrder) : Bool × Bool :=
  match ord with
  | .senderFirst => (false, true)
  | .recvFirst   => (true, false)

theorem parker_dekker_seq_cst_no_missed_work (ord : ScOrder) :
    let (prodWoke, parkerSawWork) := parkerDekkerOutcome ord
    prodWoke = true ∨ parkerSawWork = true := by
  cases ord <;> simp [parkerDekkerOutcome]

/-! ## Part 2: Reactive State Watch & Bounded Multi-Subscriber Broadcast -/

structure WatchState where
  ver    : Nat
  closed : Bool
  seen   : Nat
  gotEof : Bool
  deriving Repr, DecidableEq

def watchWf (s : WatchState) : Prop :=
  s.seen ≤ s.ver ∧ (s.gotEof = true → s.closed = true ∧ s.seen = s.ver)

def watchSend (s : WatchState) : WatchState :=
  if s.closed = false then { s with ver := s.ver + 1 } else s

def watchChanged (s : WatchState) : WatchState :=
  if s.ver > s.seen then { s with seen := s.ver, gotEof := false }
  else if s.closed = true then { s with gotEof := true }
  else s

theorem watch_send_preserves_wf
    (s : WatchState)
    (hWf : watchWf s) :
    watchWf (watchSend s) ∧ (s.closed = true → watchSend s = s) := by
  cases s with
  | mk ver closed seen gotEof =>
    rcases hWf with ⟨hLe, hEof⟩
    simp only at hLe hEof
    cases closed
    · simp only [watchWf, watchSend, ↓reduceIte]
      constructor
      · constructor
        · omega
        · intro hG
          have ⟨hC, _⟩ := hEof hG
          exact Bool.noConfusion hC
      · intro hF; exact Bool.noConfusion hF
    · simp only [watchWf, watchSend, Bool.true_eq_false, ↓reduceIte]
      exact ⟨⟨hLe, fun hG => ⟨trivial, (hEof hG).2⟩⟩, fun _ => trivial⟩

theorem watch_changed_delivers_unseen_before_eof
    (s : WatchState)
    (hWf : watchWf s) :
    watchWf (watchChanged s) ∧
    (s.ver > s.seen → (watchChanged s).gotEof = false ∧ (watchChanged s).seen = s.ver) := by
  cases s with
  | mk ver closed seen gotEof =>
    rcases hWf with ⟨hLe, hEof⟩
    simp only at hLe hEof
    by_cases hGt : ver > seen
    · simp [watchWf, watchChanged, hGt]
    · cases closed
      · simp only [watchWf, watchChanged, hGt, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨hLe, fun hG => Bool.noConfusion (hEof hG).1⟩, fun h => False.elim h⟩
      · simp only [watchWf, watchChanged, hGt, ↓reduceIte]
        exact ⟨⟨hLe, fun _ => ⟨trivial, by omega⟩⟩, fun h => False.elim h⟩

structure BroadcastState where
  cap       : Nat
  tail      : Nat
  closed    : Bool
  next      : Nat
  delivered : Nat
  lagged    : Nat
  gotEof    : Bool
  deriving Repr, DecidableEq

def bcWf (s : BroadcastState) : Prop :=
  s.cap ≥ 1 ∧
  s.next ≤ s.tail ∧
  s.delivered + s.lagged + (s.tail - s.next) = s.tail ∧
  (s.gotEof = true → s.closed = true ∧ s.next = s.tail)

def bcSend (s : BroadcastState) : BroadcastState :=
  if s.closed = false then { s with tail := s.tail + 1 } else s

def bcRecv (s : BroadcastState) : BroadcastState :=
  let oldest := s.tail - s.cap
  let effNext := max s.next oldest
  let skip := effNext - s.next
  if effNext < s.tail then
    { s with next := effNext + 1, delivered := s.delivered + 1, lagged := s.lagged + skip }
  else if s.closed = true then
    { s with next := effNext, lagged := s.lagged + skip, gotEof := true }
  else
    { s with next := effNext, lagged := s.lagged + skip }

theorem bc_send_preserves_wf
    (s : BroadcastState)
    (hWf : bcWf s) :
    bcWf (bcSend s) ∧ (s.closed = true → bcSend s = s) := by
  cases s with
  | mk cap tail closed next delivered lagged gotEof =>
    rcases hWf with ⟨hCap, hLe, hCons, hEof⟩
    simp only at hCap hLe hCons hEof
    cases closed
    · simp only [bcWf, bcSend, ↓reduceIte]
      constructor
      · refine ⟨hCap, by omega, by omega, ?_⟩
        intro hG
        have ⟨hC, _⟩ := hEof hG
        exact Bool.noConfusion hC
      · intro hF; exact Bool.noConfusion hF
    · simp only [bcWf, bcSend, Bool.true_eq_false, ↓reduceIte]
      exact ⟨⟨hCap, hLe, hCons, fun hG => ⟨trivial, (hEof hG).2⟩⟩, fun _ => trivial⟩

theorem bc_recv_preserves_wf_and_window
    (s : BroadcastState)
    (hWf : bcWf s) :
    bcWf (bcRecv s) := by
  cases s with
  | mk cap tail closed next delivered lagged gotEof =>
    rcases hWf with ⟨hCap, hLe, hCons, hEof⟩
    simp only at hCap hLe hCons hEof
    by_cases hLt : max next (tail - cap) < tail
    · simp only [bcWf, bcRecv, hLt, ↓reduceIte]
      refine ⟨hCap, by omega, by omega, ?_⟩
      intro hG
      have ⟨_, hEq⟩ := hEof hG
      omega
    · cases closed
      · simp only [bcWf, bcRecv, hLt, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hCap, by omega, by omega, ?_⟩
        intro hG
        have ⟨hC, _⟩ := hEof hG
        exact Bool.noConfusion hC
      · simp only [bcWf, bcRecv, hLt, ↓reduceIte]
        refine ⟨hCap, by omega, by omega, ?_⟩
        intro _
        exact ⟨trivial, by omega⟩

theorem bc_recv_valid_slot_and_drains_before_eof
    (s : BroadcastState)
    (hWf : bcWf s)
    (hAvail : max s.next (s.tail - s.cap) < s.tail) :
    s.tail - s.cap ≤ max s.next (s.tail - s.cap) ∧
    (bcRecv s).delivered = s.delivered + 1 ∧
    (bcRecv s).gotEof = false := by
  cases s with
  | mk cap tail closed next delivered lagged gotEof =>
    rcases hWf with ⟨hCap, hLe, hCons, hEof⟩
    simp only at hCap hLe hCons hEof hAvail
    have hNotEof : gotEof = false := by
      cases gotEof
      · rfl
      · exfalso
        have ⟨_, hEq⟩ := hEof rfl
        omega
    simp [bcRecv, hAvail, hNotEof]
    omega

/-! ## Part 3: Writer-Fair Lock-Free Fiber RWLock & Structured Race Cancellation -/

structure RwState where
  readers      : Nat
  writer       : Bool
  readWaiters  : Nat
  writeWaiters : Nat
  deriving Repr, DecidableEq

def rwWf (s : RwState) : Prop :=
  ¬ (s.readers > 0 ∧ s.writer = true) ∧
  ¬ (s.readers = 0 ∧ s.writer = false ∧ (s.readWaiters > 0 ∨ s.writeWaiters > 0))

def rwReadLock (s : RwState) : RwState :=
  if s.writer = false ∧ s.writeWaiters = 0 then
    { s with readers := s.readers + 1 }
  else
    { s with readWaiters := s.readWaiters + 1 }

def rwReadUnlock (s : RwState) : RwState :=
  if s.readers > 1 then
    { s with readers := s.readers - 1 }
  else if s.writeWaiters > 0 then
    { s with readers := 0, writer := true, writeWaiters := s.writeWaiters - 1 }
  else if s.readWaiters > 0 then
    { s with readers := s.readWaiters, writer := false, readWaiters := 0 }
  else
    { s with readers := 0, writer := false }

def rwWriteLock (s : RwState) : RwState :=
  if s.readers = 0 ∧ s.writer = false then
    { s with writer := true }
  else
    { s with writeWaiters := s.writeWaiters + 1 }

def rwWriteUnlock (s : RwState) : RwState :=
  if s.writeWaiters > 0 then
    { s with writer := true, writeWaiters := s.writeWaiters - 1 }
  else if s.readWaiters > 0 then
    { s with readers := s.readWaiters, writer := false, readWaiters := 0 }
  else
    { s with readers := 0, writer := false }

theorem rw_read_lock_preserves_wf (s : RwState) (hWf : rwWf s) :
    rwWf (rwReadLock s) := by
  cases s with
  | mk readers writer rw ww =>
    rcases hWf with ⟨hExcl, hNoLost⟩
    simp only at hExcl hNoLost
    by_cases hOk : writer = false ∧ ww = 0
    · rcases hOk with ⟨hW, hWW⟩
      simp only [rwWf, rwReadLock, hW, hWW, and_self, ↓reduceIte]
      constructor
      · intro ⟨_, hT⟩; exact Bool.noConfusion hT
      · intro ⟨hZ, _⟩; omega
    · simp only [rwWf, rwReadLock, hOk, ↓reduceIte]
      constructor
      · exact hExcl
      · intro ⟨hR0, hW0, _⟩
        have hWWPos : ww > 0 := by
          by_cases hww0 : ww = 0
          · exfalso; exact hOk ⟨hW0, hww0⟩
          · omega
        exact hNoLost ⟨hR0, hW0, Or.inr hWWPos⟩

theorem rw_read_unlock_preserves_wf (s : RwState) (hWf : rwWf s) (hActive : s.readers > 0) :
    rwWf (rwReadUnlock s) := by
  cases s with
  | mk readers writer rw ww =>
    rcases hWf with ⟨hExcl, hNoLost⟩
    simp only at hExcl hNoLost hActive
    have hWFalse : writer = false := by
      cases writer
      · rfl
      · exfalso; exact hExcl ⟨hActive, rfl⟩
    by_cases hGt : readers > 1
    · simp only [rwWf, rwReadUnlock, hGt, ↓reduceIte, hWFalse]
      constructor
      · intro ⟨_, hT⟩; exact Bool.noConfusion hT
      · intro ⟨hZ, _⟩; omega
    · by_cases hWW : ww > 0
      · simp only [rwWf, rwReadUnlock, hGt, hWW, ↓reduceIte]
        constructor
        · intro ⟨hR, _⟩; omega
        · intro ⟨_, hF, _⟩; exact Bool.noConfusion hF
      · by_cases hRW : rw > 0
        · simp only [rwWf, rwReadUnlock, hGt, hWW, hRW, ↓reduceIte]
          constructor
          · intro ⟨_, hT⟩; exact Bool.noConfusion hT
          · intro ⟨hZ, _⟩; omega
        · simp only [rwWf, rwReadUnlock, hGt, hWW, hRW, ↓reduceIte]
          constructor
          · intro ⟨hR, _⟩; omega
          · intro ⟨_, _, hOr⟩
            rcases hOr with h1 | h2
            · exact h1
            · exact h2

theorem rw_write_lock_preserves_wf (s : RwState) (hWf : rwWf s) :
    rwWf (rwWriteLock s) := by
  cases s with
  | mk readers writer rw ww =>
    rcases hWf with ⟨hExcl, hNoLost⟩
    simp only at hExcl hNoLost
    by_cases hFree : readers = 0 ∧ writer = false
    · rcases hFree with ⟨hR0, hW0⟩
      simp only [rwWf, rwWriteLock, hR0, hW0, and_self, ↓reduceIte]
      constructor
      · intro ⟨hPos, _⟩; omega
      · intro ⟨_, hF, _⟩; exact Bool.noConfusion hF
    · simp only [rwWf, rwWriteLock, hFree, ↓reduceIte]
      constructor
      · exact hExcl
      · intro ⟨hR0, hW0, _⟩
        exact hFree ⟨hR0, hW0⟩

theorem rw_write_unlock_preserves_wf (s : RwState) (hWf : rwWf s) (hHeld : s.writer = true) :
    rwWf (rwWriteUnlock s) := by
  cases s with
  | mk readers writer rw ww =>
    rcases hWf with ⟨hExcl, hNoLost⟩
    simp only at hExcl hNoLost hHeld
    have hR0 : readers = 0 := by
      by_cases hr : readers > 0
      · exfalso; exact hExcl ⟨hr, hHeld⟩
      · omega
    by_cases hWW : ww > 0
    · simp only [rwWf, rwWriteUnlock, hWW, ↓reduceIte, hR0]
      constructor
      · intro ⟨hPos, _⟩; omega
      · intro ⟨_, hF, _⟩; exact Bool.noConfusion hF
    · by_cases hRW : rw > 0
      · simp only [rwWf, rwWriteUnlock, hWW, hRW, ↓reduceIte]
        constructor
        · intro ⟨_, hT⟩; exact Bool.noConfusion hT
        · intro ⟨hZ, _⟩; omega
      · simp only [rwWf, rwWriteUnlock, hWW, hRW, ↓reduceIte]
        constructor
        · intro ⟨hPos, _⟩; omega
        · intro ⟨_, _, hOr⟩
          rcases hOr with h1 | h2
          · exact h1
          · exact h2

structure RaceState where
  won       : Bool
  winners   : Nat
  cancelled : Bool
  deriving Repr, DecidableEq

def raceWf (s : RaceState) : Prop :=
  s.winners = (if s.won then 1 else 0) ∧
  (s.won = true → s.cancelled = true)

def raceSucceed (s : RaceState) : RaceState :=
  if s.won = false then
    { won := true, winners := s.winners + 1, cancelled := true }
  else
    s

theorem race_succeed_unique_winner_and_cancels (s : RaceState) (hWf : raceWf s) :
    raceWf (raceSucceed s) ∧ (raceSucceed s).winners ≤ 1 := by
  cases s with
  | mk won winners cancelled =>
    rcases hWf with ⟨hWin, hCanc⟩
    simp only at hWin hCanc
    cases won
    · simp only [raceWf, raceSucceed, Bool.false_eq_true, ↓reduceIte] at *
      exact ⟨⟨by omega, fun _ => trivial⟩, by omega⟩
    · simp only [raceWf, raceSucceed, Bool.true_eq_false, ↓reduceIte] at *
      exact ⟨⟨hWin, hCanc⟩, by omega⟩

end Gambit.ModernDesign.FiberChannelsAndSyncPrimitives
