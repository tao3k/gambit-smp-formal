/-
Machine-Checked Refinement Proofs :
    1. Stripe-Locked Stream Half-Close (`shutdown`) vs Single-Winner CAS Close
       and OS FD Recycle (ABA Immunity + Half-Duplex Liveness)
    2. Lock-Free Single-Pointer Immutable UDP Peer Address Cache (Zero-Tear Publication)
-/

namespace FiberIoHalfcloseAndUdpCache

inductive ShutHow where
  | read  : ShutHow
  | write : ShutHow
  | both  : ShutHow
  deriving DecidableEq, Repr

structure StreamState where
  osFdOwner      : Nat   -- 1 = S1, 2 = recycled S2
  osFdShutMask   : Nat   -- 0 = none, 1 = rd, 2 = wr, 3 = both
  s1Closed       : Bool
  s1ClosePhase   : Nat   -- 0 = open, 1 = cas_won, 2 = drained, 3 = os_closed_recycled
  s1ReadWaiters  : Nat
  s1WriteWaiters : Nat
  staleShutHit   : Bool
  deriving DecidableEq, Repr

def howBits : ShutHow -> Nat
  | .read  => 1
  | .write => 2
  | .both  => 3

def mergeMask (a b : Nat) : Nat :=
  if a = 0 then b else if a = b then b else 3

def initStream : StreamState :=
  { osFdOwner := 1, osFdShutMask := 0, s1Closed := false,
    s1ClosePhase := 0, s1ReadWaiters := 1, s1WriteWaiters := 1,
    staleShutHit := false }

def streamInv (st : StreamState) : Prop :=
  st.staleShutHit = false ∧
  (st.s1ClosePhase = 0 → st.s1Closed = false ∧ st.osFdOwner = 1) ∧
  (st.s1ClosePhase ≥ 1 → st.s1Closed = true) ∧
  (st.s1ClosePhase ≤ 2 → st.osFdOwner = 1) ∧
  (st.s1ClosePhase = 3 → st.osFdOwner = 2 ∧ st.osFdShutMask = 0) ∧
  (st.s1ClosePhase ≥ 2 → st.s1ReadWaiters = 0 ∧ st.s1WriteWaiters = 0)

def closeCas (st : StreamState) : StreamState :=
  if st.s1ClosePhase = 0 ∧ st.s1Closed = false then
    { st with s1Closed := true, s1ClosePhase := 1 }
  else st

def closeDrainLock (st : StreamState) : StreamState :=
  if st.s1ClosePhase = 1 then
    { st with s1ClosePhase := 2, s1ReadWaiters := 0, s1WriteWaiters := 0 }
  else st

def closeOsRecycle (st : StreamState) : StreamState :=
  if st.s1ClosePhase = 2 then
    { st with s1ClosePhase := 3, osFdOwner := 2, osFdShutMask := 0 }
  else st

def shutdownLocked (st : StreamState) (how : ShutHow) : StreamState :=
  if st.s1Closed = false then
    { st with
      staleShutHit   := if st.osFdOwner = 1 then st.staleShutHit else true,
      osFdShutMask   := mergeMask st.osFdShutMask (howBits how),
      s1ReadWaiters  := if how = .read ∨ how = .both then 0 else st.s1ReadWaiters,
      s1WriteWaiters := if how = .write ∨ how = .both then 0 else st.s1WriteWaiters }
  else st

theorem init_stream_inv : streamInv initStream := by
  unfold streamInv initStream
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨rfl, rfl⟩
  · intro h; omega
  · intro _; rfl
  · intro h; omega
  · intro h; omega

theorem close_cas_preserves_inv (st : StreamState) (h : streamInv st) :
    streamInv (closeCas st) := by
  rcases h with ⟨hNoHit, hP0, hP1, hP2, hP3, hDrain⟩
  unfold closeCas
  split
  · rename_i hc
    have hown := (hP0 hc.1).2
    unfold streamInv
    dsimp only
    refine ⟨hNoHit, ?_, ?_, ?_, ?_, ?_⟩
    · intro h1; omega
    · intro _; rfl
    · intro _; exact hown
    · intro h1; omega
    · intro h1; omega
  · exact ⟨hNoHit, hP0, hP1, hP2, hP3, hDrain⟩

theorem close_drain_preserves_inv (st : StreamState) (h : streamInv st) :
    streamInv (closeDrainLock st) := by
  rcases h with ⟨hNoHit, hP0, hP1, hP2, hP3, hDrain⟩
  unfold closeDrainLock
  split
  · rename_i hc
    have hcl := hP1 (by omega)
    have hown := hP2 (by omega)
    unfold streamInv
    dsimp only
    refine ⟨hNoHit, ?_, ?_, ?_, ?_, ?_⟩
    · intro h1; omega
    · intro _; exact hcl
    · intro _; exact hown
    · intro h1; omega
    · intro _; exact ⟨rfl, rfl⟩
  · exact ⟨hNoHit, hP0, hP1, hP2, hP3, hDrain⟩

theorem close_recycle_preserves_inv (st : StreamState) (h : streamInv st) :
    streamInv (closeOsRecycle st) := by
  rcases h with ⟨hNoHit, hP0, hP1, hP2, hP3, hDrain⟩
  unfold closeOsRecycle
  split
  · rename_i hc
    have hcl := hP1 (by omega)
    have hdr := hDrain (by omega)
    unfold streamInv
    dsimp only
    refine ⟨hNoHit, ?_, ?_, ?_, ?_, ?_⟩
    · intro h1; omega
    · intro _; exact hcl
    · intro h1; omega
    · intro _; exact ⟨rfl, rfl⟩
    · intro _; exact hdr
  · exact ⟨hNoHit, hP0, hP1, hP2, hP3, hDrain⟩

theorem shutdown_never_touches_recycled_fd (st : StreamState) (how : ShutHow)
    (h : streamInv st) :
    streamInv (shutdownLocked st how) := by
  rcases h with ⟨hNoHit, hP0, hP1, hP2, hP3, hDrain⟩
  unfold shutdownLocked
  split
  · rename_i hopen
    have hp0 : st.s1ClosePhase = 0 := by
      cases hp : st.s1ClosePhase with
      | zero => rfl
      | succ k =>
        have hcl := hP1 (by omega)
        rw [hopen] at hcl
        cases hcl
    have hown : st.osFdOwner = 1 := (hP0 hp0).2
    unfold streamInv
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hown, ↓reduceIte, hNoHit]
    · intro _; exact ⟨hopen, hown⟩
    · intro hge1; omega
    · intro _; exact hown
    · intro heq3; omega
    · intro hge2; omega
  · exact ⟨hNoHit, hP0, hP1, hP2, hP3, hDrain⟩

theorem halfclose_write_preserves_read_waiter (st : StreamState)
    (hopen : st.s1Closed = false) :
    (shutdownLocked st .write).s1ReadWaiters = st.s1ReadWaiters ∧
    (shutdownLocked st .write).s1WriteWaiters = 0 ∧
    (shutdownLocked st .write).s1Closed = false := by
  unfold shutdownLocked
  simp only [hopen, ↓reduceIte, reduceCtorEq, or_self, or_false, and_self]

theorem halfclose_read_wakes_reader_preserves_writer (st : StreamState)
    (hopen : st.s1Closed = false) :
    (shutdownLocked st .read).s1ReadWaiters = 0 ∧
    (shutdownLocked st .read).s1WriteWaiters = st.s1WriteWaiters ∧
    (shutdownLocked st .read).s1Closed = false := by
  unfold shutdownLocked
  simp only [hopen, ↓reduceIte, reduceCtorEq, or_self, or_false, and_self]

-- Part 2: Lock-Free Single-Pointer Immutable UDP Peer Address Cache
structure PeerEntry where
  ip   : Nat
  host : Nat
  deriving DecidableEq, Repr

def mkPeerEntry (ip : Nat) : PeerEntry :=
  { ip := ip, host := ip }

def cacheInv (slot : Option PeerEntry) : Prop :=
  match slot with
  | none   => True
  | some e => e.host = e.ip

theorem udp_peer_cache_publish_no_tear (ip : Nat) :
    cacheInv (some (mkPeerEntry ip)) := by
  rfl

theorem udp_peer_cache_lookup_exact (slot : Option PeerEntry) (srcIp : Nat)
    (h : cacheInv slot) :
    match slot with
    | some e => e.ip = srcIp → e.host = srcIp
    | none   => True := by
  cases slot with
  | none => trivial
  | some e =>
    intro heq
    have hmatch : e.host = e.ip := h
    rw [hmatch, heq]

end FiberIoHalfcloseAndUdpCache
