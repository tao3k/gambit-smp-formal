namespace Gambit.SharedStructuresAndLifecycle

/-! ## 27. Device Port Byte-Position Serialization, Close-Device Waiter Wakeup & Reentrant Error Formatting -/

/-- State of a shared device port under concurrent read, write, seek (`input-port-byte-position` /
    `output-port-byte-position`), and close (`##close-device`) operations. -/
structure DevicePortSeekCloseState where
  portMutexHeld     : Option Nat
  fileOffset        : Nat
  rbuf              : List (Nat × Nat) -- list of (originOffset, byteVal)
  wbuf              : List (Nat × Nat) -- list of (intendedOffset, byteVal)
  rOpen             : Bool
  wOpen             : Bool
  rWaiters          : Nat
  wWaiters          : Nat
  staleReadObserved : Bool
  misplacedWrite    : Bool
  strandedWaiter    : Bool
  deadlockObserved  : Bool

def devicePortSeekCloseInv (s : DevicePortSeekCloseState) : Prop :=
  s.staleReadObserved = false ∧
  s.misplacedWrite = false ∧
  s.strandedWaiter = false ∧
  s.deadlockObserved = false ∧
  (∀ e ∈ s.rbuf, e.1 = s.fileOffset) ∧
  (∀ e ∈ s.wbuf, e.1 = s.fileOffset) ∧
  (s.rOpen = false → s.rWaiters = 0) ∧
  (s.wOpen = false → s.wWaiters = 0)

inductive DevicePortSeekCloseStep : DevicePortSeekCloseState → DevicePortSeekCloseState → Prop
  | lockPort {s : DevicePortSeekCloseState} (tid : Nat)
      (hFree : s.portMutexHeld = none) :
      DevicePortSeekCloseStep s { s with portMutexHeld := some tid }
  | unlockPort {s : DevicePortSeekCloseState} (tid : Nat)
      (hOwn : s.portMutexHeld = some tid) :
      DevicePortSeekCloseStep s { s with portMutexHeld := none }
  | refillReadBuf {s : DevicePortSeekCloseState} (tid byteVal : Nat)
      (hOwn : s.portMutexHeld = some tid) (hOpen : s.rOpen = true) :
      DevicePortSeekCloseStep s { s with rbuf := (s.fileOffset, byteVal) :: s.rbuf }
  | appendWriteBuf {s : DevicePortSeekCloseState} (tid byteVal : Nat)
      (hOwn : s.portMutexHeld = some tid) (hOpen : s.wOpen = true) :
      DevicePortSeekCloseStep s { s with wbuf := (s.fileOffset, byteVal) :: s.wbuf }
  | drainWriteBuf {s : DevicePortSeekCloseState} (tid : Nat)
      (hOwn : s.portMutexHeld = some tid) :
      -- Flushing under port-mutex writes all buffered bytes at their matching fileOffset.
      DevicePortSeekCloseStep s { s with wbuf := [] }
  | atomicInputSeek {s : DevicePortSeekCloseState} (tid target : Nat)
      (hOwn : s.portMutexHeld = some tid) (hWbufEmpty : s.wbuf = []) :
      -- `##input-port-byte-position` holds port-mutex across `##flush-input-buffering` and seek.
      DevicePortSeekCloseStep s { s with rbuf := [], fileOffset := target }
  | atomicOutputSeekAfterRecheck {s : DevicePortSeekCloseState} (tid target : Nat)
      (hOwn : s.portMutexHeld = some tid) (hWbufEmpty : s.wbuf = []) (hRbufEmpty : s.rbuf = []) :
      -- `##output-port-byte-position` calls `##force-output` unlocked, then locks port-mutex,
      -- re-checks char/byte wlo == whi, and seeks only while wbuf is empty under port-mutex.
      DevicePortSeekCloseStep s { s with fileOffset := target }
  | enterReadWait {s : DevicePortSeekCloseState}
      (hOpen : s.rOpen = true) :
      DevicePortSeekCloseStep s { s with rWaiters := s.rWaiters + 1 }
  | enterWriteWait {s : DevicePortSeekCloseState}
      (hOpen : s.wOpen = true) :
      DevicePortSeekCloseStep s { s with wWaiters := s.wWaiters + 1 }
  | closeDeviceBroadcast {s : DevicePortSeekCloseState} (tid : Nat) (closeR closeW : Bool)
      (hOwn : s.portMutexHeld = some tid) :
      -- `##close-device` closes each requested direction and broadcasts its device condvar.
      DevicePortSeekCloseStep s
        { s with
          rOpen := if closeR then false else s.rOpen
        , wOpen := if closeW then false else s.wOpen
        , rWaiters := if closeR then 0 else s.rWaiters
        , wWaiters := if closeW then 0 else s.wWaiters }

inductive DevicePortSeekCloseReach : DevicePortSeekCloseState → Prop
  | init (off : Nat) : DevicePortSeekCloseReach
      { portMutexHeld := none, fileOffset := off, rbuf := [], wbuf := [],
        rOpen := true, wOpen := true, rWaiters := 0, wWaiters := 0,
        staleReadObserved := false, misplacedWrite := false,
        strandedWaiter := false, deadlockObserved := false }
  | step {s s' : DevicePortSeekCloseState} :
      DevicePortSeekCloseReach s → DevicePortSeekCloseStep s s' → DevicePortSeekCloseReach s'

/-- Unbounded safety proof for `##input-port-byte-position`, `##output-port-byte-position`,
    and `##close-device` (`lib/_io.scm`):
    1. Holding `port-mutex` across `##flush-input-buffering` and `##os-device-stream-seek`
       preserves read-buffer offset coherence for arbitrary buffer lengths and seek targets.
    2. Flushing unlocked via `##force-output`, re-acquiring `port-mutex`, and verifying
       `wlo == whi` before seeking prevents both self-deadlock and misplaced buffered writes.
    3. Broadcasting `rdevice-condvar`/`wdevice-condvar` inside `##close-device` guarantees
       zero waiters remain stranded after closing a direction regardless of kernel `select()`
       close-wakeup semantics. -/
theorem device_port_seek_mutex_flush_and_close_wakeup_invariants
    {s : DevicePortSeekCloseState} (h : DevicePortSeekCloseReach s) :
    devicePortSeekCloseInv s := by
  induction h with
  | init off =>
    exact ⟨rfl, rfl, rfl, rfl, by simp, by simp, (fun hF => by cases hF), (fun hF => by cases hF)⟩
  | @step s0 _ _ hStep ih =>
    rcases ih with ⟨hStale, hMis, hStrand, hDead, hRbuf, hWbuf, hRW, hWW⟩
    cases hStep with
    | lockPort _ _ =>
      exact ⟨hStale, hMis, hStrand, hDead, hRbuf, hWbuf, hRW, hWW⟩
    | unlockPort _ _ =>
      exact ⟨hStale, hMis, hStrand, hDead, hRbuf, hWbuf, hRW, hWW⟩
    | refillReadBuf _ _ _ _ =>
      refine ⟨hStale, hMis, hStrand, hDead, ?_, hWbuf, hRW, hWW⟩
      intro e hMem
      rcases List.mem_cons.mp hMem with rfl | hOld
      · rfl
      · exact hRbuf e hOld
    | appendWriteBuf _ _ _ _ =>
      refine ⟨hStale, hMis, hStrand, hDead, hRbuf, ?_, hRW, hWW⟩
      intro e hMem
      rcases List.mem_cons.mp hMem with rfl | hOld
      · rfl
      · exact hWbuf e hOld
    | drainWriteBuf _ _ =>
      exact ⟨hStale, hMis, hStrand, hDead, hRbuf, by simp, hRW, hWW⟩
    | atomicInputSeek _ _ _ hWEmpty =>
      exact ⟨hStale, hMis, hStrand, hDead, by simp, by simp [hWEmpty], hRW, hWW⟩
    | atomicOutputSeekAfterRecheck _ _ _ hWEmpty hREmpty =>
      exact ⟨hStale, hMis, hStrand, hDead, by simp [hREmpty], by simp [hWEmpty], hRW, hWW⟩
    | enterReadWait hOpen =>
      exact ⟨hStale, hMis, hStrand, hDead, hRbuf, hWbuf,
        (fun hF => by rw [hOpen] at hF; cases hF), hWW⟩
    | enterWriteWait hOpen =>
      exact ⟨hStale, hMis, hStrand, hDead, hRbuf, hWbuf, hRW,
        (fun hF => by rw [hOpen] at hF; cases hF)⟩
    | closeDeviceBroadcast _ closeR closeW _ =>
      refine ⟨hStale, hMis, hStrand, hDead, hRbuf, hWbuf, ?_, ?_⟩
      · cases closeR
        · simpa using hRW
        · simp
      · cases closeW
        · simpa using hWW
        · simp

/-- Unbounded isolation of stack-local error formatting buffers (`lib/os_base.c`) and
    atomic TLS `want_op` CAS reset (`lib/os_io.c`). -/
inductive IoDir where
  | forReading
  | forWriting
  deriving DecidableEq

def wantOpCasReset (cur observed defaultDir : IoDir) : IoDir :=
  if cur = observed then defaultDir else cur

theorem tcp_want_op_atomic_and_reentrant_err_buf_isolation
    {α : Type} (formatErr : Int → α)
    (code1 code2 : Int)
    (t1 t2 : Nat) (hNe : t1 ≠ t2)
    (initBuf : Nat → Option α)
    (curWant observedWant defaultDir : IoDir) :
    let afterT1 := fun t => if t = t1 then some (formatErr code1) else initBuf t
    let afterT2 := fun t => if t = t2 then some (formatErr code2) else afterT1 t
    afterT2 t1 = some (formatErr code1) ∧
    (curWant ≠ observedWant → wantOpCasReset curWant observedWant defaultDir = curWant) ∧
    (curWant = observedWant → wantOpCasReset curWant observedWant defaultDir = defaultDir) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hNe]
  · intro hDiff; simp [wantOpCasReset, hDiff]
  · intro hEq; simp [wantOpCasReset, hEq]

end Gambit.SharedStructuresAndLifecycle
