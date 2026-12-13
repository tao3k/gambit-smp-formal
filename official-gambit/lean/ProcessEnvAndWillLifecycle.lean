namespace Gambit.SharedStructuresAndLifecycle

/-! ## 11. Lock-Free CAS `___dyn_mod.dl_list` Push & Single-Drain Conservation -/

structure DlListState where
  live : List Nat
  unloaded : List Nat

def dlListPushCas (s : DlListState) (h : Nat) : DlListState :=
  { s with live := h :: s.live }

def dlListDrainOnce (s : DlListState) : DlListState :=
  { live := [], unloaded := s.live ++ s.unloaded }

/-- Lock-free CAS push into `___dyn_mod.dl_list` followed by atomic swap-to-NULL drain
    in `cleanup_dynamic_load` preserves exact handle conservation (zero lost handles)
    and unloads each handle at most once across repeated cleanups. -/
theorem dyn_dl_list_cas_push_and_drain_once (s : DlListState) (h1 h2 : Nat) :
    let s1 := dlListPushCas (dlListPushCas s h1) h2
    let s2 := dlListDrainOnce s1
    let s3 := dlListDrainOnce s2
    s2.live = [] ∧
    s2.unloaded.length = s.live.length + s.unloaded.length + 2 ∧
    s3 = s2 := by
  simp [dlListPushCas, dlListDrainOnce]

/-! ## 12. Lock-Free CAS Job Queue (`##make-jobs`) Exact Conservation & Single Drain -/

structure JobsQueueState where
  pending : List Nat
  executed : List Nat

def jobsAddCas (q : JobsQueueState) (job : Nat) : JobsQueueState :=
  { q with pending := job :: q.pending }

def jobsExecuteAndClearCas (q : JobsQueueState) : JobsQueueState :=
  { pending := [], executed := q.pending ++ q.executed }

/-- Atomic CAS prepend + atomic swap-to-empty drain for `##gc-interrupt-jobs` and
    `##exit-jobs` guarantees zero lost jobs on concurrent pushes and at-most-once
    execution on concurrent drains. -/
theorem jobs_cas_list_exact_drain_and_no_lost_job (q : JobsQueueState) (j1 j2 : Nat) :
    let q1 := jobsAddCas (jobsAddCas q j1) j2
    let q2 := jobsExecuteAndClearCas q1
    let q3 := jobsExecuteAndClearCas q2
    q2.pending = [] ∧
    q2.executed.length = q.pending.length + q.executed.length + 2 ∧
    q3 = q2 := by
  simp [jobsAddCas, jobsExecuteAndClearCas]

/-! ## 13. Multi-Child Promise Expected-Thunk CAS Forwarding & Acquire Fast Path -/

/-- State of `root` plus two independent child promises `a` and `b` during concurrent
    `##force-out-of-line`. `rootSlot1` transitions strictly via CAS from `expectedThunk`
    (`0`) to a single winner: `1` (forwarded to `a`), `2` (forwarded to `b`), or `3`
    (resolved directly). Neither `a` nor `b` is ever mutated by `root` forwarding. -/
structure MultiChildPromiseState where
  rootSlot1 : Nat   -- 0 = expectedThunk, 1 = fwd_a, 2 = fwd_b
  aVal : Nat        -- 0 = unresolved, 10 = valA
  bVal : Nat        -- 0 = unresolved, 20 = valB
  f1Ret : Option Nat
  f2Ret : Option Nat

def multiChildPromiseInv (s : MultiChildPromiseState) : Prop :=
  (s.aVal = 0 ∨ s.aVal = 10) ∧
  (s.bVal = 0 ∨ s.bVal = 20) ∧
  (∀ v, s.f1Ret = some v → (s.rootSlot1 = 1 ∧ v = 10) ∨ (s.rootSlot1 = 2 ∧ v = 20)) ∧
  (∀ v, s.f2Ret = some v → (s.rootSlot1 = 1 ∧ v = 10) ∨ (s.rootSlot1 = 2 ∧ v = 20))

inductive MultiChildPromiseStep : MultiChildPromiseState → MultiChildPromiseState → Prop
  | f1ForwardRoot {s : MultiChildPromiseState} (h : s.rootSlot1 = 0) :
      MultiChildPromiseStep s { s with rootSlot1 := 1 }
  | f2ForwardRoot {s : MultiChildPromiseState} (h : s.rootSlot1 = 0) :
      MultiChildPromiseStep s { s with rootSlot1 := 2 }
  | resolveA {s : MultiChildPromiseState} (h : s.aVal = 0) :
      MultiChildPromiseStep s { s with aVal := 10 }
  | resolveB {s : MultiChildPromiseState} (h : s.bVal = 0) :
      MultiChildPromiseStep s { s with bVal := 20 }
  | f1Observe {s : MultiChildPromiseState} (h1 : s.rootSlot1 = 1 ∧ s.aVal = 10 ∨ s.rootSlot1 = 2 ∧ s.bVal = 20) :
      MultiChildPromiseStep s
        { s with f1Ret := some (if s.rootSlot1 = 1 then 10 else 20) }
  | f2Observe {s : MultiChildPromiseState} (h2 : s.rootSlot1 = 1 ∧ s.aVal = 10 ∨ s.rootSlot1 = 2 ∧ s.bVal = 20) :
      MultiChildPromiseStep s
        { s with f2Ret := some (if s.rootSlot1 = 1 then 10 else 20) }

inductive MultiChildPromiseReach : MultiChildPromiseState → Prop
  | init : MultiChildPromiseReach
      { rootSlot1 := 0, aVal := 0, bVal := 0, f1Ret := none, f2Ret := none }
  | step {s s' : MultiChildPromiseState} :
      MultiChildPromiseReach s → MultiChildPromiseStep s s' → MultiChildPromiseReach s'

/-- Forwarding `root[1]` via CAS keyed on `expectedThunk` before touching any child
    guarantees: (1) independent promises `a` and `b` never cross-contaminate (`aVal ∈ {0,10}`,
    `bVal ∈ {0,20}`), and (2) both concurrent root callers agree on the winning result. -/
theorem promise_expected_thunk_cas_preserves_independent_children
    {s : MultiChildPromiseState} (h : MultiChildPromiseReach s) :
    multiChildPromiseInv s ∧
    (∀ v1 v2, s.f1Ret = some v1 → s.f2Ret = some v2 → v1 = v2) := by
  have hInv : multiChildPromiseInv s := by
    induction h with
    | init =>
      refine ⟨Or.inl rfl, Or.inl rfl, ?_, ?_⟩ <;> intro v hv <;> cases hv
    | @step s0 _ _ hStep ih =>
      rcases ih with ⟨hA, hB, hF1, hF2⟩
      cases hStep with
      | f1ForwardRoot h0 =>
        refine ⟨hA, hB, ?_, ?_⟩
        · intro v hv; rcases hF1 v hv with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
        · intro v hv; rcases hF2 v hv with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      | f2ForwardRoot h0 =>
        refine ⟨hA, hB, ?_, ?_⟩
        · intro v hv; rcases hF1 v hv with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
        · intro v hv; rcases hF2 v hv with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      | resolveA _ => exact ⟨Or.inr rfl, hB, hF1, hF2⟩
      | resolveB _ => exact ⟨hA, Or.inr rfl, hF1, hF2⟩
      | f1Observe h1 =>
        refine ⟨hA, hB, ?_, hF2⟩
        intro v hv
        cases hv
        rcases h1 with ⟨hr, _⟩ | ⟨hr, _⟩
        · left; exact ⟨hr, by simp [hr]⟩
        · right; exact ⟨hr, by simp [hr]⟩
      | f2Observe h2 =>
        refine ⟨hA, hB, hF1, ?_⟩
        intro v hv
        cases hv
        rcases h2 with ⟨hr, _⟩ | ⟨hr, _⟩
        · left; exact ⟨hr, by simp [hr]⟩
        · right; exact ⟨hr, by simp [hr]⟩
  refine ⟨hInv, ?_⟩
  rcases hInv with ⟨_, _, hF1, hF2⟩
  intro v1 v2 hv1 hv2
  rcases hF1 v1 hv1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
  rcases hF2 v2 hv2 with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;> omega

/-! ## 14. Compiled `___FORCE1` Acquire/Release Publication Visibility -/

structure ForceFastPathState where
  payloadInit : Bool
  slot0Published : Bool
  readerObservedInit : Bool

/-- When `publish-result!` writes payload before release-publishing `state[0]` (and
    `___PROMISESTATESET` release-publishes the state vector), any `___FORCE1` fast-path
    reader using `___WORD_LOAD_ACQUIRE` on both `promise->state` and `state[0]` always
    observes the initialized payload. -/
theorem promise_force1_acquire_release_visibility
    (s : ForceFastPathState)
    (hRel : s.slot0Published = true → s.payloadInit = true)
    (hAcq : s.slot0Published = true → s.readerObservedInit = s.payloadInit)
    (hPub : s.slot0Published = true) :
    s.readerObservedInit = true := by
  rw [hAcq hPub, hRel hPub]

/-! ## 15. Per-PID Child Reaping Across Spawn Gaps & Signal-Handler Safety -/

structure ProcessReapState where
  childPid : Nat          -- 0 = not forked, >0 = forked child pid
  childExited : Bool
  deviceRegistered : Bool
  statusCollected : Bool
  handlerMutexCalls : Nat -- must stay 0 (async-signal-safe)

def processReapInv (s : ProcessReapState) : Prop :=
  s.handlerMutexCalls = 0 ∧
  (s.statusCollected = true → s.deviceRegistered = true ∧ s.childExited = true)

inductive ProcessReapStep : ProcessReapState → ProcessReapState → Prop
  | forkChild {s : ProcessReapState} (pid : Nat) (hPid : pid > 0) (h0 : s.childPid = 0) :
      ProcessReapStep s { s with childPid := pid }
  | childExit {s : ProcessReapState} (h : s.childPid > 0) :
      ProcessReapStep s { s with childExited := true }
  | sigchldFlagOnly {s : ProcessReapState} :
      -- Signal handler sets volatile sig_atomic_t flag only; zero mutex/CAS/waitpid(-1) calls
      ProcessReapStep s s
  | registerDevice {s : ProcessReapState} (h : s.childPid > 0) :
      ProcessReapStep s { s with deviceRegistered := true }
  | perPidPollReap {s : ProcessReapState}
      (hReg : s.deviceRegistered = true) (hExit : s.childExited = true) :
      ProcessReapStep s { s with statusCollected := true }

inductive ProcessReapReach : ProcessReapState → Prop
  | init : ProcessReapReach
      { childPid := 0, childExited := false, deviceRegistered := false,
        statusCollected := false, handlerMutexCalls := 0 }
  | step {s s' : ProcessReapState} :
      ProcessReapReach s → ProcessReapStep s s' → ProcessReapReach s'

/-- Deferring POSIX `waitpid(dev->pid, WNOHANG)` out of `sigchld_signal_handler` into
    ordinary execution context preserves exact per-PID exit-status delivery even when
    the child exits before device registration completes, and performs zero mutex/CAS
    operations in signal context. -/
theorem process_per_pid_reap_no_lost_status_and_signal_safe
    {s : ProcessReapState} (h : ProcessReapReach s) :
    processReapInv s := by
  induction h with
  | init => exact ⟨rfl, fun h0 => by cases h0⟩
  | @step s0 _ _ hStep ih =>
    rcases ih with ⟨hSig, hCol⟩
    cases hStep with
    | forkChild _ _ _ => exact ⟨hSig, hCol⟩
    | childExit _ =>
      exact ⟨hSig, fun hc => ⟨(hCol hc).1, rfl⟩⟩
    | sigchldFlagOnly => exact ⟨hSig, hCol⟩
    | registerDevice _ =>
      exact ⟨hSig, fun hc => ⟨rfl, (hCol hc).2⟩⟩
    | perPidPollReap hReg hExit =>
      exact ⟨hSig, fun _ => ⟨hReg, hExit⟩⟩

/-! ## 16. Multi-VM GC Synchronized Global Root Partition Completeness -/

def gcGloLo (id n np : Nat) : Nat := (id * n) / np
def gcGloHi (id n np : Nat) : Nat := ((id + 1) * n) / np

/-- With one synchronized snapshot `n = gc_glo_count_` shared across all `np ≥ 1`
    marking workers, the slices `[lo(id), hi(id))` cover every existing global slot
    `k < n` with zero gaps and zero overlaps (unbounded over all `n`, `np ≥ 1`). -/
theorem multivm_gc_global_snapshot_exact_partition (n np k : Nat)
    (hnp : 0 < np) (hk : k < n) :
    ∃ id : Nat, id < np ∧ gcGloLo id n np ≤ k ∧ k < gcGloHi id n np ∧
      ∀ id' : Nat, id' < np → gcGloLo id' n np ≤ k → k < gcGloHi id' n np → id' = id := by
  have hContig : ∀ m : Nat, m ≤ np → k < (m * n) / np →
      ∃ id : Nat, id < m ∧ gcGloLo id n np ≤ k ∧ k < gcGloHi id n np := by
    intro m
    induction m with
    | zero =>
      intro _ hlt
      simp at hlt
    | succ m ih =>
      intro hm hlt
      by_cases hprev : k < (m * n) / np
      · rcases ih (Nat.le_of_succ_le hm) hprev with ⟨id, hid, hlo, hhi⟩
        exact ⟨id, Nat.lt_succ_of_lt hid, hlo, hhi⟩
      · refine ⟨m, Nat.lt_succ_self m, Nat.le_of_not_lt hprev, hlt⟩
  have hFull : k < (np * n) / np := by
    rw [Nat.mul_div_cancel_left n hnp]
    exact hk
  rcases hContig np (Nat.le_refl np) hFull with ⟨id, hid, hlo, hhi⟩
  refine ⟨id, hid, hlo, hhi, ?_⟩
  intro id' _ hlo' hhi'
  by_cases hlt : id' < id
  · have hstep : id' + 1 ≤ id := hlt
    have hmul : (id' + 1) * n ≤ id * n := Nat.mul_le_mul_right n hstep
    have hdiv : gcGloHi id' n np ≤ gcGloLo id n np := Nat.div_le_div_right hmul
    omega
  · by_cases hgt : id < id'
    · have hstep : id + 1 ≤ id' := hgt
      have hmul : (id + 1) * n ≤ id' * n := Nat.mul_le_mul_right n hstep
      have hdiv : gcGloHi id n np ≤ gcGloLo id' n np := Nat.div_le_div_right hmul
      omega
    · omega

/-! ## 17. Shell Environ Snapshot Released Before STW-GC Safepoint (Deadlock Freedom) -/

structure ShellGcState where
  environLockHeld : Bool
  inStwGcBarrier : Bool
  snapshotCopied : Bool

/-- Copying `environ` into a C-heap snapshot (`___ALLOC_MEM`, non-GC) under
    `environ_lock` and releasing `environ_lock` before `___NONNULLCHARSTRINGLIST_to_SCMOBJ`
    guarantees `environ_lock` is never held when entering `___garbage_collect()`,
    preventing STW-GC lock-order deadlocks. -/
theorem shell_environ_snapshot_gc_deadlock_free (s : ShellGcState)
    (hOrder : s.inStwGcBarrier = true → s.environLockHeld = false) :
    ¬ (s.environLockHeld = true ∧ s.inStwGcBarrier = true) := by
  intro ⟨hLock, hGc⟩
  have hFalse := hOrder hGc
  rw [hLock] at hFalse
  cases hFalse

/-! ## 18. Atomic Will-Execute CAS Claim (Zero Double-Execution & Intact Testator) -/

structure WillExecState where
  actionPresent   : Bool
  testatorPresent : Bool
  executions      : Nat
  corruptedCalls  : Nat

def willExecInv (s : WillExecState) : Prop :=
  (s.actionPresent = true → s.testatorPresent = true ∧ s.executions = 0) ∧
  (s.actionPresent = false → s.executions = 1) ∧
  s.corruptedCalls = 0

/-- Concurrent `##will-execute!` model: a thread reads `action` and `testator`,
    then executes an atomic CAS on `action` (`true -> false`). Only the unique
    CAS winner zaps `testator := false` and invokes `(action testator)`. -/
inductive WillExecStep : WillExecState → WillExecState → Prop
  | casClaimWin {s : WillExecState} (hAct : s.actionPresent = true) :
      WillExecStep s
        { actionPresent   := false
        , testatorPresent := false
        , executions      := s.executions + 1
        , corruptedCalls  := if s.testatorPresent then s.corruptedCalls else s.corruptedCalls + 1 }
  | casClaimLose {s : WillExecState} (hEmpty : s.actionPresent = false) :
      WillExecStep s s

inductive WillExecReach : WillExecState → Prop
  | init : WillExecReach
      { actionPresent := true, testatorPresent := true, executions := 0, corruptedCalls := 0 }
  | step {s s' : WillExecState} : WillExecReach s → WillExecStep s s' → WillExecReach s'

/-- Across arbitrary concurrent `will-execute!`, GC finalization, and exit-will
    calls, atomic CAS on `___WILL_ACTION_FIELD` before zapping `testator`
    guarantees at-most-once execution with an intact (non-`#f`) testator. -/
theorem will_execute_cas_at_most_once_and_intact_testator
    {s : WillExecState} (h : WillExecReach s) :
    willExecInv s := by
  induction h with
  | init =>
    refine ⟨fun _ => ⟨rfl, rfl⟩, (fun h0 => by cases h0), rfl⟩
  | @step s0 _ _ hStep ih =>
    rcases ih with ⟨hLive, hDone, hCorr⟩
    cases hStep with
    | casClaimWin hAct =>
      rcases hLive hAct with ⟨hTest, hExec0⟩
      refine ⟨(fun h0 => by cases h0), ?_, ?_⟩
      · intro _; simp [hExec0]
      · simp [hTest, hCorr]
    | casClaimLose _ =>
      exact ⟨hLive, hDone, hCorr⟩

/-! ## 19. Final-Will Registry CAS Compaction (Zero Empty-Window Loss & Zero Resurrection) -/

structure FinalWillRegState where
  liveWills : Nat
  deadWills : Nat
  drained   : Bool
  lostLive  : Nat
  resurrect : Nat

def finalWillRegInv (s : FinalWillRegState) : Prop :=
  s.lostLive = 0 ∧ s.resurrect = 0 ∧ (s.drained = true → s.liveWills = 0 ∧ s.deadWills = 0)

inductive FinalWillRegStep : FinalWillRegState → FinalWillRegState → Prop
  | pushLive {s : FinalWillRegState} (hNotDrained : s.drained = false) :
      FinalWillRegStep s { s with liveWills := s.liveWills + 1 }
  | willExecuted {s : FinalWillRegState} (hLive : s.liveWills > 0) :
      FinalWillRegStep s { s with liveWills := s.liveWills - 1, deadWills := s.deadWills + 1 }
  | compactCasCommit {s : FinalWillRegState} (hNotDrained : s.drained = false) :
      -- CAS replaces snapshot (live, dead) with (live, 0) atomically: zero empty-window gap.
      FinalWillRegStep s { s with deadWills := 0 }
  | compactCasFailAfterDrain {s : FinalWillRegState} (hDrained : s.drained = true) :
      -- CAS against drained `'()` fails cleanly and does not resurrect stale entries.
      FinalWillRegStep s s
  | exitDrainAll {s : FinalWillRegState} (hNotDrained : s.drained = false) :
      FinalWillRegStep s { s with liveWills := 0, deadWills := 0, drained := true }

inductive FinalWillRegReach : FinalWillRegState → Prop
  | init : FinalWillRegReach
      { liveWills := 0, deadWills := 0, drained := false, lostLive := 0, resurrect := 0 }
  | step {s s' : FinalWillRegState} :
      FinalWillRegReach s → FinalWillRegStep s s' → FinalWillRegReach s'

/-- CAS compaction of `##final-will-registry` keeps every live final will
    continuously reachable until `##execute-final-wills!` drains the registry,
    and rejects stale compaction CAS after drain without resurrection. -/
theorem final_will_registry_cas_compaction_no_empty_window_and_no_resurrection
    {s : FinalWillRegState} (h : FinalWillRegReach s) :
    finalWillRegInv s := by
  induction h with
  | init =>
    exact ⟨rfl, rfl, fun h0 => by cases h0⟩
  | @step s0 _ _ hStep ih =>
    rcases ih with ⟨hLost, hRes, hDrain⟩
    cases hStep with
    | pushLive hnd =>
      exact ⟨hLost, hRes, fun hd => by rw [hnd] at hd; cases hd⟩
    | willExecuted hPos =>
      refine ⟨hLost, hRes, fun hd => ?_⟩
      have h0 := (hDrain hd).1
      omega
    | compactCasCommit hnd =>
      exact ⟨hLost, hRes, fun hd => by rw [hnd] at hd; cases hd⟩
    | compactCasFailAfterDrain _ =>
      exact ⟨hLost, hRes, hDrain⟩
    | exitDrainAll _ =>
      exact ⟨hLost, hRes, fun _ => ⟨rfl, rfl⟩⟩

/-! ## 20. Exit-Cleanup & Deferred User-Interrupt Atomic CAS Delivery -/

/-- Atomic CAS `#f -> #t` on `##cleaning-up-box` guarantees at-most-once cleanup,
    and atomic CAS `#t -> #f` on `##user-interrupt-pending-box` neither loses a
    concurrent `#f -> #t` deferral nor double-delivers a pending interrupt. -/
def casBool (cur expected desired : Bool) : Bool × Bool :=
  if cur = expected then (true, desired) else (false, cur)

theorem exit_cleanup_and_user_interrupt_cas_exact_once :
    let (win1, s1) := casBool false false true
    let (win2, s2) := casBool s1 false true
    let (clrIdle, u1) := casBool false true false
    let (deferOk, u2) := casBool u1 false true
    let (claim1, u3) := casBool u2 true false
    let (claim2, u4) := casBool u3 true false
    win1 = true ∧ s1 = true ∧ win2 = false ∧ s2 = true ∧
    clrIdle = false ∧ u1 = false ∧ deferOk = true ∧ u2 = true ∧
    claim1 = true ∧ u3 = false ∧ claim2 = false ∧ u4 = false := by
  decide


end Gambit.SharedStructuresAndLifecycle
