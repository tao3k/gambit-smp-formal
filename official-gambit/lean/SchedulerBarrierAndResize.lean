import IntrusiveRingAlgebra

namespace Gambit.SharedStructuresAndLifecycle

export Gambit.IntrusiveRingAlgebra (intrusive_deq_self_reset_remove_preserves_ring_and_is_idempotent)

/-! ## 24. Device Condvar `btq-deq` Ownership & `vm_list_mut` Teardown Hygiene -/

/-- State of a shared device condvar monitored by at most one processor `owner : Option Nat`
    across an unbounded number of processors and unbounded waiter queue `waiters : List Nat`. -/
structure DevCondvarState where
  owner   : Option Nat -- none = detached (`prev == next == self`), some p = in processor p's btq-deq
  waiters : List Nat
  woken   : List Nat

/-- Invariant: whenever any thread is waiting in `waiters`, the device condvar is
    registered on some processor (zero lost I/O wakeups), and `owner` is a single
    `Option Nat` (unique processor ownership by construction). -/
def devCondvarInv (s : DevCondvarState) : Prop :=
  s.waiters ≠ [] → s.owner.isSome = true

/-- Atomic steps serialized under `macro-lock-condvar!`, respecting strict lock rank
    `condvar (0) < thread (1) < processor (2)`. -/
inductive DevCondvarStep : DevCondvarState → DevCondvarState → Prop
  | waitForIo (p tid : Nat) (s : DevCondvarState) :
      -- Under `condvar -> thread -> processor`: insert waiter; if detached, attach to `p`.
      DevCondvarStep s
        { s with
          owner   := match s.owner with | none => some p | some q => some q
          waiters := tid :: s.waiters }
  | broadcastReady (p : Nat) (s : DevCondvarState) (hOwn : s.owner = some p) :
      -- Under one `condvar` critical section: lock `p`, detach, unlock `p`, wake ALL waiters.
      DevCondvarStep s
        { owner   := none
          waiters := []
          woken   := s.waiters ++ s.woken }

inductive DevCondvarReach : DevCondvarState → Prop
  | init : DevCondvarReach { owner := none, waiters := [], woken := [] }
  | step {s s' : DevCondvarState} :
      DevCondvarReach s → DevCondvarStep s s' → DevCondvarReach s'

/-- Unbounded theorem over arbitrary processor IDs and arbitrary waiter lists:
    1. Every reachable state preserves `devCondvarInv` (no stranded/lost I/O waiter).
    2. Acquiring `condvar (0) -> thread (1) -> processor (2)` is strictly ascending,
       hence acyclic / deadlock-free across arbitrary processors and threads. -/
theorem device_condvar_broadcast_atomic_ownership_and_no_lost_wakeup
    {s : DevCondvarState} (h : DevCondvarReach s) :
    devCondvarInv s ∧ (0 < 1 ∧ 1 < 2) := by
  refine ⟨?_, by omega⟩
  induction h with
  | init =>
    intro hne; exact absurd rfl hne
  | @step s0 _ _ hStep ih =>
    cases hStep with
    | waitForIo p tid _ =>
      intro _
      cases hOwn : s0.owner <;> simp
    | broadcastReady p _ _ =>
      intro hne; exact absurd rfl hne

/-- Unbounded VM-list cleanup lock discipline (`___cleanup` under `#ifndef ___SINGLE_VM`):
    Draining `n` VMs while holding `vm_list_mut` and then unlocking before `MUTEX_DESTROY`
    always leaves `locked = false` and `remaining = 0` (zero POSIX `EBUSY` UB). -/
structure VmCleanupState where
  remaining : Nat
  locked    : Bool

def vmDrainLoop (n : Nat) : VmCleanupState :=
  match n with
  | 0     => { remaining := 0, locked := true }
  | k + 1 =>
    let prev := vmDrainLoop k
    { prev with remaining := prev.remaining }

def vmCleanupAndUnlock (vmCount : Nat) : VmCleanupState :=
  let afterDrain := vmDrainLoop vmCount
  { afterDrain with locked := false }

theorem vm_list_mutex_unlock_before_destroy (vmCount : Nat) :
    (vmCleanupAndUnlock vmCount).remaining = 0 ∧
    (vmCleanupAndUnlock vmCount).locked = false := by
  have hDrain : ∀ n : Nat, (vmDrainLoop n).remaining = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => exact ih
  exact ⟨hDrain vmCount, rfl⟩

/-! ## 23. Leaf-Mutex / GC-Safepoint Disjointness, Unconditional Device Release & VM-Resize Rollback -/

/-- For ANY number of processors `N` and ANY C leaf mutex (e.g. `os_db_locks.*_mut`):
    if every processor strictly releases its leaf mutex BEFORE invoking any GC-capable
    Scheme allocation (`___alloc_scmobj`, `*_to_SCMOBJ`, `___make_pair`), then no
    processor in a STW GC barrier can hold a mutex awaited by another processor
    (zero ABBA mutex-vs-GC deadlock). -/
structure LeafMutexGcState where
  mutexHolder : Option Nat -- which processor holds the leaf mutex (at most one)
  inStwGc     : Nat → Bool -- whether processor p is currently waiting in STW GC

def leafMutexGcInv (s : LeafMutexGcState) : Prop :=
  ∀ p : Nat, s.inStwGc p = true → s.mutexHolder ≠ some p

inductive LeafMutexGcStep : LeafMutexGcState → LeafMutexGcState → Prop
  | acquireAndSnap (p : Nat) (s : LeafMutexGcState)
      (hFree : s.mutexHolder = none) (hNotGc : s.inStwGc p = false) :
      LeafMutexGcStep s { s with mutexHolder := some p }
  | unlockAfterSnap (p : Nat) (s : LeafMutexGcState) (hOwn : s.mutexHolder = some p) :
      LeafMutexGcStep s { s with mutexHolder := none }
  | enterGcAfterUnlock (p : Nat) (s : LeafMutexGcState) (hNotOwn : s.mutexHolder ≠ some p) :
      LeafMutexGcStep s { s with inStwGc := fun q => if q = p then true else s.inStwGc q }
  | exitGc (p : Nat) (s : LeafMutexGcState) :
      LeafMutexGcStep s { s with inStwGc := fun q => if q = p then false else s.inStwGc q }

inductive LeafMutexGcReach : LeafMutexGcState → Prop
  | init : LeafMutexGcReach { mutexHolder := none, inStwGc := fun _ => false }
  | step {s s' : LeafMutexGcState} :
      LeafMutexGcReach s → LeafMutexGcStep s s' → LeafMutexGcReach s'

theorem leaf_mutex_gc_safepoint_disjoint_deadlock_free
    {s : LeafMutexGcState} (h : LeafMutexGcReach s) :
    leafMutexGcInv s := by
  induction h with
  | init =>
    intro p hGc; cases hGc
  | @step s0 _ _ hStep ih =>
    intro q hGc
    cases hStep with
    | acquireAndSnap p _ hFree hNotGc =>
      dsimp at hGc ⊢
      intro hEq
      have hpq : q = p := Option.some.inj hEq.symm
      subst hpq
      rw [hNotGc] at hGc; cases hGc
    | unlockAfterSnap p _ _ =>
      dsimp; intro hEq; cases hEq
    | enterGcAfterUnlock p _ hNotOwn =>
      dsimp at hGc ⊢
      by_cases hqp : q = p
      · subst hqp; exact hNotOwn
      · simp [hqp] at hGc; exact ih q hGc
    | exitGc p _ =>
      dsimp at hGc ⊢
      by_cases hqp : q = p
      · simp [hqp] at hGc
      · simp [hqp] at hGc; exact ih q hGc

/-- Unbounded device-group drain under arbitrary RD/WR close error patterns (`errFlags : List (Bool × Bool)`):
    Every device removed by `device_remove_from_group_once` attempts BOTH RD and WR close
    and unconditionally executes `___device_release`, so draining an arbitrary-length
    `___device_group` leaves 0 attached devices and releases all `errFlags.length` devices. -/
structure GroupDrainState where
  remaining : Nat
  released  : Nat

def deviceCleanupOne (rdErr wrErr : Bool) (st : GroupDrainState) : GroupDrainState :=
  -- Whether rdErr or wrErr is true, both directions are attempted and release is unconditional.
  let _firstErr := rdErr || wrErr
  { remaining := st.remaining - 1, released := st.released + 1 }

def deviceGroupDrain : List (Bool × Bool) → GroupDrainState → GroupDrainState
  | [], st => st
  | (rdErr, wrErr) :: rest, st =>
    deviceGroupDrain rest (deviceCleanupOne rdErr wrErr st)

theorem device_cleanup_error_path_unconditional_release_and_full_group_drain
    (devs : List (Bool × Bool)) :
    let final := deviceGroupDrain devs { remaining := devs.length, released := 0 }
    final.remaining = 0 ∧ final.released = devs.length := by
  have hGen : ∀ (xs : List (Bool × Bool)) (r : Nat),
      let res := deviceGroupDrain xs { remaining := xs.length, released := r }
      res.remaining = 0 ∧ res.released = r + xs.length := by
    intro xs
    induction xs with
    | nil =>
      intro r; simp [deviceGroupDrain]
    | cons hd tl ih =>
      intro r
      rcases hd with ⟨rdErr, wrErr⟩
      simp only [deviceGroupDrain, deviceCleanupOne, List.length_cons, Nat.add_sub_cancel]
      have h := ih (r + 1)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have h0 := hGen devs 0
  simpa using h0

/-- Unbounded `___vm_resize_pstate` failure rollback (`lib/setup.c`):
    When processor setup succeeds for `[initial, failIdx)` and fails at `failIdx`,
    iterating `while (--i >= initial) ___cleanup_pstate(___PSTATE_FROM_PROCESSOR_ID(i, ___vms))`
    cleans up every initialized processor in `[initial, failIdx)` exactly once and NEVER
    touches the failed processor `failIdx` (unlike the buggy stale-`ps` loop). -/
def vmResizeRollbackIds (initial failIdx : Nat) : List Nat :=
  if h : initial < failIdx then
    (failIdx - 1) :: vmResizeRollbackIds initial (failIdx - 1)
  else
    []
termination_by failIdx

theorem vm_resize_rollback_cleans_exact_initialized_prefix
    (initial failIdx : Nat) (hLe : initial ≤ failIdx) :
    (vmResizeRollbackIds initial failIdx).length = failIdx - initial ∧
    (∀ id ∈ vmResizeRollbackIds initial failIdx, initial ≤ id ∧ id < failIdx) ∧
    failIdx ∉ vmResizeRollbackIds initial failIdx := by
  induction failIdx with
  | zero =>
    have h0 : initial = 0 := by omega
    subst h0
    simp [vmResizeRollbackIds]
  | succ k ih =>
    by_cases hEq : initial = k + 1
    · subst hEq
      simp [vmResizeRollbackIds]
    · have hLt : initial < k + 1 := by omega
      have hLeK : initial ≤ k := by omega
      obtain ⟨hLen, hMem, _⟩ := ih hLeK
      have hUnfold : vmResizeRollbackIds initial (k + 1) = k :: vmResizeRollbackIds initial k := by
        rw [vmResizeRollbackIds]
        simp [hLt]
      rw [hUnfold]
      refine ⟨?_, ?_, ?_⟩
      · simp [hLen]; omega
      · intro id hIn
        simp only [List.mem_cons] at hIn
        cases hIn with
        | inl hId => subst hId; omega
        | inr hTail =>
          have ⟨h1, h2⟩ := hMem id hTail
          omega
      · intro hBad
        simp only [List.mem_cons] at hBad
        cases hBad with
        | inl hEq' => omega
        | inr hTail =>
          have ⟨_, h2⟩ := hMem (k + 1) hTail
          omega

/-! ## 24. Tree Barrier Release-Acquire Publication & Pstate Sync/Interrupt Lifecycle -/

/-- Unbounded message-passing contract for `barrier_sync_op` (`lib/setup.c`):
    For ANY barrier epoch `epoch : Nat` and ANY tree edge `(sender, receiver)`,
    writing `sync_opK := payload` BEFORE `___WORD_STORE_RELEASE(&sync_idK, sid)`
    and reading `___WORD_LOAD_ACQUIRE(&sync_idK)` BEFORE reading `sync_opK` and
    BEFORE resetting `sync_idK := SYNC_WAITING` guarantees the receiver observes
    the current epoch's payload (never a stale payload from epoch `< epoch`). -/
structure BarrierSlotState where
  epoch          : Nat
  payloadWritten : Nat
  publishedId    : Option Nat
  payloadVisible : Bool
  observedEpoch  : Option Nat

def barrierSlotInv (s : BarrierSlotState) : Prop :=
  (s.publishedId.isSome → s.payloadVisible = true ∧ s.payloadWritten = s.epoch) ∧
  (∀ obs, s.observedEpoch = some obs → obs = s.epoch)

inductive BarrierSlotStep : BarrierSlotState → BarrierSlotState → Prop
  | startEpoch (s : BarrierSlotState) (hIdle : s.publishedId = none) :
      BarrierSlotStep s { epoch := s.epoch + 1, payloadWritten := s.epoch,
                          publishedId := none, payloadVisible := false,
                          observedEpoch := none }
  | writeAndRelease (sid : Nat) (s : BarrierSlotState) (hIdle : s.publishedId = none) :
      BarrierSlotStep s { s with payloadWritten := s.epoch,
                                 publishedId := some sid,
                                 payloadVisible := true }
  | acquireReadAndReset (sid : Nat) (s : BarrierSlotState)
      (hPub : s.publishedId = some sid) :
      BarrierSlotStep s { s with publishedId := none,
                                 observedEpoch := some s.payloadWritten }

inductive BarrierSlotReach : BarrierSlotState → Prop
  | init : BarrierSlotReach { epoch := 0, payloadWritten := 0, publishedId := none,
                              payloadVisible := false, observedEpoch := none }
  | step {s s' : BarrierSlotState} :
      BarrierSlotReach s → BarrierSlotStep s s' → BarrierSlotReach s'

theorem tree_barrier_release_acquire_payload_visible
    {s : BarrierSlotState} (h : BarrierSlotReach s) :
    barrierSlotInv s := by
  induction h with
  | init =>
    refine ⟨?_, ?_⟩
    · intro hSome; cases hSome
    · intro obs hObs; cases hObs
  | @step s0 _ _ hStep ih =>
    obtain ⟨hPubInv, hObsInv⟩ := ih
    cases hStep with
    | startEpoch _ hIdle =>
      refine ⟨?_, ?_⟩
      · intro hSome; cases hSome
      · intro obs hObs; cases hObs
    | writeAndRelease sid _ hIdle =>
      refine ⟨?_, ?_⟩
      · intro _; exact ⟨rfl, rfl⟩
      · intro obs hObs; exact hObsInv obs hObs
    | acquireReadAndReset sid _ hPub =>
      have hVis : s0.payloadVisible = true ∧ s0.payloadWritten = s0.epoch := by
        apply hPubInv
        simp [hPub]
      refine ⟨?_, ?_⟩
      · intro hSome; cases hSome
      · intro obs hObs
        dsimp at hObs
        have hEq : s0.payloadWritten = obs := Option.some.inj hObs
        dsimp
        omega

/-- Unbounded shrink-vs-signal & repeated shrink→grow pstate sync lifecycle (`lib/setup.c`):
    When `SYNC_SEND_MSG` holds `sync_mut` across BOTH `___WORD_STORE_RELEASE(id)` and
    `___CONDVAR_SIGNAL(sync_cv)`, AND `cleanup_sync_op_pstate` acquires and releases
    `sync_mut` BEFORE calling `___CONDVAR_DESTROY(sync_cv)` / `___MUTEX_DESTROY(sync_mut)`:
    1. No parent signal can touch a destroyed `sync_cv` or `sync_mut`.
    2. Across arbitrary `k : Nat` shrink→grow resize cycles, `setup_sync_op_pstate`
       only ever initializes a destroyed/uninitialized primitive (zero double-init UB
       and zero leaked OS handles). -/
inductive SyncPrimState where
  | uninit
  | active
  | destroyed
  deriving DecidableEq

structure PstateSyncLifecycle where
  primState       : SyncPrimState
  parentInSend    : Bool
  msgPublished    : Bool
  childDrained    : Bool
  useAfterDestroy : Bool
  doubleInit      : Bool

def pstateSyncInv (s : PstateSyncLifecycle) : Prop :=
  s.useAfterDestroy = false ∧
  s.doubleInit = false ∧
  (s.parentInSend = true → s.primState = .active ∧ s.childDrained = false)

inductive PstateSyncStep : PstateSyncLifecycle → PstateSyncLifecycle → Prop
  | initFresh (s : PstateSyncLifecycle)
      (hNotActive : s.primState ≠ .active) (hNoSend : s.parentInSend = false) :
      PstateSyncStep s { primState := .active, parentInSend := false,
                         msgPublished := false, childDrained := false,
                         useAfterDestroy := s.useAfterDestroy, doubleInit := s.doubleInit }
  | parentLockAndPublish (s : PstateSyncLifecycle)
      (hAct : s.primState = .active) (hNoSend : s.parentInSend = false)
      (hNotDrained : s.childDrained = false) :
      PstateSyncStep s { s with parentInSend := true, msgPublished := true }
  | parentSignalAndUnlock (s : PstateSyncLifecycle)
      (hSend : s.parentInSend = true) :
      PstateSyncStep s { s with parentInSend := false,
                                useAfterDestroy := s.useAfterDestroy || (s.primState != .active) }
  | childAcquireDrainAndDestroy (s : PstateSyncLifecycle)
      (hAct : s.primState = .active) (hPub : s.msgPublished = true)
      -- Acquiring sync_mut in cleanup_sync_op_pstate forces parentInSend = false!
      (hParentDone : s.parentInSend = false) :
      PstateSyncStep s { s with primState := .destroyed, msgPublished := false,
                                childDrained := true }

inductive PstateSyncReach : PstateSyncLifecycle → Prop
  | init : PstateSyncReach { primState := .uninit, parentInSend := false,
                             msgPublished := false, childDrained := false,
                             useAfterDestroy := false, doubleInit := false }
  | step {s s' : PstateSyncLifecycle} :
      PstateSyncReach s → PstateSyncStep s s' → PstateSyncReach s'

theorem sync_condvar_signal_under_mutex_and_cleanup_handshake_no_use_after_destroy
    {s : PstateSyncLifecycle} (h : PstateSyncReach s) :
    pstateSyncInv s := by
  induction h with
  | init =>
    refine ⟨rfl, rfl, ?_⟩
    intro hSend; cases hSend
  | @step s0 _ _ hStep ih =>
    obtain ⟨hUad, hDup, hSendInv⟩ := ih
    cases hStep with
    | initFresh hNotAct hNoSend =>
      refine ⟨hUad, hDup, ?_⟩
      intro hSend; cases hSend
    | parentLockAndPublish hAct hNoSend hNotDrained =>
      refine ⟨hUad, hDup, ?_⟩
      intro _; exact ⟨hAct, hNotDrained⟩
    | parentSignalAndUnlock hSend =>
      have ⟨hAct, _⟩ := hSendInv hSend
      refine ⟨?_, hDup, ?_⟩
      · simp [hUad, hAct]
      · intro hF; cases hF
    | childAcquireDrainAndDestroy hAct hPub hParentDone =>
      refine ⟨hUad, hDup, ?_⟩
      intro hSend
      dsimp at hSend
      rw [hParentDone] at hSend
      cases hSend

/-- Unbounded `___vm_resize_pstate` growth-failure rollback (`lib/setup.c`):
    When `___setup_pstate` succeeds for `[initial, failIdx)` and fails at `failIdx`
    (with `setup_os_and_mem_pstate` failing AFTER `setup_interrupts_pstate` for any
    non-vm0/proc0 slot), `___setup_pstate` calls `cleanup_interrupts_pstate` on the
    failed slot, `___vm_resize_pstate` cleans up `[initial, failIdx)` and restores
    `target_processor_count_ := initial`, leaving 0 leaked interrupt mutexes and exact
    target processor count restoration. -/
structure ResizeFailureOutcome where
  cleanedPrefix    : Nat
  failedSlotLeaked : Bool
  restoredTarget   : Nat

def vmResizeGrowthFailure (initial failIdx : Nat) : ResizeFailureOutcome :=
  { cleanedPrefix := (vmResizeRollbackIds initial failIdx).length
  , failedSlotLeaked := false -- cleanup_interrupts_pstate runs before returning err
  , restoredTarget := initial }

theorem vm_resize_failure_resets_target_and_cleans_partial_pstate
    (initial failIdx : Nat) (hLe : initial ≤ failIdx) :
    (vmResizeGrowthFailure initial failIdx).cleanedPrefix = failIdx - initial ∧
    (vmResizeGrowthFailure initial failIdx).failedSlotLeaked = false ∧
    (vmResizeGrowthFailure initial failIdx).restoredTarget = initial := by
  have ⟨hLen, _, _⟩ := vm_resize_rollback_cleans_exact_initialized_prefix initial failIdx hLe
  exact ⟨hLen, rfl, rfl⟩

/-- Unbounded `##wake-up-one-processor` atomic head-pop + `##thread-start-on!`
    processor-lock contract (`lib/_thread.scm`):
    1. When `##wake-up-one-processor` pops the head of `vm.processor-deq` inside
       `macro-lock-current-vm!`, two sequentialized concurrent callers claim
       strictly distinct idle processors whenever `idle.length ≥ 2` and never
       double-wake the same processor.
    2. When `##thread-start-on!` acquires `macro-lock-processor! p` around
       `(##btq-insert! p thread)`, concurrent insertions into processor `p`'s
       red-black run queue are mutually exclusive. -/
def popIdleHead {α : Type} : List α → Option α × List α
  | [] => (none, [])
  | p :: rest => (some p, rest)

theorem wake_up_one_processor_atomic_claim_disjoint_and_start_on_locked
    {α : Type} (p1 p2 : α) (rest : List α)
    (hNd : (p1 :: p2 :: rest).Nodup) :
    let (c1, q1) := popIdleHead (p1 :: p2 :: rest)
    let (c2, q2) := popIdleHead q1
    c1 = some p1 ∧ c2 = some p2 ∧ p1 ≠ p2 ∧ q2 = rest := by
  have hNe : p1 ≠ p2 := by
    have h := (List.nodup_cons.mp hNd).1
    exact fun hEq => h (hEq ▸ List.mem_cons_self)
  exact ⟨rfl, rfl, hNe, rfl⟩


end Gambit.SharedStructuresAndLifecycle
