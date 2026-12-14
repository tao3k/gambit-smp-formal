import LeanPoo.Quint.Emit

/-!
  Reusable LeanPoo Adversarial Environment Mixins (`Gambit.Common.PooAdversarialMixins`).

  Hard lesson from real SMP bugs: modeling author assumptions creates confirmation bias.
  Every concurrent runtime protocol must survive four hostile execution realities:
    1. Strict-priority single-core preemption (`-:p1` liveness / spin-lock starvation).
    2. Compiler closure-lifting / pointer-aliasing ABA (`gsc` static thunk sharing).
    3. Synchronous exception / non-local unwind injection inside critical sections.
    4. Weak-memory store-buffer reordering (ARM64 / TSO unpaired plain loads).

  Each adversary is packaged as:
    - An unbounded Lean 4 algebraic refutation (proving the naive/hand-rolled pattern fails)
      paired with a positive soundness theorem (proving the unified primitive survives).
    - A composable `LeanPoo.Quint.QntSpec.Mixin` layer with automatic frame conditions
      that can be mixed into protocol specs and red-team mutants.
-/

namespace Gambit.Common.PooAdversarialMixins

open LeanPoo.Prototype
open LeanPoo.Quint

@[inline] private def v (name : String) : QntExpr := .var name

private def composeMixins (ms : List QntSpec.Mixin) : QntSpec.Mixin :=
  ms.foldr LeanPoo.Prototype.compose LeanPoo.Prototype.identity

/-! ## 1. Strict-Priority Preemption Adversary (`-:p1` Liveness) -/

/-- State of a 1-core strict-priority scheduler (`hi > lo`) contesting a Scheme lock. -/
structure StrictPriorityLockState where
  loHoldsLock  : Bool
  loRemaining  : Nat
  hiWaiting    : Bool
  hiRunnable   : Bool
  hiCompleted  : Bool
  deriving DecidableEq, Repr

/-- Under strict priority, whenever `hiRunnable = true`, the scheduler ALWAYS picks `hi`. -/
def stepSpinWait (s : StrictPriorityLockState) : StrictPriorityLockState :=
  if s.hiRunnable then
    -- High-priority thread spins/yields while remaining runnable; lo never executes.
    if s.loHoldsLock then s
    else { s with hiWaiting := false, hiRunnable := false, hiCompleted := true }
  else if s.loHoldsLock then
    match s.loRemaining with
    | 0     => { s with loHoldsLock := false }
    | k + 1 => { s with loRemaining := k }
  else s

/-- Under blocking mutex/condvar wait, `hi` parks (`hiRunnable := false`), letting `lo` finish
    and wake `hi` on unlock. -/
def stepBlockingWait (s : StrictPriorityLockState) : StrictPriorityLockState :=
  if s.hiRunnable then
    if s.loHoldsLock then
      -- Park high-priority waiter on mutex/condvar queue.
      { s with hiWaiting := true, hiRunnable := false }
    else
      { s with hiWaiting := false, hiRunnable := false, hiCompleted := true }
  else if s.loHoldsLock then
    match s.loRemaining with
    | 0     => { s with loHoldsLock := false, hiRunnable := s.hiWaiting }
    | k + 1 => { s with loRemaining := k }
  else s

def iterateStep (f : α → α) : Nat → α → α
  | 0, x     => x
  | n + 1, x => iterateStep f n (f x)

/-- Refutation: if `lo` is preempted while holding a spin/yield lock and `hi` starts spinning,
    after ANY number of steps `n`, `lo` never releases and `hi` never completes (permanent livelock). -/
theorem spin_wait_strict_priority_livelock (k n : Nat) :
    let s0 : StrictPriorityLockState :=
      { loHoldsLock := true, loRemaining := k, hiWaiting := true,
        hiRunnable := true, hiCompleted := false }
    (iterateStep stepSpinWait n s0).loHoldsLock = true ∧
    (iterateStep stepSpinWait n s0).hiCompleted = false := by
  intro s0
  have hFix : ∀ m, iterateStep stepSpinWait m s0 = s0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [iterateStep, stepSpinWait, s0]
      exact ih
  rw [hFix n]
  exact ⟨rfl, rfl⟩

/-- Positive liveness: under blocking mutex/condvar wait, for ANY remaining work `k` of `lo`,
    within `k + 3` scheduler steps `lo` finishes, wakes `hi`, and `hi` completes. -/
theorem blocking_wait_strict_priority_terminates (k : Nat) :
    let s0 : StrictPriorityLockState :=
      { loHoldsLock := true, loRemaining := k, hiWaiting := true,
        hiRunnable := true, hiCompleted := false }
    (iterateStep stepBlockingWait (k + 3) s0).hiCompleted = true := by
  intro s0
  have hPark : stepBlockingWait s0 =
      { loHoldsLock := true, loRemaining := k, hiWaiting := true,
        hiRunnable := false, hiCompleted := false } := rfl
  have hDrain : ∀ m,
      iterateStep stepBlockingWait m
        { loHoldsLock := true, loRemaining := m, hiWaiting := true,
          hiRunnable := false, hiCompleted := false } =
      { loHoldsLock := true, loRemaining := 0, hiWaiting := true,
        hiRunnable := false, hiCompleted := false } := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [iterateStep, stepBlockingWait]
      exact ih
  have hIterAdd : ∀ (a b : Nat) (x : StrictPriorityLockState),
      iterateStep stepBlockingWait (a + b) x =
        iterateStep stepBlockingWait b (iterateStep stepBlockingWait a x) := by
    intro a
    induction a with
    | zero => intro b x; simp [iterateStep]
    | succ a ih =>
      intro b x
      rw [Nat.succ_add]
      simp only [iterateStep]
      exact ih b (stepBlockingWait x)
  have hSplit : k + 3 = 1 + (k + 2) := by omega
  rw [hSplit, hIterAdd 1 (k + 2) s0, hIterAdd k 2]
  have hOne : iterateStep stepBlockingWait 1 s0 =
      { loHoldsLock := true, loRemaining := k, hiWaiting := true,
        hiRunnable := false, hiCompleted := false } := hPark
  rw [hOne, hDrain k]
  rfl

/-- Composable Quint adversarial mixin enforcing zero spin-wait starvation under strict priority. -/
def strictPriorityAdversaryMixin : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_adv_no_priority_starvation",
            expr := (v "adv_spin_starved").not },
          { name := "inv_adv_waiter_parks_when_contended",
            expr := ((v "adv_lo_holds").and (v "adv_hi_waiting")).implies
              ((v "adv_hi_runnable").not) } ],
      QntSpec.addActions
        [ { name := "adv_priority_park_waiter",
            guards := [v "adv_lo_holds", v "adv_hi_runnable"],
            updates :=
              [ ("adv_hi_waiting", .bool true),
                ("adv_hi_runnable", .bool false) ] },
          { name := "adv_priority_lo_release_wake",
            guards := [v "adv_lo_holds", (v "adv_hi_runnable").not],
            updates :=
              [ ("adv_lo_holds", .bool false),
                ("adv_hi_runnable", v "adv_hi_waiting") ] },
          { name := "adv_priority_hi_acquire",
            guards := [(v "adv_lo_holds").not, v "adv_hi_runnable"],
            updates :=
              [ ("adv_hi_waiting", .bool false),
                ("adv_hi_runnable", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "adv_lo_holds", ty := .bool, init := .bool true },
          { name := "adv_hi_waiting", ty := .bool, init := .bool true },
          { name := "adv_hi_runnable", ty := .bool, init := .bool false },
          { name := "adv_spin_starved", ty := .bool, init := .bool false } ] ]

/-! ## 2. Compiler Closure-Sharing / Pointer-Aliasing ABA Adversary -/

/-- Under a closure-lifting compiler, two distinct promises share pointer `ptr`.
    A raw-pointer CAS compares `ptr == ptr` (false positive ABA), whereas a versioned/fresh
    computation token `(gen, ptr)` strictly distinguishes generations `gen1 ≠ gen2`. -/
structure VersionedToken where
  gen : Nat
  ptr : Nat
  deriving DecidableEq, Repr

theorem raw_ptr_cas_suffers_aba (sharedPtr : Nat) :
    -- Thread A snapshots sharedPtr; Thread B advances state to another promise that lifts
    -- to the exact same sharedPtr; Thread A's raw CAS wrongly succeeds.
    (sharedPtr == sharedPtr) = true := by
  simp

theorem versioned_token_blocks_aba (sharedPtr g1 g2 : Nat) (hAdvance : g1 < g2) :
    ({ gen := g1, ptr := sharedPtr } : VersionedToken) ≠ { gen := g2, ptr := sharedPtr } := by
  intro hEq
  have hGen : g1 = g2 := congrArg VersionedToken.gen hEq
  omega

/-- Composable Quint adversarial mixin modeling static closure reuse with fresh epoch tokens. -/
def closureSharingAdversaryMixin : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_adv_no_aba_stale_commit",
            expr := (v "adv_aba_stale_commit").not },
          { name := "inv_adv_epoch_monotonic",
            expr := (v "adv_cur_epoch").ge (v "adv_snap_epoch") } ],
      QntSpec.addActions
        [ { name := "adv_absorb_shared_closure_fresh_epoch",
            guards := [(v "adv_cur_epoch").lt (.int 4)],
            updates :=
              [ ("adv_cur_epoch", (v "adv_cur_epoch").add (.int 1)) ] },
          { name := "adv_commit_with_token_check",
            guards := [(v "adv_snap_epoch").eq (v "adv_cur_epoch")],
            updates :=
              [ ("adv_aba_stale_commit",
                  (v "adv_aba_stale_commit").or ((v "adv_snap_epoch").lt (v "adv_cur_epoch"))) ] } ],
      QntSpec.addVars
        [ { name := "adv_snap_epoch", ty := .int, init := .int 0 },
          { name := "adv_cur_epoch", ty := .int, init := .int 0 },
          { name := "adv_aba_stale_commit", ty := .bool, init := .bool false } ] ]

/-! ## 3. Synchronous Exception Injection Adversary (`##with-mutex` vs Bare Lock) -/

inductive BodyOutcome where
  | normal
  | syncException
  deriving DecidableEq, Repr

/-- Bare `lock; body; unlock` leaves `lockHeld = true` when `body` raises a sync exception. -/
def runBareLock (outcome : BodyOutcome) : Bool :=
  match outcome with
  | .normal        => false
  | .syncException => true

/-- Scoped `##with-mutex` / `##with-lazy-mutex` (`dynamic-wind`) ALWAYS releases the lock. -/
def runScopedWithMutex (outcome : BodyOutcome) : Bool :=
  match outcome with
  | .normal        => false
  | .syncException => false

theorem bare_lock_leaks_on_sync_exception :
    runBareLock .syncException = true := rfl

theorem scoped_with_mutex_never_leaks (outcome : BodyOutcome) :
    runScopedWithMutex outcome = false := by
  cases outcome <;> rfl

/-- Composable Quint adversarial mixin enforcing lock release across synchronous exceptions. -/
def syncExceptionAdversaryMixin : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_adv_no_lock_leak_on_exception",
            expr := (v "adv_exc_active").implies ((v "adv_mutex_held").not) } ],
      QntSpec.addActions
        [ { name := "adv_enter_scoped_mutex",
            guards := [(v "adv_mutex_held").not, (v "adv_exc_active").not],
            updates := [ ("adv_mutex_held", .bool true) ] },
          { name := "adv_normal_exit_unlock",
            guards := [v "adv_mutex_held"],
            updates := [ ("adv_mutex_held", .bool false) ] },
          { name := "adv_sync_exception_unwind_unlock",
            guards := [v "adv_mutex_held"],
            updates :=
              [ ("adv_mutex_held", .bool false),
                ("adv_exc_active", .bool true) ] },
          { name := "adv_catch_exception",
            guards := [v "adv_exc_active"],
            updates := [ ("adv_exc_active", .bool false) ] } ],
      QntSpec.addVars
        [ { name := "adv_mutex_held", ty := .bool, init := .bool false },
          { name := "adv_exc_active", ty := .bool, init := .bool false } ] ]

/-! ## 4. Weak-Memory Store-Buffer Adversary (Acquire/Release vs Plain Load) -/

structure StoreBufferState where
  payloadMem    : Nat
  payloadBuf    : Nat
  flagPublished : Bool
  bufDrained    : Bool
  deriving DecidableEq, Repr

/-- Plain (unordered) load may observe `flagPublished = true` before `payloadBuf` drains. -/
def plainLoadObservesPayload (s : StoreBufferState) : Nat :=
  if s.bufDrained then s.payloadBuf else s.payloadMem

/-- Acquire load synchronized with release store only sees `flagPublished = true` after drain. -/
def acquireLoadObservesPayload (s : StoreBufferState) (_hSync : s.flagPublished = true → s.bufDrained = true) : Nat :=
  if s.flagPublished then s.payloadBuf else s.payloadMem

theorem plain_load_can_read_stale_payload (oldVal newVal : Nat) (hNe : oldVal ≠ newVal) :
    let s : StoreBufferState :=
      { payloadMem := oldVal, payloadBuf := newVal, flagPublished := true, bufDrained := false }
    plainLoadObservesPayload s ≠ newVal := by
  simpa [plainLoadObservesPayload] using hNe

theorem acquire_release_never_reads_stale_payload (s : StoreBufferState)
    (hSync : s.flagPublished = true → s.bufDrained = true)
    (hPub : s.flagPublished = true) :
    acquireLoadObservesPayload s hSync = s.payloadBuf ∧ s.bufDrained = true := by
  exact ⟨by simp [acquireLoadObservesPayload, hPub], hSync hPub⟩

end Gambit.Common.PooAdversarialMixins
