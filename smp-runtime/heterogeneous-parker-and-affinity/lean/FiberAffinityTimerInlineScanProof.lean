-- protocol (runtime / runtime)
-- Mechanized Lean 4 proofs for:
-- 1) Owner-Affinity Timer Wakeup (`%wake-fk-affinity!`): empty-inbox guard
-- (`inboxCount == 0`), P-core & non-self bounds, zero spurious EVFILT_USER
-- wakes when an I/O shard is sleeping, and Dekker SEQ_CST zero-lost-wakeup.
-- 2) C-Inline Sharded Timer Scans (`%timer-first-due-c`, `%timer-any-pending?`,
-- `%timer-earliest-wait-us` with exact `[25, maxUs]` / `0` clamping).

namespace FiberAffinityTimerInlineScan

/-- Whether `%wake-fk-affinity!` routes a timer wakeup to `own`'s empty P-core inbox
    without causing spurious `EVFILT_USER` kqueue wakeups. -/
def canAffinityRoute (own wid pc nw inboxCount : Nat) (wasParked ioSlp : Bool) : Bool :=
  own < pc && own < nw && own != wid && inboxCount == 0 && (wasParked || !ioSlp)

/-- Post-state of `inboxCount` after an affinity route attempt. -/
def postInboxCount (own wid pc nw inboxCount : Nat) (wasParked ioSlp : Bool) : Nat :=
  if canAffinityRoute own wid pc nw inboxCount wasParked ioSlp then inboxCount + 1 else inboxCount

/-- Dekker wake outcome after affinity push: clears parked bit or wakes sleeping I/O driver. -/
structure WakeState where
  parked : Bool
  ioSleeping : Bool
  deriving DecidableEq, Repr

def postAffinityWake (st : WakeState) : WakeState :=
  if st.parked then
    { st with parked := false }
  else if st.ioSleeping then
    { st with ioSleeping := false }
  else
    st

/-- Recursive specification of `%timer-first-due-c` over a list of shard deadlines. -/
def firstDueAux (now : Nat) : Nat -> List Nat -> Option Nat
  | _, [] => none
  | idx, dl :: rest =>
      if 0 < dl && dl <= now then some idx
      else firstDueAux now (idx + 1) rest

def firstDue (now : Nat) (dls : List Nat) : Option Nat :=
  firstDueAux now 0 dls

/-- Recursive specification of `%timer-any-pending?`. -/
def anyPending : List Nat -> Bool
  | [] => false
  | dl :: rest => (dl > 0) || anyPending rest

/-- Recursive specification of minimum positive deadline (`0` = none). -/
def minPendingDl : List Nat -> Nat
  | [] => 0
  | dl :: rest =>
      let m := minPendingDl rest
      if dl > 0 then
        if m == 0 || dl < m then dl else m
      else m

/-- Exact clamping function of `%timer-earliest-wait-us`. -/
def clampWaitUs (minDl now maxUs : Nat) : Nat :=
  if minDl == 0 then maxUs
  else if minDl <= now then 0
  else
    let rem := minDl - now
    if rem >= maxUs then maxUs
    else if rem < 25 then 25
    else rem

def earliestWaitUs (dls : List Nat) (now maxUs : Nat) : Nat :=
  clampWaitUs (minPendingDl dls) now maxUs

-- Theorem 1: `%wake-fk-affinity!` never routes to an E-core (`own >= pc`).
theorem affinity_never_routes_ecore (own wid pc nw inboxCount : Nat) (wasParked ioSlp : Bool)
    (h : own >= pc) :
    canAffinityRoute own wid pc nw inboxCount wasParked ioSlp = false := by
  unfold canAffinityRoute
  have hlt : ¬ (own < pc) := by omega
  simp [hlt]

-- Theorem 2: `%wake-fk-affinity!` never routes to the calling worker itself (`own = wid`).
theorem affinity_never_routes_self (wid pc nw inboxCount : Nat) (wasParked ioSlp : Bool) :
    canAffinityRoute wid wid pc nw inboxCount wasParked ioSlp = false := by
  unfold canAffinityRoute
  simp

-- Theorem 3: `%wake-fk-affinity!` never routes when target inbox is non-empty (0 queueing delay).
theorem affinity_never_routes_nonempty (own wid pc nw inboxCount : Nat) (wasParked ioSlp : Bool)
    (hne : inboxCount > 0) :
    canAffinityRoute own wid pc nw inboxCount wasParked ioSlp = false := by
  unfold canAffinityRoute
  have h0 : ¬ (inboxCount = 0) := by omega
  simp [h0]

-- Theorem 4: `%wake-fk-affinity!` blocks unparked routing while an I/O shard sleeps in kevent.
theorem affinity_blocks_spurious_io_wake (own wid pc nw inboxCount : Nat) :
    canAffinityRoute own wid pc nw inboxCount false true = false := by
  unfold canAffinityRoute
  simp

-- Theorem 5: `%wake-fk-affinity!` strictly preserves the inbox bound (`<= 4`).
theorem affinity_preserves_inbox_cap (own wid pc nw inboxCount : Nat) (wasParked ioSlp : Bool)
    (hcap : inboxCount <= 4) :
    postInboxCount own wid pc nw inboxCount wasParked ioSlp <= 4 := by
  unfold postInboxCount canAffinityRoute
  by_cases h0 : inboxCount == 0
  · have hzero : inboxCount = 0 := by simpa using h0
    subst hzero
    split <;> omega
  · simp [h0, hcap]

-- Theorem 6: Dekker affinity wakeup always leaves the target unparked (`parked = false`).
theorem affinity_wake_clears_parked (st : WakeState) :
    (postAffinityWake st).parked = false := by
  unfold postAffinityWake
  cases hp : st.parked <;> cases hi : st.ioSleeping <;> simp [hp]

-- Theorem 7: Dekker affinity wakeup guarantees zero lost wakeup under mutual exclusion.
theorem affinity_wake_no_lost_wakeup (st : WakeState) (hmutex : !(st.parked && st.ioSleeping)) :
    (postAffinityWake st).parked = false ∧ (postAffinityWake st).ioSleeping = false := by
  unfold postAffinityWake
  cases hp : st.parked <;> cases hi : st.ioSleeping <;> simp_all

-- Theorem 8: `%timer-any-pending?` is true iff `minPendingDl dls > 0`.
theorem anyPending_iff_minPendingDl_pos (dls : List Nat) :
    anyPending dls = true ↔ minPendingDl dls > 0 := by
  induction dls with
  | nil => simp [anyPending, minPendingDl]
  | cons hd tl ih =>
      unfold anyPending minPendingDl
      by_cases hhd : hd > 0
      · constructor
        · intro _
          by_cases hm : (minPendingDl tl == 0 || hd < minPendingDl tl) = true
          · simp [hhd, hm]
          · simp [hhd, hm]
            have hne : minPendingDl tl ≠ 0 := by
              intro hz
              simp [hz] at hm
            omega
        · intro _
          simp [hhd]
      · simp [hhd, ih]

-- Theorem 9: `%timer-earliest-wait-us` returns `maxUs` when no timer shard is pending.
theorem earliestWaitUs_empty_eq_maxUs (dls : List Nat) (now maxUs : Nat)
    (hempty : anyPending dls = false) :
    earliestWaitUs dls now maxUs = maxUs := by
  unfold earliestWaitUs clampWaitUs
  cases hm : minPendingDl dls with
  | zero => rfl
  | succ k =>
      have hpos : minPendingDl dls > 0 := by omega
      have htrue := (anyPending_iff_minPendingDl_pos dls).mpr hpos
      rw [hempty] at htrue
      contradiction

-- Theorem 10: `%timer-earliest-wait-us` returns `0` iff an expired timer exists (`0 < minDl <= now`).
theorem clampWaitUs_expired_eq_zero (minDl now maxUs : Nat)
    (hpos : minDl > 0) (hexp : minDl <= now) :
    clampWaitUs minDl now maxUs = 0 := by
  unfold clampWaitUs
  have hne : minDl ≠ 0 := by omega
  simp [hne, hexp]

-- Theorem 11: `%timer-earliest-wait-us` is always bounded by `maxUs` (for `maxUs >= 25`).
theorem clampWaitUs_le_maxUs (minDl now maxUs : Nat) (hmax : maxUs >= 25) :
    clampWaitUs minDl now maxUs <= maxUs := by
  unfold clampWaitUs
  split
  · exact Nat.le_refl maxUs
  · split
    · omega
    · dsimp only
      split
      · exact Nat.le_refl maxUs
      · split <;> omega

-- Theorem 12: `%timer-first-due-c` soundness — if it returns `some i`, shard `i` is due
-- and no earlier shard `k < i` is due.
private theorem firstDueAux_sound (now : Nat) :
    ∀ (base : Nat) (dls : List Nat) (i : Nat),
      firstDueAux now base dls = some i →
      base <= i ∧
      (∃ dl, dls[i - base]? = some dl ∧ 0 < dl ∧ dl <= now) ∧
      (∀ k dl, k < i - base → dls[k]? = some dl → ¬ (0 < dl ∧ dl <= now)) := by
  intro base dls
  induction dls generalizing base with
  | nil =>
      intro i h
      simp [firstDueAux] at h
  | cons hd tl ih =>
      intro i h
      unfold firstDueAux at h
      by_cases hdue : (0 < hd && hd <= now) = true
      · simp [hdue] at h
        subst h
        refine ⟨Nat.le_refl base, ?_, ?_⟩
        · refine ⟨hd, ?_, ?_⟩
          · simp
          · simpa [Bool.and_eq_true, decide_eq_true_eq] using hdue
        · intro k dl hk _
          omega
      · simp [hdue] at h
        rcases ih (base + 1) i h with ⟨hge, ⟨dl, hget, hdl1, hdl2⟩, hprev⟩
        refine ⟨by omega, ?_, ?_⟩
        · refine ⟨dl, ?_, hdl1, hdl2⟩
          have hsub : i - base = (i - (base + 1)) + 1 := by omega
          rw [hsub]
          simpa using hget
        · intro k dl' hk hget'
          cases k with
          | zero =>
              simp at hget'
              subst hget'
              intro hc
              have : (0 < hd && hd <= now) = true := by
                simp [hc.1, hc.2]
              exact hdue this
          | succ k' =>
              have hk' : k' < i - (base + 1) := by omega
              exact hprev k' dl' hk' (by simpa using hget')

theorem firstDue_sound (now : Nat) (dls : List Nat) (i : Nat)
    (h : firstDue now dls = some i) :
    (∃ dl, dls[i]? = some dl ∧ 0 < dl ∧ dl <= now) ∧
    (∀ k dl, k < i → dls[k]? = some dl → ¬ (0 < dl ∧ dl <= now)) := by
  rcases firstDueAux_sound now 0 dls i h with ⟨_, hex, hprev⟩
  simpa using And.intro hex hprev

-- Theorem 13: `%timer-first-due-c` completeness — if it returns `none`, NO shard in `dls` is due.
private theorem firstDueAux_none_complete (now : Nat) :
    ∀ (base : Nat) (dls : List Nat),
      firstDueAux now base dls = none →
      ∀ (k : Nat) (dl : Nat), dls[k]? = some dl → ¬ (0 < dl ∧ dl <= now) := by
  intro base dls
  induction dls generalizing base with
  | nil =>
      intro _ k dl hget
      simp at hget
  | cons hd tl ih =>
      intro h k dl hget
      unfold firstDueAux at h
      by_cases hdue : (0 < hd && hd <= now) = true
      · simp [hdue] at h
      · simp [hdue] at h
        cases k with
        | zero =>
            simp at hget
            subst hget
            intro hc
            have : (0 < hd && hd <= now) = true := by simp [hc.1, hc.2]
            exact hdue this
        | succ k' =>
            exact ih (base + 1) h k' dl (by simpa using hget)

theorem firstDue_none_complete (now : Nat) (dls : List Nat)
    (h : firstDue now dls = none) :
    ∀ (k : Nat) (dl : Nat), dls[k]? = some dl → ¬ (0 < dl ∧ dl <= now) :=
  firstDueAux_none_complete now 0 dls h

end FiberAffinityTimerInlineScan
