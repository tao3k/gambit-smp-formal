/-
Machine-Checked Refinement & Safety Proofs :
    1. Zero-Spurious-Wake Watch Updates (`fiber-watch-send-if-modified!` / `send-replace!`)
    2. Exception-Safe Batched `fiber-join-set-spawn-batch!` & `fiber-join-set-drain-ready!`
-/

namespace FiberWatchSendIfModifiedAndJoinSetBatch

-- ============================================================================
-- 1. Zero-Spurious-Wake Watch Updates
-- ============================================================================

structure WatchCell where
  ver   : Nat
  val   : Nat
  wakes : Nat
  deriving Repr, DecidableEq

def watchSendIfModified (w : WatchCell) (newVal : Nat) : WatchCell × Bool :=
  if w.val = newVal then
    (w, false)
  else
    ({ ver := w.ver + 1, val := newVal, wakes := w.wakes + 1 }, true)

def watchSendReplace (w : WatchCell) (newVal : Nat) : WatchCell × Nat :=
  ({ ver := w.ver + 1, val := newVal, wakes := w.wakes + 1 }, w.val)

theorem watch_send_if_modified_unchanged_zero_wakes (w : WatchCell) :
    watchSendIfModified w w.val = (w, false) := by
  unfold watchSendIfModified
  simp

theorem watch_send_if_modified_changed_bumps_once (w : WatchCell) (nv : Nat)
    (hNe : w.val ≠ nv) :
    let (w', changed) := watchSendIfModified w nv
    changed = true ∧ w'.ver = w.ver + 1 ∧ w'.wakes = w.wakes + 1 ∧ w'.val = nv := by
  unfold watchSendIfModified
  simp [hNe]

theorem watch_send_replace_returns_old_and_publishes_new (w : WatchCell) (nv : Nat) :
    let (w', old) := watchSendReplace w nv
    old = w.val ∧ w'.val = nv ∧ w'.ver = w.ver + 1 := by
  unfold watchSendReplace
  exact ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- 2. Exception-Safe Batched `fiber-join-set` Spawn & Drain Conservation
-- ============================================================================

inductive JsItem where
  | ok (v : Nat)
  | err (e : Nat)
  deriving Repr, DecidableEq

structure JsQueue where
  pending  : Nat
  inFlight : Nat
  ready    : List JsItem
  consumed : Nat
  spawned  : Nat
  deriving Repr, DecidableEq

def jsConserved (q : JsQueue) : Prop :=
  q.pending = q.inFlight + q.ready.length ∧
  q.consumed + q.pending = q.spawned

def jsSpawnBatch (q : JsQueue) (k : Nat) : JsQueue :=
  { q with
    pending := q.pending + k,
    inFlight := q.inFlight + k,
    spawned := q.spawned + k }

theorem js_spawn_batch_preserves_conservation (q : JsQueue) (k : Nat)
    (h : jsConserved q) :
    jsConserved (jsSpawnBatch q k) := by
  unfold jsConserved jsSpawnBatch at *
  dsimp only
  omega

/-- Drains leading `ok` items up to `limit` (stopping before any `err`),
    or pops a leading `err` item when no leading `ok` precedes it. -/
def takeLeadingOk : Nat → List JsItem → List Nat × List JsItem
  | 0, xs => ([], xs)
  | _, [] => ([], [])
  | n + 1, JsItem.ok v :: rest =>
      let (vs, rem) := takeLeadingOk n rest
      (v :: vs, rem)
  | _ + 1, xs@(JsItem.err _ :: _) => ([], xs)

theorem take_leading_ok_length_conservation (n : Nat) (xs : List JsItem) :
    let (vs, rem) := takeLeadingOk n xs
    vs.length + rem.length = xs.length := by
  induction xs generalizing n with
  | nil =>
      cases n <;> simp [takeLeadingOk]
  | cons x rest ih =>
      cases n with
      | zero => simp [takeLeadingOk]
      | succ m =>
          cases x with
          | ok v =>
              simp only [takeLeadingOk]
              have h := ih m
              dsimp only at h ⊢
              simp [List.length_cons]
              omega
          | err e =>
              simp [takeLeadingOk]

inductive DrainOutcome where
  | okBatch (vals : List Nat)
  | raised (e : Nat)
  deriving Repr, DecidableEq

def jsDrainReady (q : JsQueue) (limit : Nat) : JsQueue × DrainOutcome :=
  match q.ready with
  | [] => (q, DrainOutcome.okBatch [])
  | JsItem.err e :: rest =>
      ({ q with
         pending := q.pending - 1,
         ready := rest,
         consumed := q.consumed + 1 },
       DrainOutcome.raised e)
  | xs =>
      let (vs, rem) := takeLeadingOk limit xs
      ({ q with
         pending := q.pending - vs.length,
         ready := rem,
         consumed := q.consumed + vs.length },
       DrainOutcome.okBatch vs)

theorem js_drain_ready_preserves_conservation (q : JsQueue) (limit : Nat)
    (h : jsConserved q) :
    jsConserved (jsDrainReady q limit).1 := by
  unfold jsDrainReady jsConserved at *
  cases hR : q.ready with
  | nil =>
      simp only [hR] at h ⊢
      exact h
  | cons head tail =>
      cases head with
      | err e =>
          simp only [hR, List.length_cons] at h
          dsimp only
          exact ⟨by omega, by omega⟩
      | ok v =>
          have hLen := take_leading_ok_length_conservation limit (JsItem.ok v :: tail)
          dsimp only at hLen ⊢
          simp only [hR, List.length_cons] at h hLen
          exact ⟨by omega, by omega⟩

end FiberWatchSendIfModifiedAndJoinSetBatch
