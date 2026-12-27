-- SPDX-FileCopyrightText: 2026 tao3k team and Contributors
-- SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
--
-- Formal Lean 4 Counterexample & Fix Refinement for upstream `gerbil-smp`
-- `src/std/sync/nursery.ss:57-68` (`%tgroup-detach-from-parent!`) & lines 241-254:
--
--   Bug A (Sentinel Type Crash):
--     Gambit's circular `tgroup-tgroups` deque uses a `#<thread-groups>` sentinel
--     head whose runtime type tag (`tgroupsSentinel`) differs from child nodes
--     (`tgroupNode`). `macro-tgroup-tgroups-deq-remove!` expands into safe
--     `##direct-structure-set! item-next item-prev 3 '#<type thread-group> #f`,
--     which raises a TypeException whenever `item-next = tgroupsSentinel`
--     (every sole or tail child thread-group).
--
--   Bug B (Leaked Parent Tgroup Lock -> Self-Deadlock):
--     `(macro-lock-tgroup! parent)` is held across `macro-tgroup-tgroups-deq-remove!`
--     without an exception-safe unlock. When Bug A raises:
--       1) `parentLockHeld` stays `true` permanently after the exception;
--       2) In `with-nursery` (`nursery.ss:242-254`), `(set! cleaned? #t)` is placed
--          AFTER `%tgroup-detach-from-parent!`, so `unwind-protect` immediately
--          re-enters `%tgroup-detach-from-parent!` and deadlocks on `parentLockHeld`.
--       3) In `parallel-{for,map,reduce}`, the first call raises and leaks the lock,
--          causing any subsequent `make-thread-group` / `parallel-*` under `parent`
--          to deadlock permanently.

namespace GambitSMP.GerbilStdNurseryTgroupDetach

/-- Runtime type tag of a node in Gambit's circular `tgroup-tgroups` deque. -/
inductive DeqNodeTag where
  | tgroupNode
  | tgroupsSentinel
  deriving DecidableEq, Repr

/-- Outcome of a single `%tgroup-detach-from-parent!` call. -/
inductive DetachOutcome where
  | ok
  | typeException
  | selfDeadlock
  deriving DecidableEq, Repr

structure ParentTgroupState where
  parentLockHeld : Bool
  childLinked : Bool
  nextNeighbor : DeqNodeTag
  deriving DecidableEq, Repr

/-- Buggy upstream `gerbil-smp` `%tgroup-detach-from-parent!` (`nursery.ss:57-68`):
    acquires `parentLockHeld`, runs safe `direct-structure-set!` requiring
    `nextNeighbor = tgroupNode`, and NEVER unlocks on exception. -/
def buggyDetachStep (st : ParentTgroupState) : ParentTgroupState × DetachOutcome :=
  if st.parentLockHeld then
    (st, .selfDeadlock)
  else
    let stLocked := { st with parentLockHeld := true }
    if !stLocked.childLinked then
      ({ stLocked with parentLockHeld := false }, .ok)
    else
      match stLocked.nextNeighbor with
      | .tgroupNode =>
        ({ stLocked with parentLockHeld := false, childLinked := false }, .ok)
      | .tgroupsSentinel =>
        -- Safe `##direct-structure-set!` raises TypeException while holding `parentLockHeld`!
        (stLocked, .typeException)

/-- Buggy `with-nursery` exit (`nursery.ss:242-254`): calls `buggyDetachStep`,
    and on exception `cleaned?` remains `#f` so `unwind-protect` calls it a second time. -/
def buggyWithNurseryExit (st : ParentTgroupState) : ParentTgroupState × DetachOutcome :=
  let (st1, r1) := buggyDetachStep st
  match r1 with
  | .ok => (st1, .ok)
  | _   => buggyDetachStep st1

/-- Fixed detach: uses unchecked / tag-polymorphic slot update (valid for both
    `tgroupNode` and `tgroupsSentinel` which share deque link slots 2/3) AND
    guarantees `parentLockHeld = false` on all exits. -/
def fixedDetachStep (st : ParentTgroupState) : ParentTgroupState × DetachOutcome :=
  if st.parentLockHeld then
    (st, .selfDeadlock)
  else
    ({ st with parentLockHeld := false, childLinked := false }, .ok)

/-- Theorem 1 (Bug A witness): Whenever the child is the tail/sole element of
    `parent`'s deque (`nextNeighbor = tgroupsSentinel`), buggy upstream detach
    raises `typeException` AND leaks `parentLockHeld = true`. -/
theorem buggy_detach_crashes_and_leaks_lock_on_sentinel :
    let st0 : ParentTgroupState :=
      { parentLockHeld := false, childLinked := true, nextNeighbor := .tgroupsSentinel }
    let (st1, out) := buggyDetachStep st0
    out = .typeException ∧ st1.parentLockHeld = true ∧ st1.childLinked = true := by
  simp [buggyDetachStep]

/-- Theorem 2 (Bug B witness — `with-nursery` immediate self-deadlock):
    On any sole/tail child thread-group, `buggyWithNurseryExit` deterministically
    hits `selfDeadlock` on the very first `with-nursery` call. -/
theorem buggy_with_nursery_immediately_self_deadlocks :
    let st0 : ParentTgroupState :=
      { parentLockHeld := false, childLinked := true, nextNeighbor := .tgroupsSentinel }
    (buggyWithNurseryExit st0).2 = .selfDeadlock := by
  simp [buggyWithNurseryExit, buggyDetachStep]

/-- Theorem 3 (Bug B witness — subsequent `make-thread-group` deadlock after `parallel-map`):
    Even if the caller catches `typeException` from `parallel-map`, `parentLockHeld`
    remains `true`, so the next parent-lock acquisition deadlocks. -/
theorem buggy_parallel_map_deadlocks_next_caller :
    let st0 : ParentTgroupState :=
      { parentLockHeld := false, childLinked := true, nextNeighbor := .tgroupsSentinel }
    let (st1, r1) := buggyDetachStep st0
    let (_, r2) := buggyDetachStep st1
    r1 = .typeException ∧ r2 = .selfDeadlock := by
  simp [buggyDetachStep]

/-- Theorem 4 (Fixed detach safety & liveness): For ANY neighbor tag (`tgroupNode`
    or `tgroupsSentinel`), when entered with `parentLockHeld = false`, `fixedDetachStep`
    always returns `.ok`, unlinks the child (`childLinked = false`), and releases
    `parentLockHeld = false`. -/
theorem fixed_detach_always_succeeds_and_unlocks
    (linked : Bool) (tag : DeqNodeTag) :
    let st0 : ParentTgroupState :=
      { parentLockHeld := false, childLinked := linked, nextNeighbor := tag }
    let (st1, out) := fixedDetachStep st0
    out = .ok ∧ st1.parentLockHeld = false ∧ st1.childLinked = false := by
  cases tag <;> cases linked <;> simp [fixedDetachStep]

end GambitSMP.GerbilStdNurseryTgroupDetach
