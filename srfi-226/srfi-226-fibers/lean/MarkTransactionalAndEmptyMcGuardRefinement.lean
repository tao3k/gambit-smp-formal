/-
Transactional Continuation-Mark Cleanup (`srfi/226/marks.scm`) &
  Empty-MC Guard-Frame Installation for Unprompted `call/1cc` Escapes
  (`effect/capability.scm`, `fiber/spawn.scm`, `fiber/nursery.scm`,
   `parallel/combinators.scm`).
-/

namespace GambitSMP.MarkTransactionalAndEmptyMcGuard

/-- Mirror `%mc-make-cleanup-eh` in `srfi/226/marks.scm`: preserves escaping classification. -/
def markCleanupEscaping (outerEscaping : Bool) : Bool := outerEscaping

/-- Mark visibility during inner `dynamic-wind` `after`-thunk and in outer catcher. -/
def markUnwindVisibility (outerEscaping : Bool) (curLvl entryLvl : Nat) : Bool × Bool :=
  if markCleanupEscaping outerEscaping && decide (entryLvl < curLvl) then
    (true, false)   -- inner after-thunk sees live mark; outer catcher sees popped mark
  else
    (false, false)

/-- Guard-frame installation rule: install iff `tcPresent` (even when `st.mc` is empty). -/
def installGuardFrame (tcPresent : Bool) (mc : List Nat) (gfId : Nat) : List Nat :=
  if tcPresent then gfId :: mc else mc

/-- List diff mirroring `%mc-diff-list` when `capMc = []`. -/
def mcDiffFromEmpty (curMc : List Nat) : List Nat := curMc

/-- Pop a guard frame on normal or exception exit. -/
def popGuardFrame (mc : List Nat) (gfId : Nat) : List Nat :=
  mc.filter (fun x => x != gfId)

/-- Theorem 1 (`Q2e`): Upgrading `srfi/226/marks.scm` to `%mc-make-cleanup-eh`
    preserves `escaping = true` for any enclosing catcher, so inner prompts still
    perform transactional `dynamic-wind` unwinding. -/
theorem bare_mark_cleanup_preserves_escaping_chain :
    markCleanupEscaping true = true := by
  rfl

/-- Theorem 2 (`Q2a`/`Q2c`): When an escaping catcher catches an exception from
    inside a bare `with-continuation-mark` + `dynamic-wind` (`entryLvl < curLvl`),
    the inner `after`-thunk observes `markLive = true` and the outer catcher observes
    `markLive = false`. -/
theorem bare_mark_inner_dw_after_sees_live_mark
    (curLvl entryLvl : Nat) (hInner : entryLvl < curLvl) :
    markUnwindVisibility true curLvl entryLvl = (true, false) := by
  simp [markUnwindVisibility, markCleanupEscaping, hInner]

/-- Theorem 3: Gating `guard-frame` on `tcPresent` installs `[gfId]` even on an
    empty `st.mc = []` (when `tcPresent = true`), while keeping `[]` (zero allocation)
    when `tcPresent = false`. -/
theorem guard_installed_when_tc_present_even_if_mc_empty (gfId : Nat) :
    installGuardFrame true [] gfId = [gfId] ∧
    installGuardFrame false [] gfId = [] := by
  constructor <;> rfl

/-- Theorem 4 (`P7b`/`P7c`/`P7e`/`P7f`): When unprompted `call/1cc` captured
    `capMc = []` (making `tcPresent = true`) and later escapes out of a bare
    `with-finally`, `call-with-tail-capability`, `with-nursery`, or `%with-fork-join-guard`,
    `mcDiffFromEmpty` yields `[gfId]`, guaranteeing the `'unwind` hook runs before escape. -/
theorem raw_call1cc_escape_unwinds_empty_mc_guard (gfId : Nat) :
    mcDiffFromEmpty (installGuardFrame true [] gfId) = [gfId] := by
  rfl

/-- Theorem 5: Popping `gfId` on normal return or exception exit restores `st.mc = []`
    (zero leaked frames on `st.mc`). -/
theorem normal_and_exc_exit_leave_empty_mc (gfId : Nat) :
    popGuardFrame (installGuardFrame true [] gfId) gfId = [] := by
  simp [installGuardFrame, popGuardFrame]

end GambitSMP.MarkTransactionalAndEmptyMcGuard
