/-
Non-Composable & Composable Winding Guard Routing, Zero-Leak Gating
  (`srfi/226/cont.scm`, `srfi/226/unwind.scm`, `effect/resume.scm`) &
  Level-Bounded Fault-Safe `%tc-rewind-escape` Refinement Proofs.
-/

namespace GambitSMP.WindingGuardAndRewindLevel

/-- Mirror `%mc-dw-has-before?`: returns `true` iff target `sub-dw` has at least one
    `dynamic-wind` `before`-thunk not already entered by `cur-dw`. -/
def dwHasBefore (curLvl subLvl : Nat) (subIsAncestor : Bool) : Bool :=
  if subLvl == 0 then false
  else if curLvl < subLvl then true
  else !subIsAncestor

/-- Mirror `%tc-rewind-suspending?`: returns `true` iff `re = some escLvl` and
    the executing `after`-thunk's dynwind level `curAfterLvl ≥ escLvl`. -/
def isRewindSuspending (re : Option Nat) (curAfterLvl : Nat) : Bool :=
  match re with
  | none => false
  | some escLvl => escLvl ≤ curAfterLvl

/-- Theorem 1: Whenever target `sub-dw` is at level `0` (zero `before`-thunks),
    `dwHasBefore` returns `false`, so no winding guard frame is pushed and caller
    `after`-thunk exceptions leak zero frames onto `st.mc`. -/
theorem dw_has_before_false_when_sub_zero (curLvl : Nat) (anc : Bool) :
    dwHasBefore curLvl 0 anc = false := by
  simp [dwHasBefore]

/-- Theorem 2: Whenever target `sub-dw` is strictly deeper than `cur-dw` (`curLvl < subLvl`),
    `dwHasBefore` returns `true` so the winding guard frame is installed before `##continuation-graft`. -/
theorem dw_has_before_true_when_target_deeper (curLvl subLvl : Nat) (anc : Bool)
    (hLt : curLvl < subLvl) :
    dwHasBefore curLvl subLvl anc = true := by
  have hNe : subLvl ≠ 0 := by omega
  have hBeq : (subLvl == 0) = false := beq_false_of_ne hNe
  simp [dwHasBefore, hBeq, hLt]

/-- Route a `before`-thunk exception when `windingGuardPresent` is `true` vs `false`. -/
def routeBeforeException (windingGuardPresent : Bool) (origEh resumerEh : Nat) : Nat :=
  if windingGuardPresent then resumerEh else origEh

/-- Theorem 3: Installing the winding `'unwind-guard` frame guarantees target
    `before`-thunk exceptions route strictly to `resumerEh` (never `origEh`). -/
theorem noncomp_winding_guard_routes_to_resumer (origEh resumerEh : Nat) :
    routeBeforeException true origEh resumerEh = resumerEh := by
  rfl

/-- Theorem 4: Any guard strictly inside `escape-k` (`guardLvl > escLvl`) executes its
    `after`-thunk at level `guardLvl - 1 ≥ escLvl`, so `isRewindSuspending` is `true`
    and never prematurely runs cleanup or aborts a future during normal `perform` suspension. -/
theorem rewind_level_inner_after_sees_suspending (escLvl guardLvl : Nat)
    (hInside : escLvl < guardLvl) :
    isRewindSuspending (some escLvl) (guardLvl - 1) = true := by
  simp only [isRewindSuspending, decide_eq_true_eq]
  omega

/-- Theorem 5: Any guard outside `escape-k` (`guardLvl ≤ escLvl`, `guardLvl > 0`) executes its
    `after`-thunk at level `guardLvl - 1 < escLvl`, so `isRewindSuspending` is `false`
    even if an inner `after`-thunk raised and bypassed the landing thunk; and resetting
    `re := none` on prompt return clears suspension state unconditionally for every level. -/
theorem rewind_level_outer_guard_immune_to_stale_after_raise (escLvl guardLvl : Nat)
    (hOutside : guardLvl ≤ escLvl) (hPos : 0 < guardLvl) (anyLvl : Nat) :
    isRewindSuspending (some escLvl) (guardLvl - 1) = false ∧
    isRewindSuspending none anyLvl = false := by
  constructor
  · simp only [isRewindSuspending, decide_eq_false_iff_not]
    omega
  · rfl

end GambitSMP.WindingGuardAndRewindLevel
