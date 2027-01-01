import LeanPoo.Object.MOP
import LeanPoo.Object.CodeBoundMOP
import LeanPoo.Object.CodeContractSyntax
import LeanPoo.Business.Modular
import LeanPoo.Business.Strategy

/-!
  Scheme-MOP / CLOS GC Bounded-Heap Budget & Policy Controller Business-Logic
  Verification (`GcBudgetAndPolicyBusinessLogic`).

  Architected idiomatically on `LeanPoo`'s Scheme MOP / CLOS dispatch substrate
  (`C4Dispatch`, `MOP.simple1`, `SimplePolicy.all` = `contract-and`,
  `SimplePolicy.append` = `policy-append`, `Multimethod.build`, `MOP.defitem`,
  `MOP.stackProto`) composed with `LeanPoo.Business` (`business_refine`,
  `sealed_rule`, `forbid_rule`, `threat_query`, `economic_law`,
  `ConservationLaw`, `WindowBudgetLaw`, `BusinessRefines`, `RuntimeMonitor`,
  `refuteBusinessThreats`, `refuteEconomicLaw`, `exportEconomicCounterexample`):

  1. **Scheme-MOP / CLOS C4 GC Policy Generic Family (`GcPolicyCarrier`,
     `gcPolicyAdmitMop`, `gcPolicyDiagnosticsMop`)**:
     Every GC policy red-line dispatches through C4 precedence chains using
     `contract-and` (`SimplePolicy.all`) and `policy-append`
     (`SimplePolicy.append`), proving cache soundness (`Multimethod.CacheSound`)
     and demonstrating live MOP rejection of all 5 real Gambit C bugs below.
  2. **`lib/_mem/gc-bounded-budget.inc.c`**:
     - `gc_policy_mutator_section_cap`: clamping `mut_cap` up to `min_req`
       consumes Survivor evacuation backing (`mut_cap + backing > cap`).
     - `gc_policy_allow_full_span_eden`: omits `full_dest` backing multiplier
       (`1 * surv` instead of `2 * surv`, `next_f + next_f/8` instead of
       `2 * next_f`) under half-span mature destinations.
  3. **`lib/_mem/gc-policy-controller.inc.c`**:
     - `gc_policy_record_major_confirmed_live`: slow-drift exponential backoff
       arbitrage (`+9%` per Major GC ratchets `idle_backoff` to `4` = `16x`
       delay while cumulative live words grow `+39%`, unbounded over N cycles).
     - `gc_policy_should_prefer_inplace_immix_major` &
       `gc_policy_should_probe_post_spike_immix`: `min(soft_cap, satb_floor)`
       inversion violating the documented `max(soft_cap, 4 * satb_floor)` floor.
     - `gc_policy_pause_sla_nursery_cap_secs`: clamping `raw_secs = 0` up to
       `procs` violates Pause-SLA when `pause_budget_us <= root_overhead_us`.

  Zero `sorryAx`, zero `native_decide`, zero SMT in the Lean 4 proof TCB.
-/

namespace Gambit.GenerationalGc.GcBudgetAndPolicyBusinessLogic

open LeanPoo.Object
open LeanPoo.Object.MethodCombination
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Prototype
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open scoped LeanPoo.Business.Syntax

/-! ## 1. Exact Production Formulas vs Root-Cause Fixes -/

/-- Survivor evacuation backing requirement under `max_heap > 0`:
full-span mature destinations require `surv` sections; half-span mature
destinations require `2 * surv` sections. -/
def survivorBacking (surv : Nat) (fullDest : Bool) : Nat :=
  if fullDest then surv else 2 * surv

/-- Exact translation of `gc_policy_mutator_section_cap` from
`lib/_mem/gc-bounded-budget.inc.c`: clamping `cap - backing` up to `min_req`
can eat directly into Survivor evacuation backing. -/
def gcPolicyMutatorSectionCapBuggy (cap mat surv : Nat) (fullDest : Bool) (np : Nat) : Nat :=
  if cap == 0 || surv == 0 then cap
  else
    let effNp := if np > 0 then np else 1
    let backing := survivorBacking surv fullDest
    let mutCap := cap - backing
    let minReq := min cap (mat + surv + 2 * effNp)
    if mutCap < minReq then minReq else mutCap

/-- Root-cause fixed mutator section cap preserving `mut_cap + backing ≤ cap`. -/
def gcPolicyMutatorSectionCapFixed (cap surv : Nat) (fullDest : Bool) : Nat :=
  if cap == 0 || surv == 0 then cap
  else cap - survivorBacking surv fullDest

theorem gcPolicyMutatorSectionCapFixed_preserves_reserve
    (cap surv : Nat) (fullDest : Bool) (hFit : survivorBacking surv fullDest ≤ cap) :
    gcPolicyMutatorSectionCapFixed cap surv fullDest + survivorBacking surv fullDest ≤ cap := by
  cases fullDest <;> simp [gcPolicyMutatorSectionCapFixed, survivorBacking] at hFit ⊢ <;>
    split <;> omega

/-- Exact translation of `gc_policy_allow_full_span_eden` from
`lib/_mem/gc-bounded-budget.inc.c`: ignores `full_dest`. -/
def gcPolicyAllowFullSpanEdenBuggy (np mat surv usedFull total l2 cap : Nat) : Bool :=
  let unit := if l2 > 0 then l2 else 1
  let effNp := if np > 0 then np else 1
  let retained := mat + surv
  let nextF := usedFull + 1
  if retained < unit || cap == 0 then false
  else decide (total + nextF + surv + (nextF / 8) + 2 * effNp + 2 ≤ cap)

/-- Exact evacuation headroom needed for `nextF` full-span Eden + `surv`
Survivor sections in `fullDest` destination mode. -/
def fullSpanEdenRequiredBacking (surv nextF : Nat) (fullDest : Bool) : Nat :=
  if fullDest then nextF + surv + (nextF / 8) else 2 * nextF + 2 * surv

/-- Root-cause fixed full-span Eden admission gate parameterized by `fullDest`. -/
def gcPolicyAllowFullSpanEdenFixed (np mat surv usedFull total l2 cap : Nat) (fullDest : Bool) : Bool :=
  let unit := if l2 > 0 then l2 else 1
  let effNp := if np > 0 then np else 1
  let retained := mat + surv
  let nextF := usedFull + 1
  if retained < unit || cap == 0 then false
  else decide (total + fullSpanEdenRequiredBacking surv nextF fullDest + 2 * effNp + 2 ≤ cap)

theorem gcPolicyAllowFullSpanEdenFixed_sound
    (np mat surv usedFull total l2 cap : Nat) (fullDest : Bool)
    (hAdmit : gcPolicyAllowFullSpanEdenFixed np mat surv usedFull total l2 cap fullDest = true) :
    total + fullSpanEdenRequiredBacking surv (usedFull + 1) fullDest +
      2 * (if np > 0 then np else 1) + 2 ≤ cap := by
  unfold gcPolicyAllowFullSpanEdenFixed at hAdmit
  dsimp only at hAdmit
  by_cases hSkip : ((decide (mat + surv < if l2 > 0 then l2 else 1) || (cap == 0)) = true)
  · simp [hSkip] at hAdmit
  · simp [hSkip] at hAdmit
    exact hAdmit

/-- State for `gc_policy_record_major_confirmed_live`. -/
structure MajorBackoffState where
  confirmedLive : Nat
  anchorLive : Nat
  idleBackoff : Nat
  deriving DecidableEq, Repr

/-- Exact C implementation of `gc_policy_record_major_confirmed_live`:
compares `newLive` against moving `confirmedLive` within `[0.9x, 1.1x]` and
overwrites `confirmedLive := newLive` on every cycle. -/
def recordMajorConfirmedBuggy (s : MajorBackoffState) (newLive : Nat) : MajorBackoffState :=
  if s.confirmedLive > 0 &&
     newLive * 10 ≥ s.confirmedLive * 9 &&
     newLive * 10 ≤ s.confirmedLive * 11 then
    { s with
      confirmedLive := newLive
      idleBackoff := if s.idleBackoff < 4 then s.idleBackoff + 1 else 4 }
  else
    { confirmedLive := newLive, anchorLive := newLive, idleBackoff := 0 }

/-- Root-cause anchored implementation: keeps `anchorLive` fixed whenever
`idleBackoff` increments so cumulative multi-cycle drift resets backoff to `0`. -/
def recordMajorConfirmedAnchored (s : MajorBackoffState) (newLive : Nat) : MajorBackoffState :=
  if s.anchorLive > 0 &&
     newLive * 10 ≥ s.anchorLive * 9 &&
     newLive * 10 ≤ s.anchorLive * 11 then
    { s with
      confirmedLive := newLive
      idleBackoff := if s.idleBackoff < 4 then s.idleBackoff + 1 else 4 }
  else
    { confirmedLive := newLive, anchorLive := newLive, idleBackoff := 0 }

/-- Exact C formula of `eff_floor` in `gc_policy_should_prefer_inplace_immix_major`
and `gc_policy_should_probe_post_spike_immix` (`min(softCap, satbFloor)`). -/
def inplaceImmixFloorBuggy (softCap l2Secs : Nat) : Nat :=
  let unit := if l2Secs > 0 then l2Secs else 1
  let satbFloor := 2 * unit
  if softCap > 0 && softCap < satbFloor then softCap else satbFloor

/-- Spec-faithful floor `max(soft_cap_secs, 4 * satb_floor)`. -/
def inplaceImmixFloorFixed (softCap l2Secs : Nat) : Nat :=
  let unit := if l2Secs > 0 then l2Secs else 1
  let satbFloor := 2 * unit
  max softCap (4 * satbFloor)

/-- Exact C formula of `gc_policy_pause_sla_nursery_cap_secs`. -/
def pauseSlaNurseryCapBuggy (pauseBudgetUs rootOverheadUs copyRateWpus survPermille procs secWords : Nat) : Nat :=
  let floorSecs := if procs > 0 then procs else 1
  if pauseBudgetUs == 0 || copyRateWpus == 0 || secWords == 0 then 0
  else
    let maxCopy := if pauseBudgetUs > rootOverheadUs then (pauseBudgetUs - rootOverheadUs) * copyRateWpus else 0
    let effSurv := if survPermille ≥ 100 then survPermille else 100
    let rawSecs := ((maxCopy * 1000) / effSurv) / secWords
    if rawSecs > floorSecs then rawSecs else floorSecs

/-- Root-cause fixed Pause-SLA cap: returns `0` when `pauseBudgetUs ≤ rootOverheadUs`. -/
def pauseSlaNurseryCapFixed (pauseBudgetUs rootOverheadUs copyRateWpus survPermille _procs secWords : Nat) : Nat :=
  if pauseBudgetUs ≤ rootOverheadUs || copyRateWpus == 0 || secWords == 0 then 0
  else
    let maxCopy := (pauseBudgetUs - rootOverheadUs) * copyRateWpus
    let effSurv := if survPermille ≥ 100 then survPermille else 100
    ((maxCopy * 1000) / effSurv) / secWords

/-! ## 2. Scheme-MOP / CLOS C4 GC Policy Generic Family (`contract-and` & `policy-append`) -/

/-- Prototype-dispatched GC policy decision snapshot carrying its C4 precedence
chain so CLOS-MOP generics enforce every inherited policy layer automatically. -/
structure GcPolicyDecision where
  c4Precedence : List String
  capSecs : Nat
  proposedMutCap : Nat
  survSecs : Nat
  fullDest : Bool
  allowFullSpanEden : Bool
  totalSecs : Nat
  usedFullEden : Nat
  np : Nat
  backoffState : MajorBackoffState
  softCapSecs : Nat
  l2Secs : Nat
  effImmixFloor : Nat
  pauseBudgetUs : Nat
  rootOverheadUs : Nat
  proposedPauseNursery : Nat
  deriving DecidableEq, Repr

instance : C4Dispatch GcPolicyDecision where
  precedence d := d.c4Precedence

/-- Standard C4 precedence chain for full production generational GC policy:
most-specific child policy delegates through every sealed ancestor layer. -/
def productionGcPolicyC4 : List String :=
  [ "bounded-gc-policy"
  , "survivor-reserve-policy"
  , "anchored-backoff-policy"
  , "immix-floor-policy"
  , "pause-sla-policy"
  , "base-gc-policy" ]

/-- Scheme-MOP `contract-and` (`SimplePolicy.all`) CLOS generic function
checking every GC policy red line across the C4 ancestry. Because `SimplePolicy.all`
is strictly conjunctive, no child specialization can weaken any inherited rule. -/
def gcPolicyAdmitMop :
    Multimethod GcPolicyDecision (SimpleContribution GcPolicyDecision Id Bool Bool) (Id Bool) :=
  let base := MOP.simple1 (α := GcPolicyDecision) (M := Id) SimplePolicy.all
  { base with
    index :=
      ((((((MethodIndex.empty.prepend (MOP.on1 "base-gc-policy")
        (.always (.item fun d => pure (decide (d.proposedMutCap ≤ d.capSecs))))).prepend
        (MOP.on1 "survivor-reserve-policy")
        (.always (.item fun d =>
          pure (decide (d.proposedMutCap + survivorBacking d.survSecs d.fullDest ≤ d.capSecs))))).prepend
        (MOP.on1 "bounded-gc-policy")
        (.always (.item fun d =>
          pure (if d.allowFullSpanEden then
                  decide (d.totalSecs + fullSpanEdenRequiredBacking d.survSecs (d.usedFullEden + 1) d.fullDest +
                          2 * (if d.np > 0 then d.np else 1) ≤ d.capSecs)
                else true)))).prepend
        (MOP.on1 "anchored-backoff-policy")
        (.always (.item fun d =>
          pure (decide (d.backoffState.idleBackoff ≤ 4 ∧
                        (d.backoffState.idleBackoff == 0 ||
                         (d.backoffState.anchorLive > 0 ∧
                          d.backoffState.confirmedLive * 10 ≥ d.backoffState.anchorLive * 9 ∧
                          d.backoffState.confirmedLive * 10 ≤ d.backoffState.anchorLive * 11))))))).prepend
        (MOP.on1 "immix-floor-policy")
        (.always (.item fun d =>
          pure (let satbFloor := 2 * (if d.l2Secs > 0 then d.l2Secs else 1)
                decide (4 * satbFloor ≤ d.effImmixFloor ∧ d.softCapSecs ≤ d.effImmixFloor))))).prepend
        (MOP.on1 "pause-sla-policy")
        (.always (.item fun d =>
          pure (if d.pauseBudgetUs > 0 && d.pauseBudgetUs ≤ d.rootOverheadUs then
                  decide (d.proposedPauseNursery == 0)
                else true))))
    cache := {} }

/-- Kernel-proved shape-cache soundness for `gcPolicyAdmitMop` (`call = referenceCall`). -/
theorem gcPolicyAdmitMop_cacheSound : gcPolicyAdmitMop.CacheSound :=
  gcPolicyAdmitMop.cacheSound_of_empty rfl

/-- Scheme-MOP `policy-append` (`SimplePolicy.append String`) CLOS generic
collecting exact violation diagnostics from every C4 ancestor layer. -/
def gcPolicyDiagnosticsMop :
    Multimethod GcPolicyDecision
      (SimpleContribution GcPolicyDecision Id (List String) (List String))
      (Id (List String)) :=
  let base := MOP.simple1 (α := GcPolicyDecision) (M := Id) (SimplePolicy.append String)
  { base with
    index :=
      (((((MethodIndex.empty.prepend (MOP.on1 "survivor-reserve-policy")
        (.always (.item fun d =>
          pure (if d.proposedMutCap + survivorBacking d.survSecs d.fullDest ≤ d.capSecs then []
                else ["survivor-reserve-overcommit"])))).prepend
        (MOP.on1 "bounded-gc-policy")
        (.always (.item fun d =>
          pure (if d.allowFullSpanEden &&
                   !(d.totalSecs + fullSpanEdenRequiredBacking d.survSecs (d.usedFullEden + 1) d.fullDest +
                     2 * (if d.np > 0 then d.np else 1) ≤ d.capSecs) then
                  ["full-span-eden-half-dest-underreserve"]
                else [])))).prepend
        (MOP.on1 "anchored-backoff-policy")
        (.always (.item fun d =>
          pure (if d.backoffState.idleBackoff > 0 &&
                   !(d.backoffState.anchorLive > 0 &&
                     d.backoffState.confirmedLive * 10 ≥ d.backoffState.anchorLive * 9 &&
                     d.backoffState.confirmedLive * 10 ≤ d.backoffState.anchorLive * 11) then
                  ["slow-drift-backoff-arbitrage"]
                else [])))).prepend
        (MOP.on1 "immix-floor-policy")
        (.always (.item fun d =>
          pure (let satbFloor := 2 * (if d.l2Secs > 0 then d.l2Secs else 1)
                if 4 * satbFloor ≤ d.effImmixFloor && d.softCapSecs ≤ d.effImmixFloor then []
                else ["inplace-immix-floor-inversion"])))).prepend
        (MOP.on1 "pause-sla-policy")
        (.always (.item fun d =>
          pure (if d.pauseBudgetUs > 0 && d.pauseBudgetUs ≤ d.rootOverheadUs &&
                   d.proposedPauseNursery > 0 then
                  ["pause-sla-zero-headroom-overadmit"]
                else []))))
    cache := {} }

/-- Kernel-proved shape-cache soundness for `gcPolicyDiagnosticsMop`. -/
theorem gcPolicyDiagnosticsMop_cacheSound : gcPolicyDiagnosticsMop.CacheSound :=
  gcPolicyDiagnosticsMop.cacheSound_of_empty rfl

/-- Simplify concrete `MethodIndex` lookups and `referenceCall` evaluations
algebraically in the Lean 4 kernel (`0 sorryAx`, `0 native_decide`). -/
private theorem lookup_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M)) :
    (MethodIndex.node v cs).lookup [] = v := by
  conv => lhs; unfold MethodIndex.lookup

private theorem lookup_node_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (k : Specializer) (ks : List Specializer) :
    (MethodIndex.node v cs).lookup (k :: ks) =
      ((MethodIndex.child? cs k).map (fun c => c.lookup ks)).getD [] := by
  conv => lhs; unfold MethodIndex.lookup

private theorem alter_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (f : List M → List M) :
    (MethodIndex.node v cs).alter [] f = .node (f v) cs := by
  conv => lhs; unfold MethodIndex.alter

private theorem alter_node_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (k : Specializer) (ks : List Specializer) (f : List M → List M) :
    (MethodIndex.node v cs).alter (k :: ks) f =
      let child := (MethodIndex.child? cs k).getD MethodIndex.empty
      let updated := child.alter ks f
      let children :=
        if cs.any (fun entry => entry.1 == k) then
          cs.map fun entry => if entry.1 == k then (k, updated) else entry
        else cs ++ [(k, updated)]
      .node v children := by
  conv => lhs; unfold MethodIndex.alter

/-- Evaluate the Scheme-MOP `contract-and` policy oracle via `referenceCall`
(proved equal to cached `call` by `gcPolicyAdmitMop_cacheSound`). -/
def evalGcPolicyAdmit (d : GcPolicyDecision) : Except MultimethodError Bool :=
  gcPolicyAdmitMop.referenceCall d

/-- Evaluate the Scheme-MOP `policy-append` diagnostic oracle via `referenceCall`
(proved equal to cached `call` by `gcPolicyDiagnosticsMop_cacheSound`). -/
def evalGcPolicyDiagnostics (d : GcPolicyDecision) : Except MultimethodError (List String) :=
  gcPolicyDiagnosticsMop.referenceCall d

/-- Concrete snapshot constructed from the REAL buggy Gambit C formulas across
all 5 budget/policy defects simultaneously. -/
def realBuggyCCombinedDecision : GcPolicyDecision :=
  let driftEnd := [109, 118, 128, 139].foldl recordMajorConfirmedBuggy
    { confirmedLive := 100, anchorLive := 100, idleBackoff := 0 }
  { c4Precedence := productionGcPolicyC4
    capSecs := 20
    proposedMutCap := gcPolicyMutatorSectionCapBuggy 20 10 4 false 2
    survSecs := 4
    fullDest := false
    allowFullSpanEden := gcPolicyAllowFullSpanEdenBuggy 2 4 4 0 10 1 22
    totalSecs := 10
    usedFullEden := 0
    np := 2
    backoffState := driftEnd
    softCapSecs := 2
    l2Secs := 4
    effImmixFloor := inplaceImmixFloorBuggy 2 4
    pauseBudgetUs := 500
    rootOverheadUs := 600
    proposedPauseNursery := pauseSlaNurseryCapBuggy 500 600 100 500 8 131072 }

/-- Concrete snapshot constructed from the root-cause FIXED formulas on the exact
same adversarial inputs. -/
def fixedCombinedDecision : GcPolicyDecision :=
  let driftEnd := [109, 118, 128, 139].foldl recordMajorConfirmedAnchored
    { confirmedLive := 100, anchorLive := 100, idleBackoff := 0 }
  { c4Precedence := productionGcPolicyC4
    capSecs := 20
    proposedMutCap := gcPolicyMutatorSectionCapFixed 20 4 false
    survSecs := 4
    fullDest := false
    allowFullSpanEden := gcPolicyAllowFullSpanEdenFixed 2 4 4 0 10 1 22 false
    totalSecs := 10
    usedFullEden := 0
    np := 2
    backoffState := driftEnd
    softCapSecs := 2
    l2Secs := 4
    effImmixFloor := inplaceImmixFloorFixed 2 4
    pauseBudgetUs := 500
    rootOverheadUs := 600
    proposedPauseNursery := pauseSlaNurseryCapFixed 500 600 100 500 8 131072 }

macro "eval_gc_policy_mop" : tactic =>
  `(tactic| simp [
      evalGcPolicyAdmit, evalGcPolicyDiagnostics,
      gcPolicyAdmitMop, gcPolicyDiagnosticsMop,
      realBuggyCCombinedDecision, fixedCombinedDecision, productionGcPolicyC4,
      gcPolicyMutatorSectionCapBuggy, gcPolicyMutatorSectionCapFixed,
      gcPolicyAllowFullSpanEdenBuggy, gcPolicyAllowFullSpanEdenFixed,
      fullSpanEdenRequiredBacking, survivorBacking,
      recordMajorConfirmedBuggy, recordMajorConfirmedAnchored,
      inplaceImmixFloorBuggy, inplaceImmixFloorFixed,
      pauseSlaNurseryCapBuggy, pauseSlaNurseryCapFixed,
      MOP.simple1, MOP.on1,
      Multimethod.simple, Multimethod.referenceCall, Multimethod.precedence,
      C4Dispatch.precedence,
      MethodIndex.prepend, MethodIndex.insert, MethodIndex.empty,
      MethodIndex.reference, MethodIndex.tuples, MethodIndex.child?,
      alter_node_nil, alter_node_cons, lookup_node_nil, lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      MethodCombination.simpleEffective, MethodCombination.SimpleMethods.prepend,
      MethodCombination.runSimpleTail, MethodCombination.callChain,
      SimplePolicy.all, SimplePolicy.append,
      bind, pure, Id.run,
      BEq.beq, instBEqSpecializer.beq])

/-- **Scheme-MOP `contract-and` Live Rejection**: the CLOS C4 policy oracle
rejects the real buggy C formulas in a single generic dispatch call. -/
theorem gcPolicyMop_rejects_real_buggy_c :
    evalGcPolicyAdmit realBuggyCCombinedDecision = .ok false := by
  eval_gc_policy_mop

/-- **Scheme-MOP `policy-append` Exhaustive Multi-Layer Diagnostics**: C4
dispatch collects all 5 real Gambit C business-logic defects in exact
precedence order. -/
theorem gcPolicyMop_collects_all_five_c_defects :
    evalGcPolicyDiagnostics realBuggyCCombinedDecision =
      .ok [ "full-span-eden-half-dest-underreserve"
          , "survivor-reserve-overcommit"
          , "slow-drift-backoff-arbitrage"
          , "inplace-immix-floor-inversion"
          , "pause-sla-zero-headroom-overadmit" ] := by
  eval_gc_policy_mop

/-- **Scheme-MOP `contract-and` & `policy-append` Acceptance**: the root-cause
fixed formulas satisfy every ancestor layer with zero diagnostics. -/
theorem gcPolicyMop_accepts_fixed_formulas :
    evalGcPolicyAdmit fixedCombinedDecision = .ok true ∧
    evalGcPolicyDiagnostics fixedCombinedDecision = .ok [] := by
  constructor <;> eval_gc_policy_mop

/-! ## 3. Constructive Kernel Disproofs (`EconomicLaw` & `BackwardSearch`) -/

structure BoundedCapWitness where
  cap : Nat
  mat : Nat
  surv : Nat
  fullDest : Bool
  np : Nat
  deriving DecidableEq, Repr

def mutatorCapReserveLawBuggy : EconomicLaw BoundedCapWitness :=
  economic_law "bounded-heap-mutator-cap-reserve-conservation" (w : BoundedCapWitness)
    witnesses: [ { cap := 20, mat := 6, surv := 2, fullDest := true, np := 2 }
               , { cap := 20, mat := 10, surv := 4, fullDest := false, np := 2 } ]
    ?- decide (gcPolicyMutatorSectionCapBuggy w.cap w.mat w.surv w.fullDest w.np +
               survivorBacking w.surv w.fullDest ≤ w.cap)

def mutatorCapBuggyWitness : BoundedCapWitness :=
  { cap := 20, mat := 10, surv := 4, fullDest := false, np := 2 }

theorem mutatorCap_buggy_refuted_witness :
    refuteEconomicLaw mutatorCapReserveLawBuggy = some mutatorCapBuggyWitness := rfl

theorem mutatorCap_buggy_disproves_reserve_conservation :
    ¬ (∀ w : BoundedCapWitness, mutatorCapReserveLawBuggy.holds w = true) :=
  refuteEconomicLaw_disproves mutatorCapReserveLawBuggy mutatorCapBuggyWitness
    mutatorCap_buggy_refuted_witness

def mutatorCapCounterexampleJson : CounterexampleWitness :=
  exportEconomicCounterexample mutatorCapReserveLawBuggy mutatorCapBuggyWitness
    (fun w => Lean.Json.mkObj
      [ ("cap", Lean.Json.num w.cap)
      , ("mat", Lean.Json.num w.mat)
      , ("surv", Lean.Json.num w.surv)
      , ("fullDest", .bool w.fullDest)
      , ("np", Lean.Json.num w.np) ])
    (Lean.Json.mkObj [("maxTotalWithBacking", Lean.Json.num 20)])
    (Lean.Json.mkObj [("mutCap", Lean.Json.num 18), ("backing", Lean.Json.num 8), ("sum", Lean.Json.num 26)])
    "lib/_mem/gc-bounded-budget.inc.c:gc_policy_mutator_section_cap clamps up into survivor backing"

structure FullSpanEdenWitness where
  np : Nat
  mat : Nat
  surv : Nat
  usedFull : Nat
  total : Nat
  l2 : Nat
  cap : Nat
  fullDest : Bool
  deriving DecidableEq, Repr

def fullSpanEdenLawBuggy : EconomicLaw FullSpanEdenWitness :=
  economic_law "full-span-eden-half-dest-evac-headroom" (w : FullSpanEdenWitness)
    witnesses: [ { np := 2, mat := 4, surv := 4, usedFull := 0, total := 10, l2 := 1, cap := 22, fullDest := false } ]
    ?- (if gcPolicyAllowFullSpanEdenBuggy w.np w.mat w.surv w.usedFull w.total w.l2 w.cap then
          decide (w.total + fullSpanEdenRequiredBacking w.surv (w.usedFull + 1) w.fullDest +
                  2 * (if w.np > 0 then w.np else 1) ≤ w.cap)
        else true)

def fullSpanEdenBuggyWitness : FullSpanEdenWitness :=
  { np := 2, mat := 4, surv := 4, usedFull := 0, total := 10, l2 := 1, cap := 22, fullDest := false }

theorem fullSpanEden_buggy_refuted_witness :
    refuteEconomicLaw fullSpanEdenLawBuggy = some fullSpanEdenBuggyWitness := rfl

theorem fullSpanEden_buggy_disproves_evac_headroom :
    ¬ (∀ w : FullSpanEdenWitness, fullSpanEdenLawBuggy.holds w = true) :=
  refuteEconomicLaw_disproves fullSpanEdenLawBuggy fullSpanEdenBuggyWitness
    fullSpanEden_buggy_refuted_witness

/-! ### Slow-Drift Exponential Backoff Arbitrage: BackwardSearch + 2-Trace Split Law -/

inductive DriftAction where
  | slowDriftStep (newLive : Nat)
  deriving DecidableEq, Repr

def driftInit : MajorBackoffState :=
  { confirmedLive := 100, anchorLive := 100, idleBackoff := 0 }

def driftBuggyStepFn (s : MajorBackoffState) : List (DriftAction × MajorBackoffState) :=
  if s.confirmedLive == 100 then [(.slowDriftStep 109, recordMajorConfirmedBuggy s 109)]
  else if s.confirmedLive == 109 then [(.slowDriftStep 118, recordMajorConfirmedBuggy s 118)]
  else if s.confirmedLive == 118 then [(.slowDriftStep 128, recordMajorConfirmedBuggy s 128)]
  else if s.confirmedLive == 128 then [(.slowDriftStep 139, recordMajorConfirmedBuggy s 139)]
  else []

def driftBuggyStates : List MajorBackoffState :=
  [ driftInit
  , { confirmedLive := 109, anchorLive := 100, idleBackoff := 1 }
  , { confirmedLive := 118, anchorLive := 100, idleBackoff := 2 }
  , { confirmedLive := 128, anchorLive := 100, idleBackoff := 3 }
  , { confirmedLive := 139, anchorLive := 100, idleBackoff := 4 } ]

def slowDriftThreat : ThreatGoal MajorBackoffState :=
  threat_query "slow-drift-backoff-arbitrage" (s : MajorBackoffState)
    severity: "high"
    ?- decide (s.idleBackoff == 4 ∧ s.confirmedLive * 10 > s.anchorLive * 12)

def slowDriftBuggySpec : BusinessSpec MajorBackoffState DriftAction :=
  { name := "major-backoff-slow-drift-buggy"
    protocol :=
      { inv := fun _ => True
        authorized := fun _ _ => True
        transition := fun _ _ _ => True
        step_sound := fun _ _ _ _ _ _ => trivial }
    threats := [slowDriftThreat] }

def slowDriftBuggySys : BackwardSystem MajorBackoffState DriftAction where
  isInit := fun s => s == driftInit
  stepRel := fun s a s' => (a, s') ∈ driftBuggyStepFn s
  predecessors := forwardPredecessors driftBuggyStates driftBuggyStepFn
  pred_sound := fun s' a s hMem =>
    forwardPredecessors_sound driftBuggyStates driftBuggyStepFn s' a s hMem

def slowDriftExpectedTrace : AttackTrace MajorBackoffState DriftAction :=
  { initial := driftInit
    steps :=
      [ (.slowDriftStep 109, { confirmedLive := 109, anchorLive := 100, idleBackoff := 1 })
      , (.slowDriftStep 118, { confirmedLive := 118, anchorLive := 100, idleBackoff := 2 })
      , (.slowDriftStep 128, { confirmedLive := 128, anchorLive := 100, idleBackoff := 3 })
      , (.slowDriftStep 139, { confirmedLive := 139, anchorLive := 100, idleBackoff := 4 }) ] }

theorem slowDrift_backward_synthesizes_attack :
    refuteBusinessThreats slowDriftBuggySpec slowDriftBuggySys driftBuggyStates 6 64 =
      .refuted slowDriftExpectedTrace := rfl

theorem slowDrift_buggy_disproves_safety :
    ¬ (∀ s, Reachable slowDriftBuggySys.isInit slowDriftBuggySys.stepRel s →
         slowDriftBuggySpec.anyThreatActive s = false) :=
  refuteBusinessThreats_disproves_safety slowDriftBuggySpec slowDriftBuggySys
    driftBuggyStates 6 64 slowDriftExpectedTrace slowDrift_backward_synthesizes_attack

def slowDriftSplitConsistencyLaw : EconomicLaw (List Nat) :=
  economic_law "major-backoff-split-drift-consistency" (steps : List Nat)
    witnesses: [[109, 118, 128, 139]]
    ?- (let splitEnd := steps.foldl recordMajorConfirmedBuggy driftInit
        let directEnd := recordMajorConfirmedBuggy driftInit (steps.getLastD 100)
        decide (splitEnd.idleBackoff ≤ directEnd.idleBackoff))

theorem slowDrift_split_arbitrage_refuted :
    refuteEconomicLaw slowDriftSplitConsistencyLaw = some [109, 118, 128, 139] := rfl

theorem slowDrift_split_arbitrage_disproves_consistency :
    ¬ (∀ xs : List Nat, slowDriftSplitConsistencyLaw.holds xs = true) :=
  refuteEconomicLaw_disproves slowDriftSplitConsistencyLaw [109, 118, 128, 139]
    slowDrift_split_arbitrage_refuted

def anchoredBackoffInv (s : MajorBackoffState) : Prop :=
  s.idleBackoff ≤ 4 ∧
  (s.idleBackoff > 0 →
    s.anchorLive > 0 ∧
    s.confirmedLive * 10 ≥ s.anchorLive * 9 ∧
    s.confirmedLive * 10 ≤ s.anchorLive * 11)

theorem recordMajorConfirmedAnchored_preserves_inv (s : MajorBackoffState) (newLive : Nat)
    (_hInv : anchoredBackoffInv s) :
    anchoredBackoffInv (recordMajorConfirmedAnchored s newLive) := by
  unfold recordMajorConfirmedAnchored anchoredBackoffInv
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    dsimp only
    refine ⟨by split <;> omega, ?_⟩
    intro _
    exact ⟨hCond.1.1, hCond.1.2, hCond.2⟩
  · dsimp only
    refine ⟨by omega, ?_⟩
    intro hGt
    omega

def inplaceImmixFloorLawBuggy : EconomicLaw (Nat × Nat) :=
  economic_law "inplace-immix-floor-exceeds-satb-and-softcap" (p : Nat × Nat)
    witnesses: [(2, 4), (16, 2)]
    ?- (let satbFloor := 2 * (if p.2 > 0 then p.2 else 1)
        decide (4 * satbFloor ≤ inplaceImmixFloorBuggy p.1 p.2 ∧
                p.1 ≤ inplaceImmixFloorBuggy p.1 p.2))

theorem inplaceImmixFloor_buggy_refuted :
    refuteEconomicLaw inplaceImmixFloorLawBuggy = some (2, 4) := rfl

theorem inplaceImmixFloor_buggy_disproves_spec :
    ¬ (∀ p : Nat × Nat, inplaceImmixFloorLawBuggy.holds p = true) :=
  refuteEconomicLaw_disproves inplaceImmixFloorLawBuggy (2, 4) inplaceImmixFloor_buggy_refuted

theorem inplaceImmixFloorFixed_respects_spec_and_monotone
    (s1 s2 l2 : Nat) (hLe : s1 ≤ s2) :
    inplaceImmixFloorFixed s1 l2 ≤ inplaceImmixFloorFixed s2 l2 ∧
    4 * (2 * (if l2 > 0 then l2 else 1)) ≤ inplaceImmixFloorFixed s1 l2 ∧
    s1 ≤ inplaceImmixFloorFixed s1 l2 := by
  unfold inplaceImmixFloorFixed
  dsimp only
  omega

structure PauseSlaWitness where
  pauseBudgetUs : Nat
  rootOverheadUs : Nat
  copyRateWpus : Nat
  survPermille : Nat
  procs : Nat
  secWords : Nat
  deriving DecidableEq, Repr

def pauseSlaZeroHeadroomLawBuggy : EconomicLaw PauseSlaWitness :=
  economic_law "pause-sla-zero-copy-headroom-admits-zero" (w : PauseSlaWitness)
    witnesses: [ { pauseBudgetUs := 500, rootOverheadUs := 600, copyRateWpus := 100,
                   survPermille := 500, procs := 8, secWords := 131072 } ]
    ?- (if w.pauseBudgetUs ≤ w.rootOverheadUs then
          decide (pauseSlaNurseryCapBuggy w.pauseBudgetUs w.rootOverheadUs
                    w.copyRateWpus w.survPermille w.procs w.secWords == 0)
        else true)

def pauseSlaBuggyWitness : PauseSlaWitness :=
  { pauseBudgetUs := 500, rootOverheadUs := 600, copyRateWpus := 100,
    survPermille := 500, procs := 8, secWords := 131072 }

theorem pauseSla_buggy_refuted :
    refuteEconomicLaw pauseSlaZeroHeadroomLawBuggy = some pauseSlaBuggyWitness := rfl

theorem pauseSla_buggy_disproves_zero_headroom :
    ¬ (∀ w : PauseSlaWitness, pauseSlaZeroHeadroomLawBuggy.holds w = true) :=
  refuteEconomicLaw_disproves pauseSlaZeroHeadroomLawBuggy pauseSlaBuggyWitness
    pauseSla_buggy_refuted

/-! ## 4. Unbounded Bounded-Heap `BusinessSpec`, `WindowBudgetLaw` & `RuntimeMonitor` -/

structure BoundedHeapState where
  epoch : Nat
  capSecs : Nat
  matSecs : Nat
  survSecs : Nat
  edenSecs : Nat
  fullDest : Bool
  epochAllocated : Nat
  cumulativeAllocated : Nat
  epochBudget : Nat
  deriving DecidableEq, Repr

inductive BoundedHeapEffect where
  | allocEden (secs : Nat)
  | promoteEdenToSurv (secs : Nat)
  | evacuateSurvToMature (survMoved matAdded : Nat)
  | advanceEpoch
  deriving DecidableEq, Repr

def boundedHeapInv (s : BoundedHeapState) : Prop :=
  s.matSecs + s.survSecs + s.edenSecs + survivorBacking s.survSecs s.fullDest ≤ s.capSecs ∧
    s.epochAllocated ≤ s.epochBudget

def boundedHeapBaseAuth (s : BoundedHeapState) (e : BoundedHeapEffect) : Prop :=
  match e with
  | .allocEden k =>
      k > 0 ∧
      s.matSecs + s.survSecs + (s.edenSecs + k) + survivorBacking s.survSecs s.fullDest ≤ s.capSecs ∧
      s.epochAllocated + k ≤ s.epochBudget
  | .promoteEdenToSurv k =>
      k > 0 ∧ k ≤ s.edenSecs ∧
      s.matSecs + (s.survSecs + k) + (s.edenSecs - k) +
        survivorBacking (s.survSecs + k) s.fullDest ≤ s.capSecs
  | .evacuateSurvToMature moved matAdded =>
      moved > 0 ∧ moved ≤ s.survSecs ∧
      matAdded ≤ survivorBacking moved s.fullDest
  | .advanceEpoch => True

def boundedHeapStep (s : BoundedHeapState) (e : BoundedHeapEffect) (s' : BoundedHeapState) : Prop :=
  match e with
  | .allocEden k =>
      s' = { s with
        edenSecs := s.edenSecs + k
        epochAllocated := s.epochAllocated + k
        cumulativeAllocated := s.cumulativeAllocated + k }
  | .promoteEdenToSurv k =>
      s' = { s with
        edenSecs := s.edenSecs - k
        survSecs := s.survSecs + k }
  | .evacuateSurvToMature moved matAdded =>
      s' = { s with
        survSecs := s.survSecs - moved
        matSecs := s.matSecs + matAdded }
  | .advanceEpoch =>
      s' = { s with
        epoch := s.epoch + 1
        epochAllocated := 0 }

private theorem survivorBacking_sub_le (surv moved : Nat) (fullDest : Bool) (hLe : moved ≤ surv) :
    survivorBacking (surv - moved) fullDest + survivorBacking moved fullDest =
      survivorBacking surv fullDest := by
  cases fullDest <;> simp [survivorBacking] <;> omega

@[instance_reducible] def boundedHeapProtocol : Protocol BoundedHeapState BoundedHeapEffect where
  inv := boundedHeapInv
  authorized := boundedHeapBaseAuth
  transition := boundedHeapStep
  step_sound := by
    intro s e s' hInv hAuth hStep
    unfold boundedHeapInv at hInv ⊢
    cases e with
    | allocEden k =>
        simp only [boundedHeapBaseAuth, boundedHeapStep] at hAuth hStep
        subst hStep
        exact ⟨hAuth.2.1, hAuth.2.2⟩
    | promoteEdenToSurv k =>
        simp only [boundedHeapBaseAuth, boundedHeapStep] at hAuth hStep
        subst hStep
        exact ⟨hAuth.2.2, hInv.2⟩
    | evacuateSurvToMature moved matAdded =>
        simp only [boundedHeapBaseAuth, boundedHeapStep] at hAuth hStep
        subst hStep
        have hBack := survivorBacking_sub_le s.survSecs moved s.fullDest hAuth.2.1
        dsimp only
        refine ⟨?_, hInv.2⟩
        omega
    | advanceEpoch =>
        simp only [boundedHeapStep] at hStep
        subst hStep
        exact ⟨hInv.1, Nat.zero_le _⟩

def boundedHeapConservationLaw : ConservationLaw BoundedHeapState where
  name := "bounded-heap-section-conservation"
  total := fun s =>
    let used := s.matSecs + s.survSecs + s.edenSecs + survivorBacking s.survSecs s.fullDest
    Int.ofNat (used + (s.capSecs - used))
  bound := fun s =>
    s.matSecs + s.survSecs + s.edenSecs + survivorBacking s.survSecs s.fullDest ≤ s.capSecs

def boundedHeapBaseSpec : BusinessSpec BoundedHeapState BoundedHeapEffect :=
  { name := "bounded-heap-budget-base"
    protocol := boundedHeapProtocol
    conservation := [boundedHeapConservationLaw] }

def survivorReserveSealedGuard : SealedGuard BoundedHeapState BoundedHeapEffect :=
  sealed_rule "survivor-evac-reserve-sealed" (s : BoundedHeapState) (e : BoundedHeapEffect)
    reason: "mutator allocation and promotion must preserve survivor evacuation backing"
    :- match e with
       | .allocEden k =>
           s.matSecs + s.survSecs + s.edenSecs + k ≤
             gcPolicyMutatorSectionCapFixed s.capSecs s.survSecs s.fullDest
       | .promoteEdenToSurv k =>
           s.matSecs + (s.survSecs + k) + (s.edenSecs - k) +
             survivorBacking (s.survSecs + k) s.fullDest ≤ s.capSecs
       | _ => True

def forbidReserveOvercommitGuard : SealedGuard BoundedHeapState BoundedHeapEffect :=
  forbid_rule "forbid-reserve-overcommit" (s : BoundedHeapState) (e : BoundedHeapEffect)
    reason: "forbid Eden allocation that consumes survivor evacuation reserve"
    :- match e with
       | .allocEden k =>
           s.capSecs < s.matSecs + s.survSecs + s.edenSecs + k +
             survivorBacking s.survSecs s.fullDest
       | _ => False

def reserveOvercommitThreat : ThreatGoal BoundedHeapState :=
  threat_query "bounded-heap-reserve-overcommit" (s : BoundedHeapState)
    severity: "critical"
    ?- decide (s.capSecs < s.matSecs + s.survSecs + s.edenSecs +
               survivorBacking s.survSecs s.fullDest)

def safeBoundedHeapSpec : BusinessSpec BoundedHeapState BoundedHeapEffect :=
  business_refine boundedHeapBaseSpec where
    sealed_guard: survivorReserveSealedGuard
    sealed_guard: forbidReserveOvercommitGuard
    threat:       reserveOvercommitThreat
    contract:     assumes: ["gc-section-cap-valid"]
                  guarantees: ["bounded-heap-reserve-conserved", "epoch-allocation-bounded"]

theorem safeBoundedHeapSpec_refines_base :
    BusinessRefines safeBoundedHeapSpec boundedHeapBaseSpec where
  inv_implies _ h := h
  auth_antitone _ _ h := h.1.1
  trans_antitone _ _ _ h := h
  threat_monotone _ h := by
    simp [boundedHeapBaseSpec, BusinessSpec.anyThreatActive] at h

theorem safeBoundedHeapSpec_trace_sound
    {s0 s1 : BoundedHeapState} {tr : List BoundedHeapEffect}
    (hInit : boundedHeapInv s0)
    (hTr : AuthorizedTrace safeBoundedHeapSpec.protocol.toEffectSystem s0 tr s1) :
    boundedHeapInv s1 :=
  safeBoundedHeapSpec.trace_sound hInit hTr

def boundedHeapEpochBudgetSpec (limit : Nat) : BusinessSpec BoundedHeapState BoundedHeapEffect :=
  applyBusinessMixin
    (withStrengthenedInv
      (fun s => s.epochBudget = limit)
      (fun s _ s' => s'.epochBudget = s.epochBudget)
      (fun _ _ _ hEq hStep => hStep.trans hEq))
    safeBoundedHeapSpec

theorem boundedHeap_windowBudgetLaw (limit : Nat) :
    WindowBudgetLaw (boundedHeapEpochBudgetSpec limit)
      (fun s => s.epoch)
      (fun s => Int.ofNat s.epochAllocated)
      (fun s => Int.ofNat s.cumulativeAllocated)
      (Int.ofNat limit) where
  limit_nonneg := Int.natCast_nonneg limit
  window_monotone := by
    intro s e s' _ _ hStep
    have hBase : boundedHeapStep s e s' := hStep.1
    cases e <;> simp [boundedHeapStep] at hBase <;> subst hBase <;> dsimp only <;> omega
  used_bounds := by
    intro s hInv
    have hB : s.epochAllocated ≤ s.epochBudget := hInv.1.2
    have hEq : s.epochBudget = limit := hInv.2
    rw [hEq] at hB
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr hB⟩
  same_window_delta := by
    intro s e s' _ _ hStep hSame
    have hBase : boundedHeapStep s e s' := hStep.1
    cases e <;> simp [boundedHeapStep] at hBase <;> subst hBase <;>
      dsimp only at hSame ⊢ <;> simp only [Int.ofNat_eq_natCast] <;> omega
  advance_window_delta := by
    intro s e s' _ _ hStep hLt
    have hBase : boundedHeapStep s e s' := hStep.1
    cases e <;> simp [boundedHeapStep] at hBase <;> subst hBase <;>
      dsimp only at hLt ⊢ <;> simp only [Int.ofNat_eq_natCast] <;> omega

theorem boundedHeap_epoch_nonIncreasingPotential (limit : Nat) :
    NonIncreasingPotential (boundedHeapEpochBudgetSpec limit)
      (fun s =>
        Int.ofNat s.cumulativeAllocated -
        ((s.epoch : Int) * Int.ofNat limit + Int.ofNat s.epochAllocated)) :=
  (boundedHeap_windowBudgetLaw limit).to_nonIncreasingPotential

def boundedHeapMonitor : RuntimeMonitor safeBoundedHeapSpec where
  decideAuth := fun s e =>
    match e with
    | .allocEden k =>
        decide (k > 0 ∧
                s.matSecs + s.survSecs + (s.edenSecs + k) +
                  survivorBacking s.survSecs s.fullDest ≤ s.capSecs ∧
                s.epochAllocated + k ≤ s.epochBudget ∧
                s.matSecs + s.survSecs + s.edenSecs + k ≤
                  gcPolicyMutatorSectionCapFixed s.capSecs s.survSecs s.fullDest)
    | .promoteEdenToSurv k =>
        decide (k > 0 ∧ k ≤ s.edenSecs ∧
                s.matSecs + (s.survSecs + k) + (s.edenSecs - k) +
                  survivorBacking (s.survSecs + k) s.fullDest ≤ s.capSecs)
    | .evacuateSurvToMature moved matAdded =>
        decide (moved > 0 ∧ moved ≤ s.survSecs ∧
                matAdded ≤ survivorBacking moved s.fullDest)
    | .advanceEpoch => true
  applyStep := fun s e =>
    match e with
    | .allocEden k =>
        some { s with
          edenSecs := s.edenSecs + k
          epochAllocated := s.epochAllocated + k
          cumulativeAllocated := s.cumulativeAllocated + k }
    | .promoteEdenToSurv k =>
        some { s with edenSecs := s.edenSecs - k, survSecs := s.survSecs + k }
    | .evacuateSurvToMature moved matAdded =>
        some { s with survSecs := s.survSecs - moved, matSecs := s.matSecs + matAdded }
    | .advanceEpoch =>
        some { s with epoch := s.epoch + 1, epochAllocated := 0 }
  sound_auth := by
    intro s e hDec
    cases e with
    | allocEden k =>
        have ⟨h1, h2, h3, h4⟩ := of_decide_eq_true hDec
        refine ⟨⟨⟨h1, h2, h3⟩, ?_⟩, h4⟩
        dsimp [forbidReserveOvercommitGuard]
        omega
    | promoteEdenToSurv k =>
        have ⟨h1, h2, h3⟩ := of_decide_eq_true hDec
        exact ⟨⟨⟨h1, h2, h3⟩, fun hf => False.elim hf⟩, h3⟩
    | evacuateSurvToMature moved matAdded =>
        have ⟨h1, h2, h3⟩ := of_decide_eq_true hDec
        exact ⟨⟨⟨h1, h2, h3⟩, fun hf => False.elim hf⟩, trivial⟩
    | advanceEpoch =>
        exact ⟨⟨trivial, fun hf => False.elim hf⟩, trivial⟩
  sound_step := by
    intro s e s' _ hStep
    cases e <;> simp at hStep ⊢ <;> exact hStep.symm

theorem boundedHeapMonitor_enforceTrace_preserves_inv
    (s0 : BoundedHeapState) (stream : List BoundedHeapEffect)
    (hInit : boundedHeapInv s0) :
    boundedHeapInv (boundedHeapMonitor.enforceTrace s0 stream).finalState :=
  boundedHeapMonitor.enforceTrace_preserves_inv s0 stream hInit

end Gambit.GenerationalGc.GcBudgetAndPolicyBusinessLogic
