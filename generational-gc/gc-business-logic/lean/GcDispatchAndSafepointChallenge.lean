import LeanPoo.Business.TieredDispatch
import LeanPoo.Business.SpinlockSafepoint
import LeanPoo.Business.Interface
import LeanPoo.Challenge.DispatchAndSafepoint
import LeanPoo.Quint.Spec
import LeanPoo.Quint.Emit

/-!
  # Gambit Tiered Compilation Dispatch, SMP `##startup-processor!`
  # Deferred-Safepoint Deadlock & Immix Line-Rounding Non-Arbitrage Audit

  Adopts `LeanPoo` `TieredDispatch`, `SpinlockSafepoint`,
  `DispatchAndSafepoint`, and `RoundingArbitrageLaw`:
  1. `gambitTieredCompilationDispatch : TieredDispatchPolicy`: models
     prioritized native/PCH/fallback compilation tiers across `(mode,
     nativeObj, ccMatches, track)` via Scheme-MOP `SimpleGeneric`
     (`firstSomeTierPolicy`), proving zero shadowing on dynamic `.o1` & CI
     `CC == cfg-cc` profiles and zero cost-monotonicity inversion, while
     automatically refuting drop-tier and cost-inflation MOP red-team mutants
     via Zero-CLI Rust `quint_evaluator` FFI.
  2. `gambitStartupProcessorSafepointBlock : DeferredSafepointBlock`: models
     compiler-lowered basic-block deferred `___CHECK_HEAP` safepoints in
     `##startup-processor!`, proving deadlock-freedom of the verified sequence
     (`unlock -> alloc -> callBoundary -> relock -> tailJump`) and
     constructively refuting BOTH the original pre-locked allocation bug AND
     the subtle deferred-safepoint-past-relock bug (`unlock -> alloc -> relock
     -> tailJump`) via `safepoint_under_lock_reaches_irreversible_deadlock`.
  3. `immixLineRoundingLaw` (`RoundingArbitrageLaw`): proves ceiling division
     by Gambit's Immix line granularity is super-additive under arbitrary splits
     (zero sub-line reservation undercount arbitrage).

  Zero hardcoded C/Scheme snippets or frozen benchmark numbers (`0 sorryAx`,
  `0 native_decide`, `0 Lean.ofReduceBool`).
-/

namespace Gambit.GenerationalGc.GcDispatchAndSafepointChallenge

open LeanPoo.Business
open LeanPoo.Challenge
open LeanPoo.Object.MOP
open LeanPoo.Quint

set_option genSizeOf false
set_option genInjectivity false

/-! ## 1. Native `.o1` & CAS Prioritized Tiered Dispatch (Scheme-MOP) -/

/-- Prioritized compilation tier dispatch policy covering Gambit
`gsc/_t-native` dynamic `.o1` / static `.o` native emission and Gerbil
`:std/make/cas` compilation tiers across `prod` and `dev` tracks. -/
def gambitTieredCompilationDispatch : TieredDispatchPolicy :=
  { name := "gc_tiered_dispatch_contracts"
    tiers :=
      [ { name := "direct_native_dyn"
          preferred := true
          cost := 15
          requiredAttrs := [("mode", "dyn"), ("nativeObj", "1"), ("ccMatches", "true")]
          forbiddenAttrs := [("ffi", "true"), ("pkgConfig", "true")] },
        { name := "direct_native_obj"
          preferred := true
          cost := 12
          requiredAttrs := [("mode", "obj"), ("nativeObj", "1"), ("ccMatches", "true")]
          forbiddenAttrs := [("ffi", "true"), ("pkgConfig", "true")] },
        { name := "pch_cached_dyn"
          preferred := true
          cost := 45
          requiredAttrs := [("mode", "dyn"), ("ccMatches", "true"), ("track", "prod")]
          forbiddenAttrs := [("ffi", "true"), ("pkgConfig", "true")] } ]
    fallbackTier := "direct_c_compile"
    fallbackCost := 100
    profiles :=
      [ { name := "dyn_native_prod"
          track := "prod"
          attrs := [("mode", "dyn"), ("nativeObj", "1"), ("ccMatches", "true"), ("track", "prod")]
          expectPreferred := true },
        { name := "dyn_native_dev"
          track := "dev"
          attrs := [("mode", "dyn"), ("nativeObj", "1"), ("ccMatches", "true"), ("track", "dev")]
          expectPreferred := true },
        { name := "obj_native_prod"
          track := "prod"
          attrs := [("mode", "obj"), ("nativeObj", "1"), ("ccMatches", "true"), ("track", "prod")]
          expectPreferred := true },
        { name := "dyn_ci_same_cc_prod"
          track := "prod"
          attrs := [("mode", "dyn"), ("nativeObj", "0"), ("ccMatches", "true"), ("track", "prod")]
          expectPreferred := true },
        { name := "dyn_custom_cc_override"
          track := "prod"
          attrs := [("mode", "dyn"), ("nativeObj", "1"), ("ccMatches", "false"), ("track", "prod")]
          expectPreferred := false },
        { name := "dyn_ffi_module"
          track := "prod"
          attrs := [("mode", "dyn"), ("nativeObj", "1"), ("ccMatches", "true"), ("ffi", "true")]
          expectPreferred := false } ]
    costOrderConstraints := [("dyn_native_dev", "dyn_native_prod")] }

def gambitTieredDispatchQntSpec : QntSpec :=
  gambitTieredCompilationDispatch.toQntSpec

def gambitTieredDispatchMutants : List QntSpec :=
  gambitTieredCompilationDispatch.deriveRedTeamMutants

/-- Single-source Quint artifact emitted directly from
`gambitTieredCompilationDispatch` with automatically derived MOP red-team
mutants (`dropTier`, `inflateTierCost`). -/
def gcTieredDispatchQntArtifact : QntArtifact :=
  { relPath := "generational-gc/gc-business-logic/quint/gc_tiered_dispatch_contracts.qnt"
    header := "// Auto-generated via LeanPoo.Business.TieredDispatch (Scheme-MOP TieredDispatchPolicy -> Quint AST)"
    positive := gambitTieredDispatchQntSpec
    mutants := gambitTieredDispatchMutants }

theorem gambitTieredDispatch_mop_refinement (p : DispatchProfile) :
    gambitTieredCompilationDispatch.evalMop p =
      gambitTieredCompilationDispatch.tiers.find? (·.admits p) :=
  gambitTieredCompilationDispatch.evalMop_eq_find? p

theorem gambitTieredDispatch_zero_shadowed :
    gambitTieredCompilationDispatch.shadowedProfiles = [] := rfl

theorem gambitTieredDispatch_zero_cost_violations :
    gambitTieredCompilationDispatch.costViolations = [] := rfl

theorem gambitTieredDispatch_all_expected_profiles_admitted :
    ∀ p ∈ gambitTieredCompilationDispatch.profiles,
      p.expectPreferred = true →
      ∃ t, gambitTieredCompilationDispatch.evalMop p = some t ∧ t.preferred = true :=
  (gambitTieredCompilationDispatch.shadowedProfiles_nil_iff).mp gambitTieredDispatch_zero_shadowed

/-- Dropping `direct_native_dyn` (the pre-fix `type='obj`-only backend state)
constructively shadows dynamic native profiles onto fallback tiers. -/
theorem gambitTieredDispatch_drop_dyn_native_shadows :
    !(TieredDispatchPolicy.stack [TieredDispatchPolicy.dropTier "direct_native_dyn"]
        gambitTieredCompilationDispatch).shadowedProfiles.isEmpty = true := rfl

/-- Dropping `pch_cached_dyn` (the pre-fix CI `CC` env blanket exclusion)
constructively shadows CI dynamic builds. -/
theorem gambitTieredDispatch_ci_cc_shadow_caught :
    !(TieredDispatchPolicy.stack [TieredDispatchPolicy.dropTier "pch_cached_dyn"]
        gambitTieredCompilationDispatch).shadowedProfiles.isEmpty = true := rfl

/-! ## 2. SMP `##startup-processor!` Deferred-Safepoint Deadlock Protocol -/

/-- Verified Gambit `##startup-processor!` basic-block sequence:
enters with `entryLockDepth = 1` (pre-locked by `setup_processor_scmobj_pstate`),
initializes non-allocating fields, releases the processor ticket lock,
allocates the floats f64vector, establishes `(##enable-interrupts!)` as a GVM
call boundary so deferred `___CHECK_HEAP` executes while unlocked, then
re-acquires the processor lock, stores `floats`, and tail-jumps into
`##thread-schedule-with-acquired-processor!`. -/
def gambitStartupProcessorSafepointBlock : DeferredSafepointBlock :=
  { name := "smp_startup_safepoint_contracts"
    entryLockDepth := 1
    ops :=
      [ .nonAllocWork,
        .releaseSpinlock,
        .heapAlloc,
        .callBoundary,
        .acquireSpinlock,
        .nonAllocWork,
        .tailJump ]
    peerSpinsNonPreemptable := true }

def gambitStartupSafepointQntSpec : QntSpec :=
  gambitStartupProcessorSafepointBlock.toQntSpec

def gambitStartupSafepointMutants : List QntSpec :=
  gambitStartupProcessorSafepointBlock.deriveDeadlockMutants

/-- Single-source Quint artifact emitted directly from
`gambitStartupProcessorSafepointBlock` with both automatically derived MOP
deadlock mutants (`defer_past_relock`, `missing_unlock`). -/
def smpStartupSafepointQntArtifact : QntArtifact :=
  { relPath := "generational-gc/gc-business-logic/quint/smp_startup_safepoint_contracts.qnt"
    header := "// Auto-generated via LeanPoo.Business.SpinlockSafepoint (Scheme-MOP DeferredSafepointBlock -> Quint AST)"
    positive := gambitStartupSafepointQntSpec
    mutants := gambitStartupSafepointMutants }

theorem gambitStartupProcessor_safepoint_safe :
    gambitStartupProcessorSafepointBlock.isSafepointSafe = true := rfl

/-- Refutes the pre-fix Gambit bug (`macro-processor-init!` allocating while
holding the pre-acquired processor lock). -/
theorem gambitStartupProcessor_missing_unlock_refuted :
    (DeferredSafepointBlock.stack [DeferredSafepointBlock.dropReleases]
      gambitStartupProcessorSafepointBlock).isSafepointSafe = false := rfl

/-- Refutes the subtle compiler-deferral trap (`unlock -> alloc -> relock ->
tailJump` where GVM defers `___CHECK_HEAP` past `___PRIMITIVELOCK`). -/
theorem gambitStartupProcessor_deferred_past_relock_refuted :
    (DeferredSafepointBlock.stack [DeferredSafepointBlock.dropCallBoundaries]
      gambitStartupProcessorSafepointBlock).isSafepointSafe = false := rfl

/-- Any safepoint firing while `lockDepth = 1` reaches an irreversible
2-processor circular-wait deadlock with a non-preemptable peer spinner. -/
theorem gambitStartupProcessor_held_lock_deadlock_irreversible :
    let s0 : SpinlockBarrierState :=
      { holderLockDepth := 1, holderAtBarrier := false,
        peerSpinningOnLock := false, peerInterruptsDisabled := false, peerAtBarrier := false }
    let sDead := [BarrierActorStep.peerStartSpinNonPreemptable,
                  BarrierActorStep.holderEnterBarrier].foldl stepBarrier s0
    sDead.deadlocked = true ∧
      ∀ tail : List BarrierActorStep, (tail.foldl stepBarrier sDead).deadlocked = true :=
  safepoint_under_lock_reaches_irreversible_deadlock 1 (by omega)

/-! ## 3. Immix Line-Ceiling Rounding Non-Arbitrage (`RoundingArbitrageLaw`) -/

/-- Ceiling line reservation for an allocation of `bytes` under `lineBytes > 0`. -/
def immixCeilingLines (lineBytes bytes : Nat) : Nat :=
  if lineBytes == 0 then 0 else (bytes + lineBytes - 1) / lineBytes

/-- `LeanPoo.Business.RoundingArbitrageLaw` forbidding sub-line reservation
undercounts (`lines(split) < lines(atomic)`) under allocation splitting. -/
def immixLineRoundingLaw : RoundingArbitrageLaw Nat Unit :=
  { name := "immix_line_ceiling_no_undercount"
    valueMetric := fun lines => Int.ofNat lines
    preferHigher := false }

/-- **Universal Immix Ceiling-Rounding Super-Additivity**: splitting any byte
allocation `a + b` into two smaller allocations can NEVER reserve strictly
fewer Immix lines than reserving `a + b` atomically. -/
theorem immixCeilingLines_split_no_arbitrage (lineBytes a b : Nat) (hPos : lineBytes > 0) :
    immixCeilingLines lineBytes (a + b) ≤
      immixCeilingLines lineBytes a + immixCeilingLines lineBytes b := by
  unfold immixCeilingLines
  have hNe : (lineBytes == 0) = false := beq_false_of_ne (by omega)
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  have ha := Nat.div_add_mod (a + lineBytes - 1) lineBytes
  have hb := Nat.div_add_mod (b + lineBytes - 1) lineBytes
  have hma := Nat.mod_lt (a + lineBytes - 1) hPos
  have hmb := Nat.mod_lt (b + lineBytes - 1) hPos
  have hSum : a + b + lineBytes - 1 <
      lineBytes * ((a + lineBytes - 1) / lineBytes + (b + lineBytes - 1) / lineBytes + 1) := by
    have : lineBytes * ((a + lineBytes - 1) / lineBytes + (b + lineBytes - 1) / lineBytes + 1)
         = lineBytes * ((a + lineBytes - 1) / lineBytes) + lineBytes * ((b + lineBytes - 1) / lineBytes) + lineBytes := by
      simp [Nat.mul_add, Nat.add_assoc]
    omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hPos).mpr (by rw [Nat.mul_comm]; exact hSum))

/-- Zero-exploit certification under `LeanPoo.Business.RoundingArbitrageLaw`:
no binary allocation split `(a, b)` can ever trigger an undercount exploit. -/
theorem immixLineRoundingLaw_no_split_exploit (lineBytes a b : Nat) (hPos : lineBytes > 0) :
    immixLineRoundingLaw.isExploit
      (immixCeilingLines lineBytes (a + b))
      (immixCeilingLines lineBytes a + immixCeilingLines lineBytes b) = false := by
  unfold RoundingArbitrageLaw.isExploit immixLineRoundingLaw
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
  intro hLt
  have hNatLt : immixCeilingLines lineBytes a + immixCeilingLines lineBytes b <
      immixCeilingLines lineBytes (a + b) := Int.ofNat_lt.mp hLt
  have hLe := immixCeilingLines_split_no_arbitrage lineBytes a b hPos
  omega

end Gambit.GenerationalGc.GcDispatchAndSafepointChallenge
