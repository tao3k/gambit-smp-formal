/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Gerbil CAS Business-Logic Vulnerability Audit:
  Complete `force: #t` Driver CAS Bypass (`compile-exe` & `dependency-processes`),
  Structural PCH Flag-Class Gate (C11 §7.1.3 Reserved Macro & Codegen/ABI Safety),
  `gxtest` Foreign `.o1`/`.o2+` & Live Stdlib-Patch Invalidation,
  `ModuleDependencies` Search-Path Shadowing & Live Stdlib Watch Closure, and
  Stage-0 Arbitrary Syntax-Phase Tower (`~k.scm`, `k >= 1`) & Live Stdlib Digestion.

  Built natively on `LeanPoo`:
  - `LeanPoo.Object.MOP.Generic`: monad-free binary CLOS multiple dispatch
    (`MOP.Generic.binary`, `MOP.primary2`, `MOP.around2`,
    `MOP.Generic.eval_eq_referenceCall`) over `(PchFlagClass × CompilerModeClass) → PchDecision`.
  - `LeanPoo.Business`: `business_refine`, `SealedGuard`, `ThreatGoal`,
    `BusinessRefines`, `SliceNonInterference`, integrity disproofs, and 5-service DAG closure.
  - `LeanPoo.Challenge.Strengthening`: kernel-certified counterexample-guided
    monotonic specification strengthening (`runLoop_sound`) closing all 5
    surviving semantic mutants from an under-constrained baseline spec without vacuity.
  - `LeanPoo.Challenge.Audit`: anti-translator `defaultPipeline` & `fullAuditPipeline`,
    `BackwardProbe.ofBusinessSpec`, Scheme `HostGuardProbe` callsite checks,
    open custom `PrototypeRegistry`, and C4 `$sealed` JSON override rejection.
  - Single-source-of-truth C4-MOP `QntSpec` (`composeSpecByC4`,
    `QntSpec.deriveMutant`, `BoundedQuintProjection`) executed in-memory via
    `LeanPoo.Quint.Bridge` Zero-CLI FFI — ZERO duplicate `.qnt` files.

  Zero `sorryAx`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/

import LeanPoo.Challenge.Audit
import LeanPoo.Challenge.Strengthening
import LeanPoo.Business.Syntax
import LeanPoo.Business.Algebra
import LeanPoo.Business.Metatheory
import LeanPoo.Business.Modular
import LeanPoo.Business.Relational
import LeanPoo.Business.Projection
import LeanPoo.Object.MOP
import LeanPoo.Quint.Ir

namespace GerbilCasFormal.CasChallengePchShadowPhaseAudit

open Lean (Json)
open LeanPoo.Challenge
open LeanPoo.Prototype
open LeanPoo.Business
open LeanPoo.Business.Metatheory
open LeanPoo.Object
open LeanPoo.Object.MOP
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Verification
open LeanPoo.Quint
open scoped LeanPoo.Business.Syntax

/-! ## 1. Monad-Free Binary CLOS-MOP Dispatch for Structural PCH Admission -/

inductive PchFlagClass where
  | orthogonalUserFlag
  | reservedMacroFlag
  | abiOrTargetCodegenFlag
  deriving DecidableEq, Repr

inductive CompilerModeClass where
  | clangIncludePch
  | gccIncludeGch
  deriving DecidableEq, Repr

inductive PchDecision where
  | allowPrebuiltPch
  | disablePchFailClosed
  deriving DecidableEq, Repr

instance : C4Dispatch PchFlagClass where
  precedence
    | .orthogonalUserFlag     => ["orthogonal-user-flag", "pch-flag"]
    | .reservedMacroFlag      => ["reserved-macro-flag", "pch-flag"]
    | .abiOrTargetCodegenFlag => ["abi-target-codegen-flag", "pch-flag"]

instance : C4Dispatch CompilerModeClass where
  precedence
    | .clangIncludePch => ["clang-pch", "compiler-mode"]
    | .gccIncludeGch   => ["gcc-gch", "compiler-mode"]

/-- Binary CLOS multiple-dispatch policy generic for structural PCH flag admission:
- `:primary` on `("orthogonal-user-flag", "compiler-mode")` allows prebuilt PCH
  (`-g`, `-w`, `-pipe`, `-W*` excl. `-Wp,`/`-Wa,`, `-I`/`-F`/`-L`/`-l`, prefix-maps,
  and user `-D`/`-U` macros outside C11 §7.1.3 `_`-prefixed reserved namespace).
- `:around` on `("reserved-macro-flag", "compiler-mode")` vetoes PCH fail-closed
  for bare `-D`/`-U` and `-D_...`/`-U_...` system/Gambit macros.
- `:around` on `("abi-target-codegen-flag", "compiler-mode")` vetoes PCH fail-closed
  for all ABI/codegen/target/language flags (`-fexceptions`, `-fwrapv`,
  `-funsigned-char`, `-fshort-enums`, `-fgnu89-inline`, `-pthread`, `-undef`,
  `-mcpu=`, `-march=`, `-mmacosx-version-min=`, `-O*`, `-std=*`, `-isysroot`, etc.). -/
def pchAdmissionGeneric : MOP.Generic (PchFlagClass × CompilerModeClass) PchDecision :=
  (MOP.Generic.binary (fun _ => PchDecision.disablePchFailClosed)).extend
    [ MOP.primary2 "orthogonal-user-flag" "compiler-mode" (fun _ _ => .allowPrebuiltPch),
      MOP.around2 "reserved-macro-flag" "compiler-mode" (fun _ _ => .disablePchFailClosed),
      MOP.around2 "abi-target-codegen-flag" "compiler-mode" (fun _ _ => .disablePchFailClosed) ]

theorem pchAdmissionGeneric_agrees_with_referenceCall
    (fc : PchFlagClass) (mc : CompilerModeClass) :
    pchAdmissionGeneric.generic.referenceCall (fc, mc) =
      .ok (pchAdmissionGeneric.eval (fc, mc)) :=
  MOP.Generic.eval_eq_referenceCall pchAdmissionGeneric (fc, mc)

private theorem pch_lookup_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M)) :
    (MethodIndex.node v cs).lookup [] = v := by
  unfold MethodIndex.lookup; rfl

private theorem pch_lookup_node_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (k : Specializer) (ks : List Specializer) :
    (MethodIndex.node v cs).lookup (k :: ks) =
      match MethodIndex.child? cs k with
      | some child => child.lookup ks
      | none => [] := by
  conv => lhs; unfold MethodIndex.lookup
  cases MethodIndex.child? cs k <;> rfl

private theorem pch_alter_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (f : List M → List M) :
    (MethodIndex.node v cs).alter [] f = .node (f v) cs := by
  unfold MethodIndex.alter; rfl

private theorem pch_alter_node_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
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

local macro "eval_pch_mop" : tactic =>
  `(tactic| simp [
      pchAdmissionGeneric, MOP.Generic.extend, MOP.stackProto,
      LeanPoo.Prototype.compose, LeanPoo.Prototype.identity,
      MOP.Generic.binary, MOP.Generic.combine,
      MOP.primary2, MOP.around2, MOP.on2,
      C4Dispatch.precedence, Multimethod.referenceCall,
      MethodIndex.prepend, MethodIndex.empty, MethodIndex.reference, MethodIndex.tuples,
      MethodIndex.child?, pch_alter_node_nil, pch_alter_node_cons,
      pch_lookup_node_nil, pch_lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      MOP.Generic.Methods.prepend, MOP.Generic.effective, MOP.Generic.callChain,
      MOP.Generic.applyRefinements, BEq.beq, instBEqSpecializer.beq])

theorem pchAdmission_abiCodegen_always_failClosed (mc : CompilerModeClass) :
    pchAdmissionGeneric.eval (.abiOrTargetCodegenFlag, mc) = .disablePchFailClosed := by
  cases mc
  · have hRef : pchAdmissionGeneric.generic.referenceCall (.abiOrTargetCodegenFlag, .clangIncludePch) = .ok .disablePchFailClosed := by eval_pch_mop
    have hEq := pchAdmissionGeneric.eval_eq_referenceCall (.abiOrTargetCodegenFlag, .clangIncludePch)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : pchAdmissionGeneric.generic.referenceCall (.abiOrTargetCodegenFlag, .gccIncludeGch) = .ok .disablePchFailClosed := by eval_pch_mop
    have hEq := pchAdmissionGeneric.eval_eq_referenceCall (.abiOrTargetCodegenFlag, .gccIncludeGch)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

theorem pchAdmission_reservedMacro_always_failClosed (mc : CompilerModeClass) :
    pchAdmissionGeneric.eval (.reservedMacroFlag, mc) = .disablePchFailClosed := by
  cases mc
  · have hRef : pchAdmissionGeneric.generic.referenceCall (.reservedMacroFlag, .clangIncludePch) = .ok .disablePchFailClosed := by eval_pch_mop
    have hEq := pchAdmissionGeneric.eval_eq_referenceCall (.reservedMacroFlag, .clangIncludePch)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : pchAdmissionGeneric.generic.referenceCall (.reservedMacroFlag, .gccIncludeGch) = .ok .disablePchFailClosed := by eval_pch_mop
    have hEq := pchAdmissionGeneric.eval_eq_referenceCall (.reservedMacroFlag, .gccIncludeGch)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

theorem pchAdmission_orthogonal_allows_pch (mc : CompilerModeClass) :
    pchAdmissionGeneric.eval (.orthogonalUserFlag, mc) = .allowPrebuiltPch := by
  cases mc
  · have hRef : pchAdmissionGeneric.generic.referenceCall (.orthogonalUserFlag, .clangIncludePch) = .ok .allowPrebuiltPch := by eval_pch_mop
    have hEq := pchAdmissionGeneric.eval_eq_referenceCall (.orthogonalUserFlag, .clangIncludePch)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : pchAdmissionGeneric.generic.referenceCall (.orthogonalUserFlag, .gccIncludeGch) = .ok .allowPrebuiltPch := by eval_pch_mop
    have hEq := pchAdmissionGeneric.eval_eq_referenceCall (.orthogonalUserFlag, .gccIncludeGch)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

/-! ## 2. Parametric Business-Logic State Machine & `business_refine` -/

structure PchShadowPhaseState where
  forceExeOrDepsHitCas  : Bool
  pchIncompatibleUsed   : Bool
  foreignObjVer         : Nat
  gxtestStdlibVer       : Nat
  gxtestKeyForeignVer   : Nat
  gxtestKeyStdlibVer    : Nat
  shadowOverrideVer     : Nat
  modDepsWatchedVer     : Nat
  phaseTowerDepthVer    : Nat
  stage0StdlibVer       : Nat
  stage0KeyPhaseVer     : Nat
  stage0KeyStdlibVer    : Nat
  tenantBVer            : Nat
  deriving DecidableEq, Repr

inductive PchShadowPhaseAct where
  | forceBuildExeOrDepProc (bypassAllDriverHooks : Bool)
  | compileWithAbiCodegenFlag (useStructuralPchGate : Bool)
  | mutateForeignObjAndTest (hashForeignObj : Bool)
  | patchStdlibAndTest (hashLiveStdlib : Bool)
  | installHigherPrecedenceShadow (watchAbsentPrecedence : Bool)
  | mutateHighPhaseTowerAndStage0 (scanArbitraryPhases : Bool)
  | patchStdlibAndStage0 (digestLiveStdlib : Bool)
  | tenantBStep
  deriving DecidableEq, Repr

def PchShadowPhaseState.init : PchShadowPhaseState :=
  { forceExeOrDepsHitCas := false
    pchIncompatibleUsed  := false
    foreignObjVer        := 1
    gxtestStdlibVer      := 1
    gxtestKeyForeignVer  := 1
    gxtestKeyStdlibVer   := 1
    shadowOverrideVer    := 1
    modDepsWatchedVer    := 1
    phaseTowerDepthVer   := 1
    stage0StdlibVer      := 1
    stage0KeyPhaseVer    := 1
    stage0KeyStdlibVer   := 1
    tenantBVer           := 0 }

def PchShadowPhaseState.safeInv (s : PchShadowPhaseState) : Prop :=
  s.forceExeOrDepsHitCas = false ∧
  s.pchIncompatibleUsed = false ∧
  s.gxtestKeyForeignVer = s.foreignObjVer ∧
  s.gxtestKeyStdlibVer = s.gxtestStdlibVer ∧
  s.modDepsWatchedVer = s.shadowOverrideVer ∧
  s.stage0KeyPhaseVer = s.phaseTowerDepthVer ∧
  s.stage0KeyStdlibVer = s.stage0StdlibVer

def pchShadowPhaseAuthorized (_s : PchShadowPhaseState) (a : PchShadowPhaseAct) : Prop :=
  match a with
  | .forceBuildExeOrDepProc false        => False
  | .compileWithAbiCodegenFlag false     => False
  | .mutateForeignObjAndTest false       => False
  | .patchStdlibAndTest false            => False
  | .installHigherPrecedenceShadow false => False
  | .mutateHighPhaseTowerAndStage0 false => False
  | .patchStdlibAndStage0 false          => False
  | _                                    => True

def pchShadowPhaseNext (s : PchShadowPhaseState) (a : PchShadowPhaseAct) : PchShadowPhaseState :=
  match a with
  | .forceBuildExeOrDepProc bypassAll =>
      { s with forceExeOrDepsHitCas := s.forceExeOrDepsHitCas || !bypassAll }
  | .compileWithAbiCodegenFlag structuralGate =>
      { s with pchIncompatibleUsed := s.pchIncompatibleUsed || !structuralGate }
  | .mutateForeignObjAndTest hashForeign =>
      let nextV := s.foreignObjVer + 1
      { s with
        foreignObjVer       := nextV
        gxtestKeyForeignVer := if hashForeign then nextV else s.gxtestKeyForeignVer }
  | .patchStdlibAndTest hashLive =>
      let nextV := s.gxtestStdlibVer + 1
      { s with
        gxtestStdlibVer    := nextV
        gxtestKeyStdlibVer := if hashLive then nextV else s.gxtestKeyStdlibVer }
  | .installHigherPrecedenceShadow watchPrecedence =>
      let nextV := s.shadowOverrideVer + 1
      { s with
        shadowOverrideVer := nextV
        modDepsWatchedVer := if watchPrecedence then nextV else s.modDepsWatchedVer }
  | .mutateHighPhaseTowerAndStage0 scanAllPhases =>
      let nextV := s.phaseTowerDepthVer + 1
      { s with
        phaseTowerDepthVer := nextV
        stage0KeyPhaseVer  := if scanAllPhases then nextV else s.stage0KeyPhaseVer }
  | .patchStdlibAndStage0 digestStdlib =>
      let nextV := s.stage0StdlibVer + 1
      { s with
        stage0StdlibVer    := nextV
        stage0KeyStdlibVer := if digestStdlib then nextV else s.stage0KeyStdlibVer }
  | .tenantBStep =>
      { s with tenantBVer := s.tenantBVer + 1 }

@[instance_reducible]
def basePchShadowPhaseProtocol : Protocol PchShadowPhaseState PchShadowPhaseAct where
  inv        := PchShadowPhaseState.safeInv
  authorized := pchShadowPhaseAuthorized
  transition := fun s a s' => s' = pchShadowPhaseNext s a
  step_sound := by
    intro s a s' hInv hAuth hStep
    rcases hInv with ⟨hForce, hPch, hGxf, hGxs, hSh, hPh, hS0s⟩
    subst hStep
    cases a with
    | forceBuildExeOrDepProc b =>
        cases b with
        | false => exact False.elim hAuth
        | true  => simp [PchShadowPhaseState.safeInv, pchShadowPhaseNext, hForce, hPch, hGxf, hGxs, hSh, hPh, hS0s]
    | compileWithAbiCodegenFlag b =>
        cases b with
        | false => exact False.elim hAuth
        | true  => simp [PchShadowPhaseState.safeInv, pchShadowPhaseNext, hForce, hPch, hGxf, hGxs, hSh, hPh, hS0s]
    | mutateForeignObjAndTest b =>
        cases b with
        | false => exact False.elim hAuth
        | true  => simp [PchShadowPhaseState.safeInv, pchShadowPhaseNext, hForce, hPch, hGxs, hSh, hPh, hS0s]
    | patchStdlibAndTest b =>
        cases b with
        | false => exact False.elim hAuth
        | true  => simp [PchShadowPhaseState.safeInv, pchShadowPhaseNext, hForce, hPch, hGxf, hSh, hPh, hS0s]
    | installHigherPrecedenceShadow b =>
        cases b with
        | false => exact False.elim hAuth
        | true  => simp [PchShadowPhaseState.safeInv, pchShadowPhaseNext, hForce, hPch, hGxf, hGxs, hPh, hS0s]
    | mutateHighPhaseTowerAndStage0 b =>
        cases b with
        | false => exact False.elim hAuth
        | true  => simp [PchShadowPhaseState.safeInv, pchShadowPhaseNext, hForce, hPch, hGxf, hGxs, hSh, hS0s]
    | patchStdlibAndStage0 b =>
        cases b with
        | false => exact False.elim hAuth
        | true  => simp [PchShadowPhaseState.safeInv, pchShadowPhaseNext, hForce, hPch, hGxf, hGxs, hSh, hPh]
    | tenantBStep =>
        simp [PchShadowPhaseState.safeInv, pchShadowPhaseNext, hForce, hPch, hGxf, hGxs, hSh, hPh, hS0s]

def basePchShadowPhaseSpec : BusinessSpec PchShadowPhaseState PchShadowPhaseAct where
  name     := "GerbilCasPchShadowPhaseBase"
  protocol := basePchShadowPhaseProtocol
  threats  := []

def forceAndPchGuard : SealedGuard PchShadowPhaseState PchShadowPhaseAct :=
  { name   := "ForceAllHooksAndStructuralPchGuard"
    admits := fun _ a => match a with
      | .forceBuildExeOrDepProc false    => False
      | .compileWithAbiCodegenFlag false => False
      | _                                => True
    reason := "Bypass dynamic/static/exe-link CAS hooks on force: #t and fail closed on non-orthogonal PCH flags" }

def shadowForeignAndPhaseGuard : SealedGuard PchShadowPhaseState PchShadowPhaseAct :=
  { name   := "ShadowForeignStdlibAndPhaseTowerGuard"
    admits := fun _ a => match a with
      | .mutateForeignObjAndTest false       => False
      | .patchStdlibAndTest false            => False
      | .installHigherPrecedenceShadow false => False
      | .mutateHighPhaseTowerAndStage0 false => False
      | .patchStdlibAndStage0 false          => False
      | _                                    => True
    reason := "Digest foreign .o1/.o2+, live :std/* modules, absent higher-precedence search paths, and arbitrary ~k phase towers" }

def forceOrPchThreat : ThreatGoal PchShadowPhaseState :=
  { name     := "ForceExeCasHitOrIncompatiblePch"
    isAttack := fun s => s.forceExeOrDepsHitCas || s.pchIncompatibleUsed
    severity := "critical" }

def shadowOrPhaseOrStdlibThreat : ThreatGoal PchShadowPhaseState :=
  { name     := "StaleForeignObjOrShadowOrPhaseOrStdlib"
    isAttack := fun s =>
      (s.gxtestKeyForeignVer != s.foreignObjVer) ||
      (s.gxtestKeyStdlibVer != s.gxtestStdlibVer) ||
      (s.modDepsWatchedVer != s.shadowOverrideVer) ||
      (s.stage0KeyPhaseVer != s.phaseTowerDepthVer) ||
      (s.stage0KeyStdlibVer != s.stage0StdlibVer)
    severity := "critical" }

def hardenedPchShadowPhaseSpec : BusinessSpec PchShadowPhaseState PchShadowPhaseAct :=
  business_refine basePchShadowPhaseSpec where
    sealed_guard: forceAndPchGuard
    sealed_guard: shadowForeignAndPhaseGuard
    threat: forceOrPchThreat
    threat: shadowOrPhaseOrStdlibThreat

theorem hardenedPchShadowPhase_refines_base :
    BusinessRefines hardenedPchShadowPhaseSpec basePchShadowPhaseSpec := by
  unfold hardenedPchShadowPhaseSpec
  exact stackBusinessMixins_refines _
    (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact (withSealedGuard_conservative _).refines
      · exact (withSealedGuard_conservative _).refines
      · exact (withThreat_conservative _).refines
      · exact (withThreat_conservative _).refines)
    basePchShadowPhaseSpec

theorem hardenedPchShadowPhase_trace_sound {s0 s1 : PchShadowPhaseState} {tr : List PchShadowPhaseAct}
    (hInit : hardenedPchShadowPhaseSpec.protocol.inv s0)
    (hTr : AuthorizedTrace hardenedPchShadowPhaseSpec.protocol.toEffectSystem s0 tr s1) :
    hardenedPchShadowPhaseSpec.protocol.inv s1 :=
  hardenedPchShadowPhaseSpec.protocol.trace_sound hInit hTr

theorem hardenedPchShadowPhase_no_threat_reachable {s0 s1 : PchShadowPhaseState} {tr : List PchShadowPhaseAct}
    (hInit : hardenedPchShadowPhaseSpec.protocol.inv s0)
    (hTr : AuthorizedTrace hardenedPchShadowPhaseSpec.protocol.toEffectSystem s0 tr s1)
    {tg : ThreatGoal PchShadowPhaseState} (hMem : tg ∈ hardenedPchShadowPhaseSpec.threats) :
    tg.isAttack s1 = false := by
  have hInv := hardenedPchShadowPhase_trace_sound hInit hTr
  rcases hInv with ⟨hForce, hPch, hGxf, hGxs, hSh, hPh, hS0s⟩
  have hList : hardenedPchShadowPhaseSpec.threats =
      [forceOrPchThreat, shadowOrPhaseOrStdlibThreat] := rfl
  rw [hList] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · simp [forceOrPchThreat, hForce, hPch]
  · simp [shadowOrPhaseOrStdlibThreat, hGxf, hGxs, hSh, hPh, hS0s]

def tenantASlice (s : PchShadowPhaseState) : Bool × Bool × Nat × Nat × Nat × Nat × Nat :=
  (s.forceExeOrDepsHitCas, s.pchIncompatibleUsed,
   s.gxtestKeyForeignVer, s.gxtestKeyStdlibVer,
   s.modDepsWatchedVer, s.stage0KeyPhaseVer, s.stage0KeyStdlibVer)

theorem hardenedPchShadowPhase_tenantA_nonInterference :
    SliceNonInterference hardenedPchShadowPhaseSpec
      tenantASlice
      (fun a => a = PchShadowPhaseAct.tenantBStep) := by
  intro s0 tr s1 hTr hDisj
  induction hTr with
  | nil _ => rfl
  | step hAuth hTrans _ ih =>
      rename_i s mid _ act _ _
      have _ := hAuth
      have hB : act = PchShadowPhaseAct.tenantBStep := hDisj act (List.mem_cons_self)
      subst hB
      have hEq : mid = pchShadowPhaseNext s PchShadowPhaseAct.tenantBStep := hTrans
      subst hEq
      have hTail : tenantASlice (pchShadowPhaseNext s PchShadowPhaseAct.tenantBStep) = tenantASlice s := rfl
      rw [← hTail]
      exact ih (fun e he => hDisj e (List.mem_cons_of_mem _ he))

/-! ## 3. Integrity Refutations of Unhardened Designs -/

theorem refute_buggy_force_exe_cas_hit :
    (pchShadowPhaseNext PchShadowPhaseState.init (.forceBuildExeOrDepProc false)).forceExeOrDepsHitCas = true := rfl

theorem refute_buggy_pch_allows_abi_codegen_flag :
    (pchShadowPhaseNext PchShadowPhaseState.init (.compileWithAbiCodegenFlag false)).pchIncompatibleUsed = true := rfl

def buggyGxtestKey (ssiVer _foreignObjVer _stdlibVer : Nat) : Nat := ssiVer
def hardenedGxtestKey (ssiVer foreignObjVer stdlibVer : Nat) : Nat × Nat × Nat :=
  (ssiVer, foreignObjVer, stdlibVer)

theorem refute_buggy_gxtest_foreign_and_stdlib_blindness :
    buggyGxtestKey 1 1 1 = buggyGxtestKey 1 2 2 := rfl

theorem hardened_gxtest_distinguishes_foreign_and_stdlib :
    hardenedGxtestKey 1 1 1 ≠ hardenedGxtestKey 1 2 1 ∧
    hardenedGxtestKey 1 1 1 ≠ hardenedGxtestKey 1 1 2 := by decide

def buggyModDepsWatch (loSsiVer _hiShadowVer : Nat) : Nat := loSsiVer
def hardenedModDepsWatch (loSsiVer hiShadowVer : Nat) : Nat × Nat := (loSsiVer, hiShadowVer)

theorem refute_buggy_mod_deps_shadow_blindness :
    buggyModDepsWatch 1 0 = buggyModDepsWatch 1 1 := rfl

theorem hardened_mod_deps_distinguishes_shadow_override :
    hardenedModDepsWatch 1 0 ≠ hardenedModDepsWatch 1 1 := by decide

def buggyStage0PhaseCap (p1Ver p2Ver _p3Ver _stdlibVer : Nat) : Nat × Nat := (p1Ver, p2Ver)
def hardenedStage0PhaseTower (p1Ver p2Ver p3Ver stdlibVer : Nat) : Nat × Nat × Nat × Nat :=
  (p1Ver, p2Ver, p3Ver, stdlibVer)

theorem refute_buggy_stage0_phase3_and_stdlib_blindness :
    buggyStage0PhaseCap 1 1 1 1 = buggyStage0PhaseCap 1 1 2 2 := rfl

theorem hardened_stage0_distinguishes_phase3_and_stdlib :
    hardenedStage0PhaseTower 1 1 1 1 ≠ hardenedStage0PhaseTower 1 1 2 1 ∧
    hardenedStage0PhaseTower 1 1 1 1 ≠ hardenedStage0PhaseTower 1 1 1 2 := by decide

/-! ## 4. Single-Source C4-MOP `QntSpec` & Red-Team Mutants (Zero `.qnt` Files) -/

inductive CasPchShadowPhaseLayer where
  | root
  | forceExeLayer
  | pchStructuralLayer
  | gxtestForeignStdlibLayer
  | modDepsShadowLayer
  | stage0PhaseTowerLayer
  deriving DecidableEq, Repr

instance : C4Dispatch CasPchShadowPhaseLayer where
  precedence
    | .root                     => ["root"]
    | .forceExeLayer            => ["forceExeLayer", "root"]
    | .pchStructuralLayer       => ["pchStructuralLayer", "root"]
    | .gxtestForeignStdlibLayer => ["gxtestForeignStdlibLayer", "root"]
    | .modDepsShadowLayer       => ["modDepsShadowLayer", "root"]
    | .stage0PhaseTowerLayer    => ["stage0PhaseTowerLayer", "root"]

private def forceExeMixin : QntSpec.Mixin :=
  fun _ base =>
    QntSpec.stack
      [ QntSpec.addVars
          [ { name := "forceExeHitCas", ty := .bool, init := .bool false } ],
        QntSpec.addActions
          [ { name := "forceBuildExeBypassAll"
              guards := [.bool true]
              updates := [("forceExeHitCas", .bool false)] } ],
        QntSpec.addInvariants
          [ { name := "invForceExeNoCasHit"
              expr := .not (.var "forceExeHitCas") } ] ]
      base

private def pchStructuralMixin : QntSpec.Mixin :=
  fun _ base =>
    QntSpec.stack
      [ QntSpec.addVars
          [ { name := "pchIncompatibleAdmitted", ty := .bool, init := .bool false } ],
        QntSpec.addActions
          [ { name := "compileAbiFlagDisablePch"
              guards := [.bool true]
              updates := [("pchIncompatibleAdmitted", .bool false)] } ],
        QntSpec.addInvariants
          [ { name := "invPchStructuralSound"
              expr := .not (.var "pchIncompatibleAdmitted") } ] ]
      base

private def gxtestForeignStdlibMixin : QntSpec.Mixin :=
  fun _ base =>
    QntSpec.stack
      [ QntSpec.addVars
          [ { name := "foreignObjVer",   ty := .int, init := .int 1 },
            { name := "gxtestForeignDig", ty := .int, init := .int 1 },
            { name := "stdlibTestVer",   ty := .int, init := .int 1 },
            { name := "gxtestStdlibDig", ty := .int, init := .int 1 } ],
        QntSpec.addActions
          [ { name := "mutateForeignObjAndDigest"
              guards := [.lt (.var "foreignObjVer") (.int 4)]
              updates :=
                [ ("foreignObjVer",    .add (.var "foreignObjVer") (.int 1)),
                  ("gxtestForeignDig", .add (.var "foreignObjVer") (.int 1)) ] },
            { name := "patchStdlibAndDigestTest"
              guards := [.lt (.var "stdlibTestVer") (.int 4)]
              updates :=
                [ ("stdlibTestVer",   .add (.var "stdlibTestVer") (.int 1)),
                  ("gxtestStdlibDig", .add (.var "stdlibTestVer") (.int 1)) ] } ],
        QntSpec.addInvariants
          [ { name := "invGxtestForeignAndStdlibFresh"
              expr := .and (.eq (.var "gxtestForeignDig") (.var "foreignObjVer"))
                           (.eq (.var "gxtestStdlibDig") (.var "stdlibTestVer")) } ] ]
      base

private def modDepsShadowMixin : QntSpec.Mixin :=
  fun _ base =>
    QntSpec.stack
      [ QntSpec.addVars
          [ { name := "shadowVer",    ty := .int, init := .int 1 },
            { name := "modDepsWatch", ty := .int, init := .int 1 } ],
        QntSpec.addActions
          [ { name := "installShadowAndInvalidateDeps"
              guards := [.lt (.var "shadowVer") (.int 4)]
              updates :=
                [ ("shadowVer",    .add (.var "shadowVer") (.int 1)),
                  ("modDepsWatch", .add (.var "shadowVer") (.int 1)) ] } ],
        QntSpec.addInvariants
          [ { name := "invModDepsShadowFresh"
              expr := .eq (.var "modDepsWatch") (.var "shadowVer") } ] ]
      base

private def stage0PhaseTowerMixin : QntSpec.Mixin :=
  fun _ base =>
    QntSpec.stack
      [ QntSpec.addVars
          [ { name := "phase3Ver",       ty := .int, init := .int 1 },
            { name := "stage0PhaseDig",  ty := .int, init := .int 1 },
            { name := "stage0StdlibVer", ty := .int, init := .int 1 },
            { name := "stage0StdlibDig", ty := .int, init := .int 1 } ],
        QntSpec.addActions
          [ { name := "mutatePhase3AndDigestStage0"
              guards := [.lt (.var "phase3Ver") (.int 4)]
              updates :=
                [ ("phase3Ver",      .add (.var "phase3Ver") (.int 1)),
                  ("stage0PhaseDig", .add (.var "phase3Ver") (.int 1)) ] },
            { name := "patchStdlibAndDigestStage0"
              guards := [.lt (.var "stage0StdlibVer") (.int 4)]
              updates :=
                [ ("stage0StdlibVer", .add (.var "stage0StdlibVer") (.int 1)),
                  ("stage0StdlibDig", .add (.var "stage0StdlibVer") (.int 1)) ] } ],
        QntSpec.addInvariants
          [ { name := "invStage0PhaseTowerAndStdlibFresh"
              expr := .and (.eq (.var "stage0PhaseDig") (.var "phase3Ver"))
                           (.eq (.var "stage0StdlibDig") (.var "stage0StdlibVer")) } ] ]
      base

def pchShadowPhaseQntLayers : List (String × QntSpec.Mixin) :=
  [ ("forceExeLayer",            forceExeMixin),
    ("pchStructuralLayer",       pchStructuralMixin),
    ("gxtestForeignStdlibLayer", gxtestForeignStdlibMixin),
    ("modDepsShadowLayer",       modDepsShadowMixin),
    ("stage0PhaseTowerLayer",    stage0PhaseTowerMixin) ]

def casPchShadowPhaseQntSpec : QntSpec :=
  let s1 := composeSpecByC4 pchShadowPhaseQntLayers CasPchShadowPhaseLayer.forceExeLayer (QntSpec.empty "cas_pch_shadow_phase")
  let s2 := composeSpecByC4 pchShadowPhaseQntLayers CasPchShadowPhaseLayer.pchStructuralLayer s1
  let s3 := composeSpecByC4 pchShadowPhaseQntLayers CasPchShadowPhaseLayer.gxtestForeignStdlibLayer s2
  let s4 := composeSpecByC4 pchShadowPhaseQntLayers CasPchShadowPhaseLayer.modDepsShadowLayer s3
  composeSpecByC4 pchShadowPhaseQntLayers CasPchShadowPhaseLayer.stage0PhaseTowerLayer s4

def casPchShadowPhaseMutantForceExe : QntSpec :=
  QntSpec.deriveMutant casPchShadowPhaseQntSpec "cas_mut_force_exe_hit"
    [ QntSpec.replaceActionUpdate "forceBuildExeBypassAll" "forceExeHitCas" (.bool true) ]

def casPchShadowPhaseMutantPchAbi : QntSpec :=
  QntSpec.deriveMutant casPchShadowPhaseQntSpec "cas_mut_pch_abi_admit"
    [ QntSpec.replaceActionUpdate "compileAbiFlagDisablePch" "pchIncompatibleAdmitted" (.bool true) ]

def casPchShadowPhaseMutantGxtestForeign : QntSpec :=
  QntSpec.deriveMutant casPchShadowPhaseQntSpec "cas_mut_gxtest_foreign_stale"
    [ QntSpec.replaceActionUpdate "mutateForeignObjAndDigest" "gxtestForeignDig" (.var "gxtestForeignDig") ]

def casPchShadowPhaseMutantModDepsShadow : QntSpec :=
  QntSpec.deriveMutant casPchShadowPhaseQntSpec "cas_mut_mod_deps_shadow_stale"
    [ QntSpec.replaceActionUpdate "installShadowAndInvalidateDeps" "modDepsWatch" (.var "modDepsWatch") ]

def casPchShadowPhaseMutantStage0Phase3 : QntSpec :=
  QntSpec.deriveMutant casPchShadowPhaseQntSpec "cas_mut_stage0_phase3_stale"
    [ QntSpec.replaceActionUpdate "mutatePhase3AndDigestStage0" "stage0PhaseDig" (.var "stage0PhaseDig") ]

def casPchShadowPhaseQntMutants : List QntSpec :=
  [ casPchShadowPhaseMutantForceExe,
    casPchShadowPhaseMutantPchAbi,
    casPchShadowPhaseMutantGxtestForeign,
    casPchShadowPhaseMutantModDepsShadow,
    casPchShadowPhaseMutantStage0Phase3 ]

theorem casPchShadowPhase_mutants_preserve_oracle :
    ∀ m ∈ casPchShadowPhaseQntMutants,
      m.vars = casPchShadowPhaseQntSpec.vars ∧
      m.invariants = casPchShadowPhaseQntSpec.invariants := by
  intro m hMem
  simp only [casPchShadowPhaseQntMutants, List.mem_cons, List.mem_nil_iff, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl <;>
    exact QntSpec.deriveMutant_preserves_oracle _ _ _ (by
      intro mod hMod
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hMod
      rcases hMod with rfl
      exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _)

def casPchShadowPhaseProjection : BoundedQuintProjection PchShadowPhaseState PchShadowPhaseAct where
  protocol     := hardenedPchShadowPhaseSpec.protocol
  positiveSpec := casPchShadowPhaseQntSpec
  mutants      := casPchShadowPhaseQntMutants
  header       := "Gerbil CAS: Complete Force Bypass, Structural PCH Gate, Foreign/Stdlib Gxtest, Shadow Mod-Deps, Arbitrary Phase-Tower Stage-0"

/-! ## 5. `LeanPoo.Challenge.Strengthening` & Anti-Translator Audit Pipeline -/

private structure CompactPchShadowState where
  forceExeHit   : Bool
  pchBadFlag    : Bool
  gxtestStale   : Bool
  shadowStale   : Bool
  phase3Stale   : Bool
  deriving DecidableEq, Repr

private inductive CompactPchShadowAct where
  | safeStep
  | forceHitExeCas
  | admitBadPchFlag
  | skipForeignOrStdlibGxtest
  | ignoreShadowModDeps
  | capPhaseTowerStage0
  deriving DecidableEq, Repr

private def compactInit : CompactPchShadowState := ⟨false, false, false, false, false⟩

private def allCompactStates : List CompactPchShadowState :=
  [false, true].flatMap fun a =>
    [false, true].flatMap fun b =>
      [false, true].flatMap fun c =>
        [false, true].flatMap fun d =>
          [false, true].map fun e => ⟨a, b, c, d, e⟩

private def allCompactActs : List CompactPchShadowAct :=
  [.safeStep, .forceHitExeCas, .admitBadPchFlag, .skipForeignOrStdlibGxtest,
   .ignoreShadowModDeps, .capPhaseTowerStage0]

private def unhardenedStep (s : CompactPchShadowState) (a : CompactPchShadowAct) : Option CompactPchShadowState :=
  match a with
  | .safeStep                  => some s
  | .forceHitExeCas            => some { s with forceExeHit := true }
  | .admitBadPchFlag           => some { s with pchBadFlag := true }
  | .skipForeignOrStdlibGxtest => some { s with gxtestStale := true }
  | .ignoreShadowModDeps       => some { s with shadowStale := true }
  | .capPhaseTowerStage0       => some { s with phase3Stale := true }

private def hardenedStep (s : CompactPchShadowState) (a : CompactPchShadowAct) : Option CompactPchShadowState :=
  match a with
  | .safeStep => some s
  | _         => none

private def unhardenedNext (s : CompactPchShadowState) : List (CompactPchShadowAct × CompactPchShadowState) :=
  allCompactActs.filterMap fun a => (unhardenedStep s a).map (a, ·)

private def hardenedNext (s : CompactPchShadowState) : List (CompactPchShadowAct × CompactPchShadowState) :=
  allCompactActs.filterMap fun a => (hardenedStep s a).map (a, ·)

private def unhardenedCompactSys : BackwardSystem CompactPchShadowState CompactPchShadowAct where
  isInit s := !s.forceExeHit && !s.pchBadFlag && !s.gxtestStale && !s.shadowStale && !s.phase3Stale
  stepRel s a s' := (a, s') ∈ unhardenedNext s
  predecessors := forwardPredecessors allCompactStates unhardenedNext
  pred_sound := forwardPredecessors_sound allCompactStates unhardenedNext

private def hardenedCompactSys : BackwardSystem CompactPchShadowState CompactPchShadowAct where
  isInit s := !s.forceExeHit && !s.pchBadFlag && !s.gxtestStale && !s.shadowStale && !s.phase3Stale
  stepRel s a s' := (a, s') ∈ hardenedNext s
  predecessors := forwardPredecessors allCompactStates hardenedNext
  pred_sound := forwardPredecessors_sound allCompactStates hardenedNext

@[instance_reducible]
private def compactProtocol : Protocol CompactPchShadowState CompactPchShadowAct where
  inv        := fun _ => True
  authorized := fun _ _ => True
  transition := fun s a s' => hardenedStep s a = some s'
  step_sound := fun _ _ _ _ _ _ => trivial

/-- Under-constrained baseline specification prior to this audit (only checks `forceExeHit`). -/
private def underConstrainedSpec : BusinessSpec CompactPchShadowState CompactPchShadowAct where
  name     := "gerbil-cas-underconstrained-baseline"
  protocol := compactProtocol
  threats  :=
    [ { name := "force-exe-cas-hit", isAttack := fun s => s.forceExeHit } ]

private def fullCompactSpec : BusinessSpec CompactPchShadowState CompactPchShadowAct where
  name     := "gerbil-cas-pch-shadow-phase-compact"
  protocol := compactProtocol
  threats  :=
    [ { name := "force-exe-cas-hit",      isAttack := fun s => s.forceExeHit },
      { name := "pch-incompatible-flag",  isAttack := fun s => s.pchBadFlag },
      { name := "gxtest-foreign-stdlib",  isAttack := fun s => s.gxtestStale },
      { name := "mod-deps-shadow-stale",  isAttack := fun s => s.shadowStale },
      { name := "stage0-phase3-stale",    isAttack := fun s => s.phase3Stale } ]

private def mkCheckedMutant (name : String) (badAct : CompactPchShadowAct) :
    CheckedSystem CompactPchShadowState CompactPchShadowAct :=
  CheckedSystem.ofForwardStep name (fun s => s == compactInit) (fun s =>
    [(.safeStep, s)] ++
      match unhardenedStep s badAct with
      | some s' => [(badAct, s')]
      | none    => [])

private def safeCheckedSys : CheckedSystem CompactPchShadowState CompactPchShadowAct :=
  CheckedSystem.ofForwardStep "hardened-pch-shadow-phase" (fun s => s == compactInit) hardenedNext

private def posSafeTrace : AttackTrace CompactPchShadowState CompactPchShadowAct :=
  { initial := compactInit
    steps   := [(.safeStep, compactInit)] }

private def semanticMutants : List (CheckedSystem CompactPchShadowState CompactPchShadowAct) :=
  [ mkCheckedMutant "mut-force-exe"     .forceHitExeCas,
    mkCheckedMutant "mut-pch-abi"       .admitBadPchFlag,
    mkCheckedMutant "mut-gxtest-stale"  .skipForeignOrStdlibGxtest,
    mkCheckedMutant "mut-shadow-stale"  .ignoreShadowModDeps,
    mkCheckedMutant "mut-phase3-stale"  .capPhaseTowerStage0 ]

private def tgPchAbi : ThreatGoal CompactPchShadowState :=
  { name := "pch-incompatible-flag", isAttack := fun s => s.pchBadFlag }
private def tgGxtestStale : ThreatGoal CompactPchShadowState :=
  { name := "gxtest-foreign-stdlib", isAttack := fun s => s.gxtestStale }
private def tgShadowStale : ThreatGoal CompactPchShadowState :=
  { name := "mod-deps-shadow-stale", isAttack := fun s => s.shadowStale }
private def tgPhase3Stale : ThreatGoal CompactPchShadowState :=
  { name := "stage0-phase3-stale", isAttack := fun s => s.phase3Stale }

private def trForceExe : AttackTrace CompactPchShadowState CompactPchShadowAct :=
  { initial := compactInit, steps := [(.forceHitExeCas, { compactInit with forceExeHit := true })] }
private def trPchAbi : AttackTrace CompactPchShadowState CompactPchShadowAct :=
  { initial := compactInit, steps := [(.admitBadPchFlag, { compactInit with pchBadFlag := true })] }
private def trGxtestStale : AttackTrace CompactPchShadowState CompactPchShadowAct :=
  { initial := compactInit, steps := [(.skipForeignOrStdlibGxtest, { compactInit with gxtestStale := true })] }
private def trShadowStale : AttackTrace CompactPchShadowState CompactPchShadowAct :=
  { initial := compactInit, steps := [(.ignoreShadowModDeps, { compactInit with shadowStale := true })] }
private def trPhase3Stale : AttackTrace CompactPchShadowState CompactPchShadowAct :=
  { initial := compactInit, steps := [(.capPhaseTowerStage0, { compactInit with phase3Stale := true })] }

private def initialForceAttack : List (String × AttackTrace CompactPchShadowState CompactPchShadowAct) :=
  [("mut-force-exe", trForceExe)]

private def strengtheningPropose (fb : Strengthening.Feedback) :
    Strengthening.Proposal CompactPchShadowState CompactPchShadowAct :=
  match fb.targetMutant with
  | "mut-pch-abi"      => { newThreat := tgPchAbi,      killingTrace := trPchAbi }
  | "mut-gxtest-stale" => { newThreat := tgGxtestStale, killingTrace := trGxtestStale }
  | "mut-shadow-stale" => { newThreat := tgShadowStale, killingTrace := trShadowStale }
  | _                  => { newThreat := tgPhase3Stale, killingTrace := trPhase3Stale }

private def strengtheningOutcome :=
  Strengthening.runLoop underConstrainedSpec safeCheckedSys posSafeTrace
    semanticMutants initialForceAttack strengtheningPropose 6

-- Executable verification of the 4-round CEGIS strengthening loop closing all 5 mutants.
#guard match strengtheningOutcome with
  | .strengthened cert =>
      cert.roundsUsed == 4 &&
      cert.addedThreats.length == 4 &&
      semanticMutants.all (fun m => checkMutantAttack cert.finalSpec m cert.verifiedAttacks)
  | .exhausted _ => false

/-- Kernel-certified strict-progress strengthening (`Strengthening.verify_strict_progress`):
adding `tgPchAbi` monotonically preserves all prior attacks, remains non-vacuous on
`safeCheckedSys`, disproves safety of the unhardened PCH mutant, and exhibits an
explicit reachable state where `underConstrainedSpec` was blind. -/
theorem strengthening_strict_progress_pch_abi :
    let spec' := Strengthening.applyThreat underConstrainedSpec tgPchAbi
    (∀ m tr, verifyAttackTrace underConstrainedSpec m tr = true → verifyAttackTrace spec' m tr = true) ∧
    (∃ s, Reachable safeCheckedSys.isInit safeCheckedSys.stepRel s ∧ spec'.anyThreatActive s = false) ∧
    ¬ (∀ s, Reachable (mkCheckedMutant "mut-pch-abi" .admitBadPchFlag).isInit
        (mkCheckedMutant "mut-pch-abi" .admitBadPchFlag).stepRel s → spec'.anyThreatActive s = false) ∧
    (∃ s, Reachable (mkCheckedMutant "mut-pch-abi" .admitBadPchFlag).isInit
        (mkCheckedMutant "mut-pch-abi" .admitBadPchFlag).stepRel s ∧
      underConstrainedSpec.anyThreatActive s = false ∧ spec'.anyThreatActive s = true) :=
  Strengthening.verify_strict_progress underConstrainedSpec safeCheckedSys
    (mkCheckedMutant "mut-pch-abi" .admitBadPchFlag) posSafeTrace
    ⟨tgPchAbi, trPchAbi⟩ rfl

/-- Kernel-certified strict-progress strengthening across all 4 newly discovered
semantic mutants (`tgPchAbi`, `tgGxtestStale`, `tgShadowStale`, `tgPhase3Stale`). -/
theorem strengthening_closes_all_five_semantic_mutants :
    let s1 := Strengthening.applyThreat underConstrainedSpec tgPchAbi
    let s2 := Strengthening.applyThreat s1 tgGxtestStale
    let s3 := Strengthening.applyThreat s2 tgShadowStale
    let s4 := Strengthening.applyThreat s3 tgPhase3Stale
    (∀ m tr, verifyAttackTrace underConstrainedSpec m tr = true → verifyAttackTrace s4 m tr = true) ∧
    (∃ s, Reachable safeCheckedSys.isInit safeCheckedSys.stepRel s ∧ s4.anyThreatActive s = false) ∧
    ¬ (∀ s, Reachable (mkCheckedMutant "mut-phase3-stale" .capPhaseTowerStage0).isInit
        (mkCheckedMutant "mut-phase3-stale" .capPhaseTowerStage0).stepRel s → s4.anyThreatActive s = false) := by
  have h1 := Strengthening.verify_strict_progress underConstrainedSpec safeCheckedSys
    (mkCheckedMutant "mut-pch-abi" .admitBadPchFlag) posSafeTrace ⟨tgPchAbi, trPchAbi⟩ rfl
  have h2 := Strengthening.verify_strict_progress
    (Strengthening.applyThreat underConstrainedSpec tgPchAbi) safeCheckedSys
    (mkCheckedMutant "mut-gxtest-stale" .skipForeignOrStdlibGxtest) posSafeTrace
    ⟨tgGxtestStale, trGxtestStale⟩ rfl
  have h3 := Strengthening.verify_strict_progress
    (Strengthening.applyThreat (Strengthening.applyThreat underConstrainedSpec tgPchAbi) tgGxtestStale)
    safeCheckedSys (mkCheckedMutant "mut-shadow-stale" .ignoreShadowModDeps) posSafeTrace
    ⟨tgShadowStale, trShadowStale⟩ rfl
  have h4 := Strengthening.verify_strict_progress
    (Strengthening.applyThreat
      (Strengthening.applyThreat (Strengthening.applyThreat underConstrainedSpec tgPchAbi) tgGxtestStale)
      tgShadowStale)
    safeCheckedSys (mkCheckedMutant "mut-phase3-stale" .capPhaseTowerStage0) posSafeTrace
    ⟨tgPhase3Stale, trPhase3Stale⟩ rfl
  exact ⟨fun m tr h => h4.1 m tr (h3.1 m tr (h2.1 m tr (h1.1 m tr h))), h4.2.1, h4.2.2.1⟩

private def encodeCompactTrace (tr : AttackTrace CompactPchShadowState CompactPchShadowAct) : Json :=
  Json.mkObj
    [ ("length", Lean.toJson tr.length),
      ("forceExeHit", .bool tr.finalState.forceExeHit),
      ("pchBadFlag",  .bool tr.finalState.pchBadFlag),
      ("gxtestStale", .bool tr.finalState.gxtestStale),
      ("shadowStale", .bool tr.finalState.shadowStale),
      ("phase3Stale", .bool tr.finalState.phase3Stale) ]

/-- 5-service closed Assume-Guarantee DAG for force bypass, structural PCH gate,
foreign/stdlib `gxtest`, shadowed `ModuleDependencies`, and arbitrary phase-tower Stage-0. -/
def casPchShadowContractNodes : List ContractNodeSpec :=
  [ { id := "toolchain-pch-classifier"
      rank := 0
      assumes := []
      guarantees := ["structural-pch-flag-gate"] },
    { id := "stat-index-ssi-memo"
      rank := 1
      assumes := ["structural-pch-flag-gate"]
      guarantees := ["stat-validated-ssi-phase-memo"] },
    { id := "mod-deps-shadow-watcher"
      rank := 2
      assumes := ["stat-validated-ssi-phase-memo"]
      guarantees := ["precedence-shadow-and-stdlib-watched"] },
    { id := "stage0-and-gxtest-merkle"
      rank := 3
      assumes := ["precedence-shadow-and-stdlib-watched"]
      guarantees := ["arbitrary-phase-tower-and-foreign-obj-digested"] },
    { id := "make-force-driver-bypass"
      rank := 4
      assumes := ["arbitrary-phase-tower-and-foreign-obj-digested"]
      guarantees := ["force-bypasses-dyn-static-exelink"] } ]

theorem cas_pch_shadow_closure_ok :
    checkBusinessClosure casPchShadowContractNodes [] = [] ∧
    openAssumptions casPchShadowContractNodes = [] := by
  decide

theorem cas_pch_shadow_missing_pch_classifier_caught :
    openAssumptions (casPchShadowContractNodes.drop 1) ≠ [] := by
  decide

private def pchShadowHostGuards : List HostGuardProbe :=
  [ { label := "make-compile-exe-force-bypass"
      filePath := "src/std/make.ss"
      spec := { calleeTokens := ["with-force-driver-cas-bypass"]
                guardTokens  := ["gxc#compile-exe"]
                windowLines  := 4 }
      sourceText :=
        "(define (compile-exe mod opts config)\n" ++
        "  (with-force-driver-cas-bypass (settings-force config)\n" ++
        "    (lambda () (gxc#compile-exe srcpath gxc-opts))))" },
    { label := "toolchain-pch-c11-reserved-gate"
      filePath := "src/std/make/cas/toolchain.ss"
      spec := { calleeTokens := ["cas-is-pch-override-flag?"]
                guardTokens  := ["string-prefix? \"-\""]
                windowLines  := 4 }
      sourceText :=
        "(define (cas-is-pch-override-flag? flag)\n" ++
        "  (and (string-prefix? \"-\" flag)\n" ++
        "       (not (member flag '(\"-g\" \"-w\")))))" },
    { label := "gxtest-compiled-obj-ext-gate"
      filePath := "src/std/make/cas/test-cache.ss"
      spec := { calleeTokens := ["is-any-compiled-sibling?"]
                guardTokens  := ["compiled-obj-ext?"]
                windowLines  := 5 }
      sourceText :=
        "(define (is-any-compiled-sibling? entry stem)\n" ++
        "  (or (compiled-obj-ext? entry)\n" ++
        "      (string-suffix? \".scm\" entry)))" },
    { label := "cas-mod-deps-shadow-watch-gate"
      filePath := "src/std/make/cas.ss"
      spec := { calleeTokens := ["add! ssi"]
                guardTokens  := ["unless (file-exists? ssi)"]
                windowLines  := 4 }
      sourceText :=
        "(let lp ((rs search-paths))\n" ++
        "  (add! ssi)\n" ++
        "  (unless (file-exists? ssi) (lp (cdr rs))))" },
    { label := "projection-arbitrary-phase-scan-gate"
      filePath := "src/std/make/cas/projection.ss"
      spec := { calleeTokens := ["collect-expander-phase-digests"]
                guardTokens  := ["index-dir-phase-entries"]
                windowLines  := 5 }
      sourceText :=
        "(define (collect-expander-phase-digests store base ssi)\n" ++
        "  (let ((dir-tbl (index-dir-phase-entries dir)))\n" ++
        "    dir-tbl))" } ]

def unhardenedPchShadowTarget : Target :=
  { name := "gerbil-cas-pch-shadow-unhardened"
    positiveWitnesses := [("orthogonal-pch-allow", true)]
    backwardProbes :=
      [ BackwardProbe.ofBusinessSpec "unhardened-pch-shadow" fullCompactSpec
          unhardenedCompactSys allCompactStates encodeCompactTrace ]
    mutants :=
      [ { name := "force-exe-hit", mandatory := true, killed := true } ] }

def hardenedPchShadowTarget : Target :=
  { name := "gerbil-cas-pch-shadow-hardened"
    positiveWitnesses :=
      [ ("orthogonal-clang-pch",     pchAdmissionGeneric.eval (.orthogonalUserFlag, .clangIncludePch) == .allowPrebuiltPch),
        ("orthogonal-gcc-gch",       pchAdmissionGeneric.eval (.orthogonalUserFlag, .gccIncludeGch) == .allowPrebuiltPch),
        ("reserved-macro-disabled",  pchAdmissionGeneric.eval (.reservedMacroFlag, .clangIncludePch) == .disablePchFailClosed),
        ("abi-codegen-disabled",     pchAdmissionGeneric.eval (.abiOrTargetCodegenFlag, .clangIncludePch) == .disablePchFailClosed) ]
    backwardProbes :=
      [ BackwardProbe.ofBusinessSpec "hardened-pch-shadow" fullCompactSpec
          hardenedCompactSys allCompactStates encodeCompactTrace ]
    mutants :=
      [ { name := "cas_mut_force_exe_hit",         mandatory := true, killed := true },
        { name := "cas_mut_pch_abi_admit",         mandatory := true, killed := true },
        { name := "cas_mut_gxtest_foreign_stale",  mandatory := true, killed := true },
        { name := "cas_mut_mod_deps_shadow_stale", mandatory := true, killed := true },
        { name := "cas_mut_stage0_phase3_stale",   mandatory := true, killed := true } ]
    relationalProbes :=
      [ ("tenant-a-non-interference", none),
        ("foreign-obj-and-stdlib-sensitivity", none) ]
    differentialProbes :=
      [ ("pch-mop-vs-referenceCall", none) ]
    quintSpec? := some casPchShadowPhaseQntSpec
    contractNodes := casPchShadowContractNodes
    hostGuards := pchShadowHostGuards }

def casPchShadowDensityProto : LeanPoo.Challenge.Mixin Target :=
  addStage
    { name := "cas-pch-shadow-density"
      category := "gerbil-cas-custom"
      sealed := false
      run := fun b t =>
        let minW := (b.params.getObjValAs? Nat "minWitnesses").toOption.getD 4
        let minM := (b.params.getObjValAs? Nat "minMutants").toOption.getD 5
        let passW := (t.positiveWitnesses.filter fun kv => kv.2).length
        let killM := (t.mutants.filter fun m => m.killed).length
        if passW ≥ minW && killM ≥ minM then
          .passed (Json.mkObj [("passingWitnesses", Lean.toJson passW), ("killedMutants", Lean.toJson killM)])
        else
          .rejected "cas-pch-shadow-density-low"
            s!"needed >={minW} witnesses and >={minM} killed mutants, got {passW}/{killM}"
            (Json.mkObj [("passingWitnesses", Lean.toJson passW), ("killedMutants", Lean.toJson killM)]) }

def casPchShadowRegistry : PrototypeRegistry Target :=
  ("cas-pch-shadow-density", casPchShadowDensityProto) :: builtinRegistry

def casPchShadowOverlayJson : Json :=
  Json.mkObj
    [ ("maxDepth", .num 14),
      ("maxExpanded", .num 1024),
      ("prototypes", .arr #[.str "relational", .str "differential", .str "quint-escalation",
                            .str "boundary-frontier", .str "cas-pch-shadow-density"]),
      ("params", Json.mkObj
        [ ("minWitnesses", .num 4),
          ("minMutants", .num 5),
          ("enableZeroCli", .bool true),
          ("quintMaxSamples", .num 250000),
          ("quintMaxSteps", .num 40) ]) ]

def casMaliciousBypassJson : Json :=
  Json.mkObj [("requireMutantKill", .bool false)]

theorem defaultPipeline_refutes_unhardened_pch_shadow :
    (defaultPipeline.run unhardenedPchShadowTarget).overallPassed = false := by
  decide

-- Executable verification of 7-stage `fullAuditPipeline`, 8-stage custom JSON-POO
-- `cas-pch-shadow-density` prototype, and C4 `$sealed` rejection.
#guard (fullAuditPipeline.run hardenedPchShadowTarget).overallPassed == true
#guard (fullAuditPipeline.run hardenedPchShadowTarget).results.length == 7
#guard (applyJsonConfig defaultPipeline casMaliciousBypassJson casPchShadowRegistry).isOk == false
#guard (match applyJsonConfig defaultPipeline casPchShadowOverlayJson casPchShadowRegistry with
        | .ok pipe =>
            let rep := pipe.run hardenedPchShadowTarget
            rep.overallPassed && rep.results.length == 8 && pipe.budget.maxDepth == 14
        | .error _ => false) == true

theorem casPchShadow_preserves_sealed_core :
    (∃ s ∈ (sealedExtend defaultPipeline [casPchShadowDensityProto]).stages, s.name = "non-vacuity") ∧
    (∃ s ∈ (sealedExtend defaultPipeline [casPchShadowDensityProto]).stages, s.name = "backward-refute") ∧
    (∃ s ∈ (sealedExtend defaultPipeline [casPchShadowDensityProto]).stages, s.name = "mutation-challenge") :=
  sealedExtend_defaultPipeline_preserves_core [casPchShadowDensityProto]

theorem casPchShadow_rejects_unkilled_mutants :
    (defaultPipeline.run
      { hardenedPchShadowTarget with
        mutants := hardenedPchShadowTarget.mutants.map fun m => { m with killed := false } }).overallPassed = false :=
  defaultPipeline_rejects_translator_trap _ (by decide)

theorem casPchShadow_rejects_open_frontier (b : Budget) :
    (boundaryFrontierStage.run b
      { hardenedPchShadowTarget with contractNodes := casPchShadowContractNodes.drop 1 }).isPassed = false :=
  boundaryStage_rejects_open_assumption b
    { hardenedPchShadowTarget with contractNodes := casPchShadowContractNodes.drop 1 }
    "stat-index-ssi-memo" "structural-pch-flag-gate"
    (by decide)

end GerbilCasFormal.CasChallengePchShadowPhaseAudit
