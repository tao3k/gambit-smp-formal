/-
  SPDX-FileCopyrightText: 2026 tao3k team and Contributors
  SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later

  Gerbil CAS Business-Logic Vulnerability Audit:
  1. Stage-0 Exact Projection Pruning & Commit Hygiene (retired `.ssxi`/`.ssxi.ss`
     unlinked, zero phantom paths in `cas-projection.sexp`, no stale `.ssxi.ss`
     absorption in `cas-stage0-commit!`).
  2. Native Static & Dynamic `meta-cc` Header-Include Tracking (`eff-ffi?`
     re-evaluated after `cas-extract-c-meta-info`, plus 2-level resolution in
     `cas-compile-static-module-cached!`).
  3. Linker `-Xlinker` Forwarding, Cycle-Guarded `@responsefile` Expansion, and
     Auxiliary Input Digestion (`--version-script=`, `-exported_symbols_list`,
     `-filelist`, `--library-path=`, `--library=`).
  4. Structural Dead-PID Staging Reaper (`.<tag>.<dead-pid>.*` covering `.dynpc`
     without a hardcoded tag allowlist) & Two-Level FFI `leaf:` Transitive GC
     Pinning under Live Cross-Process OS Leases.

  Built natively on `LeanPoo`:
  - `LeanPoo.Object.MOP.Generic`: monad-free binary CLOS multiple dispatch
    (`MOP.Generic.binary`, `MOP.primary2`, `MOP.around2`,
    `MOP.Generic.eval_eq_referenceCall`) over
    `(LinkerTokenClass × LinkDigestMode) → LinkDigestAction`.
  - `LeanPoo.Business`: `business_refine`, `SealedGuard`, `ThreatGoal`,
    `BusinessRefines`, `SliceNonInterference`, integrity disproofs, and 5-service DAG closure.
  - `LeanPoo.Challenge.Strengthening`: kernel-certified counterexample-guided
    monotonic specification strengthening (`verify_strict_progress`, `runLoop`)
    closing all 5 semantic mutants without vacuity.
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

namespace GerbilCasFormal.CasChallengeProjectionLinkerFfiGcAudit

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

/-! ## 1. Monad-Free Binary CLOS-MOP Dispatch for Linker Input Digestion -/

inductive LinkerTokenClass where
  | standardLibFlag
  | xLinkerForwarded
  | responseFileToken
  | auxScriptOrFilelist
  deriving DecidableEq, Repr

inductive LinkDigestMode where
  | executableLink
  | dynamicModuleLink
  deriving DecidableEq, Repr

inductive LinkDigestAction where
  | resolveSearchPathLib
  | unwrapForwardAndDigest
  | expandResponseCycleGuarded
  | digestAuxAndListedObjects
  deriving DecidableEq, Repr

instance : C4Dispatch LinkerTokenClass where
  precedence
    | .standardLibFlag     => ["standard-lib-flag", "linker-token"]
    | .xLinkerForwarded    => ["xlinker-forwarded", "linker-token"]
    | .responseFileToken   => ["response-file-token", "linker-token"]
    | .auxScriptOrFilelist => ["aux-script-filelist", "linker-token"]

instance : C4Dispatch LinkDigestMode where
  precedence
    | .executableLink    => ["exe-link", "link-mode"]
    | .dynamicModuleLink => ["dyn-link", "link-mode"]

/-- Binary CLOS multiple-dispatch policy generic for external linker input digestion:
- `:primary` on `("standard-lib-flag", "link-mode")` resolves `-L`/`-l`/`--library-path=`/`--library=`.
- `:around` on `("xlinker-forwarded", "link-mode")` unwraps `-Xlinker <tok>` before search/lib matching.
- `:around` on `("response-file-token", "link-mode")` digests `@rsp` itself and cycle-guarded inner tokens.
- `:around` on `("aux-script-filelist", "link-mode")` digests `--version-script`, `-exported_symbols_list`,
  linker scripts `-T`/`--script`, and `-filelist` plus every listed object file. -/
def linkerDigestGeneric : MOP.Generic (LinkerTokenClass × LinkDigestMode) LinkDigestAction :=
  (MOP.Generic.binary (fun _ => LinkDigestAction.resolveSearchPathLib)).extend
    [ MOP.primary2 "standard-lib-flag" "link-mode" (fun _ _ => .resolveSearchPathLib),
      MOP.around2 "xlinker-forwarded" "link-mode" (fun _ _ => .unwrapForwardAndDigest),
      MOP.around2 "response-file-token" "link-mode" (fun _ _ => .expandResponseCycleGuarded),
      MOP.around2 "aux-script-filelist" "link-mode" (fun _ _ => .digestAuxAndListedObjects) ]

theorem linkerDigestGeneric_agrees_with_referenceCall
    (tc : LinkerTokenClass) (lm : LinkDigestMode) :
    linkerDigestGeneric.generic.referenceCall (tc, lm) =
      .ok (linkerDigestGeneric.eval (tc, lm)) :=
  MOP.Generic.eval_eq_referenceCall linkerDigestGeneric (tc, lm)

private theorem ld_lookup_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M)) :
    (MethodIndex.node v cs).lookup [] = v := by
  unfold MethodIndex.lookup; rfl

private theorem ld_lookup_node_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (k : Specializer) (ks : List Specializer) :
    (MethodIndex.node v cs).lookup (k :: ks) =
      match MethodIndex.child? cs k with
      | some child => child.lookup ks
      | none => [] := by
  conv => lhs; unfold MethodIndex.lookup
  cases MethodIndex.child? cs k <;> rfl

private theorem ld_alter_node_nil {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
    (f : List M → List M) :
    (MethodIndex.node v cs).alter [] f = .node (f v) cs := by
  unfold MethodIndex.alter; rfl

private theorem ld_alter_node_cons {M : Type} (v : List M) (cs : List (Specializer × MethodIndex M))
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

local macro "eval_linker_mop" : tactic =>
  `(tactic| simp [
      linkerDigestGeneric, MOP.Generic.extend, MOP.stackProto,
      LeanPoo.Prototype.compose, LeanPoo.Prototype.identity,
      MOP.Generic.binary, MOP.Generic.combine,
      MOP.primary2, MOP.around2, MOP.on2,
      C4Dispatch.precedence, Multimethod.referenceCall,
      MethodIndex.prepend, MethodIndex.empty, MethodIndex.reference, MethodIndex.tuples,
      MethodIndex.child?, ld_alter_node_nil, ld_alter_node_cons,
      ld_lookup_node_nil, ld_lookup_node_cons,
      MethodCandidate.selected, MethodCandidate.applies, MethodCandidate.method,
      MOP.Generic.Methods.prepend, MOP.Generic.effective, MOP.Generic.callChain,
      MOP.Generic.applyRefinements, BEq.beq, instBEqSpecializer.beq])

theorem linkerDigest_xLinker_unwraps (lm : LinkDigestMode) :
    linkerDigestGeneric.eval (.xLinkerForwarded, lm) = .unwrapForwardAndDigest := by
  cases lm
  · have hRef : linkerDigestGeneric.generic.referenceCall (.xLinkerForwarded, .executableLink) = .ok .unwrapForwardAndDigest := by eval_linker_mop
    have hEq := linkerDigestGeneric.eval_eq_referenceCall (.xLinkerForwarded, .executableLink)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : linkerDigestGeneric.generic.referenceCall (.xLinkerForwarded, .dynamicModuleLink) = .ok .unwrapForwardAndDigest := by eval_linker_mop
    have hEq := linkerDigestGeneric.eval_eq_referenceCall (.xLinkerForwarded, .dynamicModuleLink)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

theorem linkerDigest_responseFile_expands (lm : LinkDigestMode) :
    linkerDigestGeneric.eval (.responseFileToken, lm) = .expandResponseCycleGuarded := by
  cases lm
  · have hRef : linkerDigestGeneric.generic.referenceCall (.responseFileToken, .executableLink) = .ok .expandResponseCycleGuarded := by eval_linker_mop
    have hEq := linkerDigestGeneric.eval_eq_referenceCall (.responseFileToken, .executableLink)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : linkerDigestGeneric.generic.referenceCall (.responseFileToken, .dynamicModuleLink) = .ok .expandResponseCycleGuarded := by eval_linker_mop
    have hEq := linkerDigestGeneric.eval_eq_referenceCall (.responseFileToken, .dynamicModuleLink)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

theorem linkerDigest_auxScript_digests (lm : LinkDigestMode) :
    linkerDigestGeneric.eval (.auxScriptOrFilelist, lm) = .digestAuxAndListedObjects := by
  cases lm
  · have hRef : linkerDigestGeneric.generic.referenceCall (.auxScriptOrFilelist, .executableLink) = .ok .digestAuxAndListedObjects := by eval_linker_mop
    have hEq := linkerDigestGeneric.eval_eq_referenceCall (.auxScriptOrFilelist, .executableLink)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : linkerDigestGeneric.generic.referenceCall (.auxScriptOrFilelist, .dynamicModuleLink) = .ok .digestAuxAndListedObjects := by eval_linker_mop
    have hEq := linkerDigestGeneric.eval_eq_referenceCall (.auxScriptOrFilelist, .dynamicModuleLink)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

theorem linkerDigest_standardLib_resolves (lm : LinkDigestMode) :
    linkerDigestGeneric.eval (.standardLibFlag, lm) = .resolveSearchPathLib := by
  cases lm
  · have hRef : linkerDigestGeneric.generic.referenceCall (.standardLibFlag, .executableLink) = .ok .resolveSearchPathLib := by eval_linker_mop
    have hEq := linkerDigestGeneric.eval_eq_referenceCall (.standardLibFlag, .executableLink)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm
  · have hRef : linkerDigestGeneric.generic.referenceCall (.standardLibFlag, .dynamicModuleLink) = .ok .resolveSearchPathLib := by eval_linker_mop
    have hEq := linkerDigestGeneric.eval_eq_referenceCall (.standardLibFlag, .dynamicModuleLink)
    rw [hRef] at hEq; exact (Except.ok.inj hEq).symm

/-! ## 2. Parametric Business-Logic Refinement, Non-Interference & Threat Goals -/

structure ProjectionLinkerFfiGcState where
  staleSsxiPresent  : Bool
  phantomLedgerRow  : Bool
  metaCcHdrVer      : Nat
  nativeKeyHdrVer   : Nat
  linkerAuxVer      : Nat
  exeKeyAuxVer      : Nat
  deadTmpLeaked     : Bool
  ffiBasePinned     : Bool
  ffiLeafPresent    : Bool
  ffiBlobPresent    : Bool
  peerWorkspaceVer  : Nat
  deriving DecidableEq, Repr

def ProjectionLinkerFfiGcState.init : ProjectionLinkerFfiGcState :=
  { staleSsxiPresent := false
    phantomLedgerRow := false
    metaCcHdrVer     := 1
    nativeKeyHdrVer  := 1
    linkerAuxVer     := 1
    exeKeyAuxVer     := 1
    deadTmpLeaked    := false
    ffiBasePinned    := true
    ffiLeafPresent   := true
    ffiBlobPresent   := true
    peerWorkspaceVer := 1 }

def ProjectionLinkerFfiGcState.safeInv (s : ProjectionLinkerFfiGcState) : Prop :=
  s.staleSsxiPresent = false ∧
  s.phantomLedgerRow = false ∧
  s.nativeKeyHdrVer = s.metaCcHdrVer ∧
  s.exeKeyAuxVer = s.linkerAuxVer ∧
  s.deadTmpLeaked = false ∧
  (s.ffiBasePinned = true → s.ffiLeafPresent = true ∧ s.ffiBlobPresent = true)

inductive ProjectionLinkerFfiGcAct where
  | stage0SwitchOptOff (exactPrune : Bool)
  | mutateMetaCcHeader (recheckEffFfi : Bool)
  | mutateXLinkerRspAux (expandAndDigest : Bool)
  | reapDeadPidStaging (structuralTag : Bool)
  | gcWithPinnedFfiBase (pinLeafClosure : Bool)
  | peerWorkspaceStep
  deriving DecidableEq, Repr

def plfgAuthorized (_ : ProjectionLinkerFfiGcState) : ProjectionLinkerFfiGcAct → Prop
  | .stage0SwitchOptOff b  => b = true
  | .mutateMetaCcHeader b  => b = true
  | .mutateXLinkerRspAux b => b = true
  | .reapDeadPidStaging b  => b = true
  | .gcWithPinnedFfiBase b => b = true
  | .peerWorkspaceStep     => True

def plfgNext (s : ProjectionLinkerFfiGcState) :
    ProjectionLinkerFfiGcAct → ProjectionLinkerFfiGcState
  | .stage0SwitchOptOff exactPrune =>
      { s with
        staleSsxiPresent := s.staleSsxiPresent || !exactPrune
        phantomLedgerRow := s.phantomLedgerRow || !exactPrune }
  | .mutateMetaCcHeader recheckEffFfi =>
      let nextV := s.metaCcHdrVer + 1
      { s with
        metaCcHdrVer    := nextV
        nativeKeyHdrVer := if recheckEffFfi then nextV else s.nativeKeyHdrVer }
  | .mutateXLinkerRspAux expandAndDigest =>
      let nextV := s.linkerAuxVer + 1
      { s with
        linkerAuxVer := nextV
        exeKeyAuxVer := if expandAndDigest then nextV else s.exeKeyAuxVer }
  | .reapDeadPidStaging structuralTag =>
      { s with deadTmpLeaked := s.deadTmpLeaked || !structuralTag }
  | .gcWithPinnedFfiBase pinLeafClosure =>
      if s.ffiBasePinned && !pinLeafClosure then
        { s with ffiLeafPresent := false, ffiBlobPresent := false }
      else s
  | .peerWorkspaceStep =>
      { s with peerWorkspaceVer := s.peerWorkspaceVer + 1 }

@[instance_reducible]
def baseProjectionLinkerProtocol : Protocol ProjectionLinkerFfiGcState ProjectionLinkerFfiGcAct where
  inv        := ProjectionLinkerFfiGcState.safeInv
  authorized := plfgAuthorized
  transition := fun s a s' => s' = plfgNext s a
  step_sound := by
    intro s a s' hInv hAuth hStep
    rcases hInv with ⟨hSsxi, hPhant, hHdr, hAux, hTmp, hLeaf⟩
    subst hStep
    cases a with
    | stage0SwitchOptOff b =>
        cases b with
        | false => exact False.elim (by cases hAuth)
        | true  =>
            simp [ProjectionLinkerFfiGcState.safeInv, plfgNext, hSsxi, hPhant, hHdr, hAux, hTmp]
            exact hLeaf
    | mutateMetaCcHeader b =>
        cases b with
        | false => exact False.elim (by cases hAuth)
        | true  =>
            simp [ProjectionLinkerFfiGcState.safeInv, plfgNext, hSsxi, hPhant, hAux, hTmp]
            exact hLeaf
    | mutateXLinkerRspAux b =>
        cases b with
        | false => exact False.elim (by cases hAuth)
        | true  =>
            simp [ProjectionLinkerFfiGcState.safeInv, plfgNext, hSsxi, hPhant, hHdr, hTmp]
            exact hLeaf
    | reapDeadPidStaging b =>
        cases b with
        | false => exact False.elim (by cases hAuth)
        | true  =>
            simp [ProjectionLinkerFfiGcState.safeInv, plfgNext, hSsxi, hPhant, hHdr, hAux, hTmp]
            exact hLeaf
    | gcWithPinnedFfiBase b =>
        cases b with
        | false => exact False.elim (by cases hAuth)
        | true  =>
            simp [ProjectionLinkerFfiGcState.safeInv, plfgNext, hSsxi, hPhant, hHdr, hAux, hTmp]
            exact hLeaf
    | peerWorkspaceStep =>
        simp [ProjectionLinkerFfiGcState.safeInv, plfgNext, hSsxi, hPhant, hHdr, hAux, hTmp]
        exact hLeaf

def baseProjectionLinkerSpec : BusinessSpec ProjectionLinkerFfiGcState ProjectionLinkerFfiGcAct where
  name     := "GerbilCasProjectionLinkerFfiGcBase"
  protocol := baseProjectionLinkerProtocol
  threats  := []

def projectionAndMetaCcGuard : SealedGuard ProjectionLinkerFfiGcState ProjectionLinkerFfiGcAct :=
  { name   := "ExactProjectionAndMetaCcHeaderGuard"
    admits := fun _ a => match a with
      | .stage0SwitchOptOff false => False
      | .mutateMetaCcHeader false => False
      | _                         => True
    reason := "Prune retired .ssxi/.ssxi.ss without phantom ledger rows and track meta-cc -I/-include headers via 2-level FFI manifests" }

def linkerReaperAndFfiGcGuard : SealedGuard ProjectionLinkerFfiGcState ProjectionLinkerFfiGcAct :=
  { name   := "XLinkerRspAuxReaperAndFfiLeafGcGuard"
    admits := fun _ a => match a with
      | .mutateXLinkerRspAux false => False
      | .reapDeadPidStaging false  => False
      | .gcWithPinnedFfiBase false => False
      | _                          => True
    reason := "Unwrap -Xlinker/@rsp/aux linker inputs, structurally reap dead-PID staging entries, and transitively pin FFI leaf manifests under live base leases" }

def projectionOrMetaCcThreat : ThreatGoal ProjectionLinkerFfiGcState :=
  { name     := "StaleSsxiOrPhantomLedgerOrMetaCcHeaderBlind"
    isAttack := fun s =>
      s.staleSsxiPresent || s.phantomLedgerRow || (s.nativeKeyHdrVer != s.metaCcHdrVer)
    severity := "critical" }

def linkerOrReaperOrFfiGcThreat : ThreatGoal ProjectionLinkerFfiGcState :=
  { name     := "LinkerAuxBlindOrDynpcLeakOrFfiLeafEvicted"
    isAttack := fun s =>
      (s.exeKeyAuxVer != s.linkerAuxVer) ||
      s.deadTmpLeaked ||
      (s.ffiBasePinned && (!s.ffiLeafPresent || !s.ffiBlobPresent))
    severity := "critical" }

def hardenedProjectionLinkerSpec : BusinessSpec ProjectionLinkerFfiGcState ProjectionLinkerFfiGcAct :=
  business_refine baseProjectionLinkerSpec where
    sealed_guard: projectionAndMetaCcGuard
    sealed_guard: linkerReaperAndFfiGcGuard
    threat: projectionOrMetaCcThreat
    threat: linkerOrReaperOrFfiGcThreat

theorem hardenedProjectionLinkerFfiGc_refines_base :
    BusinessRefines hardenedProjectionLinkerSpec baseProjectionLinkerSpec := by
  unfold hardenedProjectionLinkerSpec
  exact stackBusinessMixins_refines _
    (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact (withSealedGuard_conservative _).refines
      · exact (withSealedGuard_conservative _).refines
      · exact (withThreat_conservative _).refines
      · exact (withThreat_conservative _).refines)
    baseProjectionLinkerSpec

theorem hardenedProjectionLinkerFfiGc_trace_sound
    {s0 s1 : ProjectionLinkerFfiGcState} {tr : List ProjectionLinkerFfiGcAct}
    (hInit : hardenedProjectionLinkerSpec.protocol.inv s0)
    (hTr : AuthorizedTrace hardenedProjectionLinkerSpec.protocol.toEffectSystem s0 tr s1) :
    hardenedProjectionLinkerSpec.protocol.inv s1 :=
  hardenedProjectionLinkerSpec.protocol.trace_sound hInit hTr

theorem hardenedProjectionLinkerFfiGc_no_threat_reachable
    {s0 s1 : ProjectionLinkerFfiGcState} {tr : List ProjectionLinkerFfiGcAct}
    (hInit : hardenedProjectionLinkerSpec.protocol.inv s0)
    (hTr : AuthorizedTrace hardenedProjectionLinkerSpec.protocol.toEffectSystem s0 tr s1)
    {tg : ThreatGoal ProjectionLinkerFfiGcState} (hMem : tg ∈ hardenedProjectionLinkerSpec.threats) :
    tg.isAttack s1 = false := by
  have hInv := hardenedProjectionLinkerFfiGc_trace_sound hInit hTr
  rcases hInv with ⟨hSsxi, hPhant, hHdr, hAux, hTmp, hLeaf⟩
  have hList : hardenedProjectionLinkerSpec.threats =
      [projectionOrMetaCcThreat, linkerOrReaperOrFfiGcThreat] := rfl
  rw [hList] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · simp [projectionOrMetaCcThreat, hSsxi, hPhant, hHdr]
  · cases hPin : s1.ffiBasePinned with
    | false => simp [linkerOrReaperOrFfiGcThreat, hAux, hTmp, hPin]
    | true  =>
        have ⟨hL, hB⟩ := hLeaf hPin
        simp [linkerOrReaperOrFfiGcThreat, hAux, hTmp, hPin, hL, hB]

def tenantASlice (s : ProjectionLinkerFfiGcState) :
    Bool × Bool × Nat × Nat × Bool × Bool × Bool :=
  (s.staleSsxiPresent, s.phantomLedgerRow,
   s.nativeKeyHdrVer, s.exeKeyAuxVer,
   s.deadTmpLeaked, s.ffiLeafPresent, s.ffiBlobPresent)

theorem hardenedProjectionLinkerFfiGc_peerWorkspace_nonInterference :
    SliceNonInterference hardenedProjectionLinkerSpec
      tenantASlice
      (fun a => a = ProjectionLinkerFfiGcAct.peerWorkspaceStep) := by
  intro s0 tr s1 hTr hDisj
  induction hTr with
  | nil _ => rfl
  | step hAuth hTrans _ ih =>
      rename_i s mid _ act _ _
      have _ := hAuth
      have hB : act = ProjectionLinkerFfiGcAct.peerWorkspaceStep := hDisj act (List.mem_cons_self)
      subst hB
      have hEq : mid = plfgNext s ProjectionLinkerFfiGcAct.peerWorkspaceStep := hTrans
      subst hEq
      have hTail : tenantASlice (plfgNext s ProjectionLinkerFfiGcAct.peerWorkspaceStep) = tenantASlice s := rfl
      rw [← hTail]
      exact ih (fun e he => hDisj e (List.mem_cons_of_mem _ he))

/-! ## 3. Direct Integrity Disproofs of All 4 Production Bugs -/

theorem refute_buggy_stage0_retains_stale_ssxi :
    (plfgNext ProjectionLinkerFfiGcState.init (.stage0SwitchOptOff false)).staleSsxiPresent = true ∧
    (plfgNext ProjectionLinkerFfiGcState.init (.stage0SwitchOptOff true)).staleSsxiPresent = false := by
  decide

theorem refute_buggy_static_meta_cc_header_blindness :
    let sBad := plfgNext ProjectionLinkerFfiGcState.init (.mutateMetaCcHeader false)
    let sOk  := plfgNext ProjectionLinkerFfiGcState.init (.mutateMetaCcHeader true)
    sBad.nativeKeyHdrVer ≠ sBad.metaCcHdrVer ∧ sOk.nativeKeyHdrVer = sOk.metaCcHdrVer := by
  decide

theorem refute_buggy_xlinker_rsp_aux_blindness :
    let sBad := plfgNext ProjectionLinkerFfiGcState.init (.mutateXLinkerRspAux false)
    let sOk  := plfgNext ProjectionLinkerFfiGcState.init (.mutateXLinkerRspAux true)
    sBad.exeKeyAuxVer ≠ sBad.linkerAuxVer ∧ sOk.exeKeyAuxVer = sOk.linkerAuxVer := by
  decide

theorem refute_buggy_dynpc_leak_and_ffi_leaf_eviction :
    (plfgNext ProjectionLinkerFfiGcState.init (.reapDeadPidStaging false)).deadTmpLeaked = true ∧
    (plfgNext ProjectionLinkerFfiGcState.init (.reapDeadPidStaging true)).deadTmpLeaked = false ∧
    (plfgNext ProjectionLinkerFfiGcState.init (.gcWithPinnedFfiBase false)).ffiLeafPresent = false ∧
    (plfgNext ProjectionLinkerFfiGcState.init (.gcWithPinnedFfiBase true)).ffiLeafPresent = true := by
  decide

/-! ## 4. Single-Source C4-MOP `QntSpec` & 5 Red-Team Mutants (Zero `.qnt` Files) -/

inductive CasProjectionLinkerLayer where
  | root
  | stage0ExactProjLayer
  | metaCcHeaderLayer
  | xlinkerRspAuxLayer
  | tmpReaperLayer
  | ffiLeafGcPinLayer
  deriving DecidableEq, Repr

instance : C4Dispatch CasProjectionLinkerLayer where
  precedence
    | .root                 => ["root"]
    | .stage0ExactProjLayer => ["stage0ExactProjLayer", "root"]
    | .metaCcHeaderLayer    => ["metaCcHeaderLayer", "root"]
    | .xlinkerRspAuxLayer   => ["xlinkerRspAuxLayer", "root"]
    | .tmpReaperLayer       => ["tmpReaperLayer", "root"]
    | .ffiLeafGcPinLayer    => ["ffiLeafGcPinLayer", "root"]

private def stage0ExactProjMixin : QntSpec.Mixin :=
  fun _ base =>
    QntSpec.stack
      [ QntSpec.addVars
          [ { name := "staleSsxiPersists", ty := .bool, init := .bool false } ],
        QntSpec.addActions
          [ { name := "switchOptOffExactPrune"
              guards := [.bool true]
              updates := [("staleSsxiPersists", .bool false)] } ],
        QntSpec.addInvariants
          [ { name := "invStage0ExactProjClean"
              expr := .not (.var "staleSsxiPersists") } ] ]
      base

private def metaCcHeaderMixin : QntSpec.Mixin :=
  fun _ base =>
    QntSpec.stack
      [ QntSpec.addVars
          [ { name := "metaCcHdrVer",  ty := .int, init := .int 1 },
            { name := "staticKeyHdr",  ty := .int, init := .int 1 } ],
        QntSpec.addActions
          [ { name := "editMetaCcHeaderAndRehash"
              guards := [.lt (.var "metaCcHdrVer") (.int 4)]
              updates :=
                [ ("metaCcHdrVer", .add (.var "metaCcHdrVer") (.int 1)),
                  ("staticKeyHdr", .add (.var "metaCcHdrVer") (.int 1)) ] } ],
        QntSpec.addInvariants
          [ { name := "invMetaCcHeaderFresh"
              expr := .eq (.var "staticKeyHdr") (.var "metaCcHdrVer") } ] ]
      base

private def xlinkerRspAuxMixin : QntSpec.Mixin :=
  fun _ base =>
    QntSpec.stack
      [ QntSpec.addVars
          [ { name := "linkerAuxVer", ty := .int, init := .int 1 },
            { name := "exeKeyAuxDig", ty := .int, init := .int 1 } ],
        QntSpec.addActions
          [ { name := "editXLinkerRspAuxAndRehash"
              guards := [.lt (.var "linkerAuxVer") (.int 4)]
              updates :=
                [ ("linkerAuxVer", .add (.var "linkerAuxVer") (.int 1)),
                  ("exeKeyAuxDig", .add (.var "linkerAuxVer") (.int 1)) ] } ],
        QntSpec.addInvariants
          [ { name := "invLinkerAuxFresh"
              expr := .eq (.var "exeKeyAuxDig") (.var "linkerAuxVer") } ] ]
      base

private def tmpReaperMixin : QntSpec.Mixin :=
  fun _ base =>
    QntSpec.stack
      [ QntSpec.addVars
          [ { name := "deadDynpcLeaked", ty := .bool, init := .bool false } ],
        QntSpec.addActions
          [ { name := "reapDeadDynpcStaging"
              guards := [.bool true]
              updates := [("deadDynpcLeaked", .bool false)] } ],
        QntSpec.addInvariants
          [ { name := "invDeadTmpReaped"
              expr := .not (.var "deadDynpcLeaked") } ] ]
      base

private def ffiLeafGcPinMixin : QntSpec.Mixin :=
  fun _ base =>
    QntSpec.stack
      [ QntSpec.addVars
          [ { name := "ffiBaseLeased",  ty := .bool, init := .bool true },
            { name := "ffiLeafEvicted", ty := .bool, init := .bool false } ],
        QntSpec.addActions
          [ { name := "gcSweepWithLiveFfiBaseLease"
              guards := [.var "ffiBaseLeased"]
              updates := [("ffiLeafEvicted", .bool false)] } ],
        QntSpec.addInvariants
          [ { name := "invFfiLeafProtectedByBaseLease"
              expr := .not (.and (.var "ffiBaseLeased") (.var "ffiLeafEvicted")) } ] ]
      base

def projectionLinkerQntLayers : List (String × QntSpec.Mixin) :=
  [ ("stage0ExactProjLayer", stage0ExactProjMixin),
    ("metaCcHeaderLayer",    metaCcHeaderMixin),
    ("xlinkerRspAuxLayer",   xlinkerRspAuxMixin),
    ("tmpReaperLayer",       tmpReaperMixin),
    ("ffiLeafGcPinLayer",    ffiLeafGcPinMixin) ]

def casProjectionLinkerFfiGcQntSpec : QntSpec :=
  let s1 := composeSpecByC4 projectionLinkerQntLayers CasProjectionLinkerLayer.stage0ExactProjLayer
              (QntSpec.empty "cas_projection_linker_ffi_gc")
  let s2 := composeSpecByC4 projectionLinkerQntLayers CasProjectionLinkerLayer.metaCcHeaderLayer s1
  let s3 := composeSpecByC4 projectionLinkerQntLayers CasProjectionLinkerLayer.xlinkerRspAuxLayer s2
  let s4 := composeSpecByC4 projectionLinkerQntLayers CasProjectionLinkerLayer.tmpReaperLayer s3
  composeSpecByC4 projectionLinkerQntLayers CasProjectionLinkerLayer.ffiLeafGcPinLayer s4

def casMutStaleSsxiPersist : QntSpec :=
  QntSpec.deriveMutant casProjectionLinkerFfiGcQntSpec "cas_mut_stale_ssxi_persist"
    [ QntSpec.replaceActionUpdate "switchOptOffExactPrune" "staleSsxiPersists" (.bool true) ]

def casMutMetaCcHeaderStale : QntSpec :=
  QntSpec.deriveMutant casProjectionLinkerFfiGcQntSpec "cas_mut_meta_cc_header_stale"
    [ QntSpec.replaceActionUpdate "editMetaCcHeaderAndRehash" "staticKeyHdr" (.var "staticKeyHdr") ]

def casMutXLinkerRspBlind : QntSpec :=
  QntSpec.deriveMutant casProjectionLinkerFfiGcQntSpec "cas_mut_xlinker_rsp_blind"
    [ QntSpec.replaceActionUpdate "editXLinkerRspAuxAndRehash" "exeKeyAuxDig" (.var "exeKeyAuxDig") ]

def casMutDynpcTmpLeak : QntSpec :=
  QntSpec.deriveMutant casProjectionLinkerFfiGcQntSpec "cas_mut_dynpc_tmp_leak"
    [ QntSpec.replaceActionUpdate "reapDeadDynpcStaging" "deadDynpcLeaked" (.bool true) ]

def casMutFfiLeafGcEvict : QntSpec :=
  QntSpec.deriveMutant casProjectionLinkerFfiGcQntSpec "cas_mut_ffi_leaf_gc_evict"
    [ QntSpec.replaceActionUpdate "gcSweepWithLiveFfiBaseLease" "ffiLeafEvicted" (.bool true) ]

def casProjectionLinkerFfiGcQntMutants : List QntSpec :=
  [ casMutStaleSsxiPersist,
    casMutMetaCcHeaderStale,
    casMutXLinkerRspBlind,
    casMutDynpcTmpLeak,
    casMutFfiLeafGcEvict ]

theorem casProjectionLinkerFfiGc_mutants_preserve_oracle :
    ∀ m ∈ casProjectionLinkerFfiGcQntMutants,
      m.vars = casProjectionLinkerFfiGcQntSpec.vars ∧
      m.invariants = casProjectionLinkerFfiGcQntSpec.invariants := by
  intro m hMem
  simp only [casProjectionLinkerFfiGcQntMutants, List.mem_cons, List.mem_nil_iff, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl <;>
    exact QntSpec.deriveMutant_preserves_oracle _ _ _ (by
      intro mod hMod
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hMod
      rcases hMod with rfl
      exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _)

def casProjectionLinkerFfiGcProjection :
    BoundedQuintProjection ProjectionLinkerFfiGcState ProjectionLinkerFfiGcAct where
  protocol     := hardenedProjectionLinkerSpec.protocol
  positiveSpec := casProjectionLinkerFfiGcQntSpec
  mutants      := casProjectionLinkerFfiGcQntMutants
  header       := "Gerbil CAS: Exact Stage-0 Projection Pruning, Meta-CC Header Tracking, XLinker/Response/Aux Digestion, Structural Tmp Reaper, Two-Level FFI Leaf GC Pinning"

/-! ## 5. `LeanPoo.Challenge.Strengthening` & Anti-Translator Audit Pipeline -/

private structure CompactPlfgState where
  staleSsxi   : Bool
  metaCcStale : Bool
  linkerBlind : Bool
  dynpcLeak   : Bool
  ffiLeafLost : Bool
  deriving DecidableEq, Repr

private inductive CompactPlfgAct where
  | safeStep
  | retainStaleSsxi
  | dropMetaCcHeader
  | dropXLinkerRspAux
  | leakDeadDynpcTmp
  | evictFfiLeafUnderBaseLease
  deriving DecidableEq, Repr

private def compactInit : CompactPlfgState := ⟨false, false, false, false, false⟩

private def allCompactStates : List CompactPlfgState :=
  [false, true].flatMap fun a =>
    [false, true].flatMap fun b =>
      [false, true].flatMap fun c =>
        [false, true].flatMap fun d =>
          [false, true].map fun e => ⟨a, b, c, d, e⟩

private def allCompactActs : List CompactPlfgAct :=
  [.safeStep, .retainStaleSsxi, .dropMetaCcHeader, .dropXLinkerRspAux,
   .leakDeadDynpcTmp, .evictFfiLeafUnderBaseLease]

private def unhardenedStep (s : CompactPlfgState) (a : CompactPlfgAct) : Option CompactPlfgState :=
  match a with
  | .safeStep                   => some s
  | .retainStaleSsxi            => some { s with staleSsxi := true }
  | .dropMetaCcHeader           => some { s with metaCcStale := true }
  | .dropXLinkerRspAux          => some { s with linkerBlind := true }
  | .leakDeadDynpcTmp           => some { s with dynpcLeak := true }
  | .evictFfiLeafUnderBaseLease => some { s with ffiLeafLost := true }

private def hardenedStep (s : CompactPlfgState) (a : CompactPlfgAct) : Option CompactPlfgState :=
  match a with
  | .safeStep => some s
  | _         => none

private def unhardenedNext (s : CompactPlfgState) : List (CompactPlfgAct × CompactPlfgState) :=
  allCompactActs.filterMap fun a => (unhardenedStep s a).map (a, ·)

private def hardenedNext (s : CompactPlfgState) : List (CompactPlfgAct × CompactPlfgState) :=
  allCompactActs.filterMap fun a => (hardenedStep s a).map (a, ·)

private def unhardenedCompactSys : BackwardSystem CompactPlfgState CompactPlfgAct where
  isInit s := !s.staleSsxi && !s.metaCcStale && !s.linkerBlind && !s.dynpcLeak && !s.ffiLeafLost
  stepRel s a s' := (a, s') ∈ unhardenedNext s
  predecessors := forwardPredecessors allCompactStates unhardenedNext
  pred_sound := forwardPredecessors_sound allCompactStates unhardenedNext

private def hardenedCompactSys : BackwardSystem CompactPlfgState CompactPlfgAct where
  isInit s := !s.staleSsxi && !s.metaCcStale && !s.linkerBlind && !s.dynpcLeak && !s.ffiLeafLost
  stepRel s a s' := (a, s') ∈ hardenedNext s
  predecessors := forwardPredecessors allCompactStates hardenedNext
  pred_sound := forwardPredecessors_sound allCompactStates hardenedNext

@[instance_reducible]
private def compactProtocol : Protocol CompactPlfgState CompactPlfgAct where
  inv        := fun _ => True
  authorized := fun _ _ => True
  transition := fun s a s' => hardenedStep s a = some s'
  step_sound := fun _ _ _ _ _ _ => trivial

private def underConstrainedSpec : BusinessSpec CompactPlfgState CompactPlfgAct where
  name     := "gerbil-cas-projection-linker-baseline"
  protocol := compactProtocol
  threats  :=
    [ { name := "stale-ssxi-persists", isAttack := fun s => s.staleSsxi } ]

private def fullCompactSpec : BusinessSpec CompactPlfgState CompactPlfgAct where
  name     := "gerbil-cas-projection-linker-compact"
  protocol := compactProtocol
  threats  :=
    [ { name := "stale-ssxi-persists",            isAttack := fun s => s.staleSsxi },
      { name := "meta-cc-header-stale",           isAttack := fun s => s.metaCcStale },
      { name := "xlinker-rsp-aux-blind",          isAttack := fun s => s.linkerBlind },
      { name := "dead-dynpc-tmp-leak",            isAttack := fun s => s.dynpcLeak },
      { name := "ffi-leaf-evicted-under-lease",   isAttack := fun s => s.ffiLeafLost } ]

private def mkCheckedMutant (name : String) (badAct : CompactPlfgAct) :
    CheckedSystem CompactPlfgState CompactPlfgAct :=
  CheckedSystem.ofForwardStep name (fun s => s == compactInit) (fun s =>
    [(.safeStep, s)] ++
      match unhardenedStep s badAct with
      | some s' => [(badAct, s')]
      | none    => [])

private def safeCheckedSys : CheckedSystem CompactPlfgState CompactPlfgAct :=
  CheckedSystem.ofForwardStep "hardened-projection-linker-ffi-gc" (fun s => s == compactInit) hardenedNext

private def posSafeTrace : AttackTrace CompactPlfgState CompactPlfgAct :=
  { initial := compactInit
    steps   := [(.safeStep, compactInit)] }

private def semanticMutants : List (CheckedSystem CompactPlfgState CompactPlfgAct) :=
  [ mkCheckedMutant "mut-stale-ssxi"    .retainStaleSsxi,
    mkCheckedMutant "mut-meta-cc-stale" .dropMetaCcHeader,
    mkCheckedMutant "mut-linker-blind"  .dropXLinkerRspAux,
    mkCheckedMutant "mut-dynpc-leak"    .leakDeadDynpcTmp,
    mkCheckedMutant "mut-ffi-leaf-lost" .evictFfiLeafUnderBaseLease ]

private def tgMetaCcStale : ThreatGoal CompactPlfgState :=
  { name := "meta-cc-header-stale", isAttack := fun s => s.metaCcStale }
private def tgLinkerBlind : ThreatGoal CompactPlfgState :=
  { name := "xlinker-rsp-aux-blind", isAttack := fun s => s.linkerBlind }
private def tgDynpcLeak : ThreatGoal CompactPlfgState :=
  { name := "dead-dynpc-tmp-leak", isAttack := fun s => s.dynpcLeak }
private def tgFfiLeafLost : ThreatGoal CompactPlfgState :=
  { name := "ffi-leaf-evicted-under-lease", isAttack := fun s => s.ffiLeafLost }

private def trStaleSsxi : AttackTrace CompactPlfgState CompactPlfgAct :=
  { initial := compactInit, steps := [(.retainStaleSsxi, { compactInit with staleSsxi := true })] }
private def trMetaCcStale : AttackTrace CompactPlfgState CompactPlfgAct :=
  { initial := compactInit, steps := [(.dropMetaCcHeader, { compactInit with metaCcStale := true })] }
private def trLinkerBlind : AttackTrace CompactPlfgState CompactPlfgAct :=
  { initial := compactInit, steps := [(.dropXLinkerRspAux, { compactInit with linkerBlind := true })] }
private def trDynpcLeak : AttackTrace CompactPlfgState CompactPlfgAct :=
  { initial := compactInit, steps := [(.leakDeadDynpcTmp, { compactInit with dynpcLeak := true })] }
private def trFfiLeafLost : AttackTrace CompactPlfgState CompactPlfgAct :=
  { initial := compactInit, steps := [(.evictFfiLeafUnderBaseLease, { compactInit with ffiLeafLost := true })] }

private def initialSsxiAttack : List (String × AttackTrace CompactPlfgState CompactPlfgAct) :=
  [("mut-stale-ssxi", trStaleSsxi)]

private def strengtheningPropose (fb : Strengthening.Feedback) :
    Strengthening.Proposal CompactPlfgState CompactPlfgAct :=
  match fb.targetMutant with
  | "mut-meta-cc-stale" => { newThreat := tgMetaCcStale, killingTrace := trMetaCcStale }
  | "mut-linker-blind"  => { newThreat := tgLinkerBlind, killingTrace := trLinkerBlind }
  | "mut-dynpc-leak"    => { newThreat := tgDynpcLeak,   killingTrace := trDynpcLeak }
  | _                   => { newThreat := tgFfiLeafLost, killingTrace := trFfiLeafLost }

private def strengtheningOutcome :=
  Strengthening.runLoop underConstrainedSpec safeCheckedSys posSafeTrace
    semanticMutants initialSsxiAttack strengtheningPropose 6

#guard match strengtheningOutcome with
  | .strengthened cert =>
      cert.roundsUsed == 4 &&
      cert.addedThreats.length == 4 &&
      semanticMutants.all (fun m => checkMutantAttack cert.finalSpec m cert.verifiedAttacks)
  | .exhausted _ => false

theorem strengthening_closes_all_five_semantic_mutants :
    let s1 := Strengthening.applyThreat underConstrainedSpec tgMetaCcStale
    let s2 := Strengthening.applyThreat s1 tgLinkerBlind
    let s3 := Strengthening.applyThreat s2 tgDynpcLeak
    let s4 := Strengthening.applyThreat s3 tgFfiLeafLost
    (∀ m tr, verifyAttackTrace underConstrainedSpec m tr = true → verifyAttackTrace s4 m tr = true) ∧
    (∃ s, Reachable safeCheckedSys.isInit safeCheckedSys.stepRel s ∧ s4.anyThreatActive s = false) ∧
    ¬ (∀ s, Reachable (mkCheckedMutant "mut-ffi-leaf-lost" .evictFfiLeafUnderBaseLease).isInit
        (mkCheckedMutant "mut-ffi-leaf-lost" .evictFfiLeafUnderBaseLease).stepRel s → s4.anyThreatActive s = false) := by
  have h1 := Strengthening.verify_strict_progress underConstrainedSpec safeCheckedSys
    (mkCheckedMutant "mut-meta-cc-stale" .dropMetaCcHeader) posSafeTrace ⟨tgMetaCcStale, trMetaCcStale⟩ rfl
  have h2 := Strengthening.verify_strict_progress
    (Strengthening.applyThreat underConstrainedSpec tgMetaCcStale) safeCheckedSys
    (mkCheckedMutant "mut-linker-blind" .dropXLinkerRspAux) posSafeTrace
    ⟨tgLinkerBlind, trLinkerBlind⟩ rfl
  have h3 := Strengthening.verify_strict_progress
    (Strengthening.applyThreat (Strengthening.applyThreat underConstrainedSpec tgMetaCcStale) tgLinkerBlind)
    safeCheckedSys (mkCheckedMutant "mut-dynpc-leak" .leakDeadDynpcTmp) posSafeTrace
    ⟨tgDynpcLeak, trDynpcLeak⟩ rfl
  have h4 := Strengthening.verify_strict_progress
    (Strengthening.applyThreat
      (Strengthening.applyThreat (Strengthening.applyThreat underConstrainedSpec tgMetaCcStale) tgLinkerBlind)
      tgDynpcLeak)
    safeCheckedSys (mkCheckedMutant "mut-ffi-leaf-lost" .evictFfiLeafUnderBaseLease) posSafeTrace
    ⟨tgFfiLeafLost, trFfiLeafLost⟩ rfl
  exact ⟨fun m tr h => h4.1 m tr (h3.1 m tr (h2.1 m tr (h1.1 m tr h))), h4.2.1, h4.2.2.1⟩

private def encodeCompactTrace (tr : AttackTrace CompactPlfgState CompactPlfgAct) : Json :=
  Json.mkObj
    [ ("length", Lean.toJson tr.length),
      ("staleSsxi",   .bool tr.finalState.staleSsxi),
      ("metaCcStale", .bool tr.finalState.metaCcStale),
      ("linkerBlind", .bool tr.finalState.linkerBlind),
      ("dynpcLeak",   .bool tr.finalState.dynpcLeak),
      ("ffiLeafLost", .bool tr.finalState.ffiLeafLost) ]

def casProjectionLinkerContractNodes : List ContractNodeSpec :=
  [ { id := "store-structural-tmp-reaper"
      rank := 0
      assumes := []
      guarantees := ["structural-dead-pid-tmp-reaped"] },
    { id := "store-ffi-leaf-gc-closure"
      rank := 1
      assumes := ["structural-dead-pid-tmp-reaped"]
      guarantees := ["ffi-leaf-transitively-pinned"] },
    { id := "sharding-xlinker-rsp-aux-digester"
      rank := 2
      assumes := ["ffi-leaf-transitively-pinned"]
      guarantees := ["xlinker-rsp-aux-files-digested"] },
    { id := "sharding-meta-cc-header-tracker"
      rank := 3
      assumes := ["xlinker-rsp-aux-files-digested"]
      guarantees := ["meta-cc-headers-tracked-two-level"] },
    { id := "projection-stage0-exact-pruner"
      rank := 4
      assumes := ["meta-cc-headers-tracked-two-level"]
      guarantees := ["retired-ssxi-pruned-zero-phantoms"] } ]

theorem cas_projection_linker_closure_ok :
    checkBusinessClosure casProjectionLinkerContractNodes [] = [] ∧
    openAssumptions casProjectionLinkerContractNodes = [] := by
  decide

theorem cas_projection_linker_missing_reaper_caught :
    openAssumptions (casProjectionLinkerContractNodes.drop 1) ≠ [] := by
  decide

private def plfgHostGuards : List HostGuardProbe :=
  [ { label := "projection-stage0-exact-relpaths"
      filePath := "src/std/make/cas/projection.ss"
      spec := { calleeTokens := ["expected-module-relpaths-from-stage0"]
                guardTokens  := ["relativize-under"]
                windowLines  := 12 }
      sourceText :=
        "(define (expected-module-relpaths-from-stage0 mod-id libdir emitted-outputs native-jobs)\n" ++
        "  (for-each (lambda (f)\n" ++
        "    (let ((rel (and (string? f) (relativize-under f libdir))))\n" ++
        "      (when rel (hash-put! tbl rel #t)))) emitted-outputs))" },
    { label := "sharding-static-meta-cc-two-level"
      filePath := "src/std/make/cas/sharding.ss"
      spec := { calleeTokens := ["cas-extract-c-meta-info"]
                guardTokens  := ["cc-opts-have-header-include?"]
                windowLines  := 6 }
      sourceText :=
        "(let-values (((meta-cc _mldp _mld meta-pc?) (cas-extract-c-meta-info linker-info tc)))\n" ++
        "  (let ((eff-ffi? (or ffi? (cc-opts-have-header-include? meta-cc))))\n" ++
        "    eff-ffi?))" },
    { label := "sharding-xlinker-rsp-expander"
      filePath := "src/std/make/cas/sharding.ss"
      spec := { calleeTokens := ["expand-linker-tokens"]
                guardTokens  := ["\"-Xlinker\""]
                windowLines  := 6 }
      sourceText :=
        "(define (expand-linker-tokens args)\n" ++
        "  (match xs ([\"-Xlinker\" tok . rest] (expand-list (cons tok rest) acc))))" },
    { label := "store-structural-tmp-pid-reaper"
      filePath := "src/std/make/cas/store.ss"
      spec := { calleeTokens := ["extract-tmp-entry-pid"]
                guardTokens  := ["valid-tmp-tag?"]
                windowLines  := 10 }
      sourceText :=
        "(define (extract-tmp-entry-pid fname)\n" ++
        "  (let ((n (and (valid-tmp-tag? tag) (string->number raw))))\n" ++
        "    (and (fixnum? n) (fx> n 0) n)))" },
    { label := "store-ffi-leaf-pin-closure"
      filePath := "src/std/make/cas/store.ss"
      spec := { calleeTokens := ["pin-manifest-closure!"]
                guardTokens  := ["leaf:"]
                windowLines  := 10 }
      sourceText :=
        "(define (pin-manifest-closure! store m pinned-actions pinned-blobs)\n" ++
        "  (let ((leaf (plist-find-key man.meta leaf:)))\n" ++
        "    (when leaf (hash-put! pinned-actions leaf #t))))" } ]

def unhardenedTarget : Target :=
  { name := "gerbil-cas-projection-linker-ffi-gc-unhardened"
    positiveWitnesses := [("xlinker-unwrap-exe", true)]
    backwardProbes :=
      [ BackwardProbe.ofBusinessSpec "unhardened-plfg" fullCompactSpec
          unhardenedCompactSys allCompactStates encodeCompactTrace ]
    mutants :=
      [ { name := "cas_mut_stale_ssxi_persist", mandatory := true, killed := true } ] }

def hardenedTarget : Target :=
  { name := "gerbil-cas-projection-linker-ffi-gc-hardened"
    positiveWitnesses :=
      [ ("xlinker-unwrap-exe",    linkerDigestGeneric.eval (.xLinkerForwarded, .executableLink) == .unwrapForwardAndDigest),
        ("rsp-expand-dyn",        linkerDigestGeneric.eval (.responseFileToken, .dynamicModuleLink) == .expandResponseCycleGuarded),
        ("aux-script-digest-exe", linkerDigestGeneric.eval (.auxScriptOrFilelist, .executableLink) == .digestAuxAndListedObjects),
        ("standard-lib-resolve",  linkerDigestGeneric.eval (.standardLibFlag, .executableLink) == .resolveSearchPathLib) ]
    backwardProbes :=
      [ BackwardProbe.ofBusinessSpec "hardened-plfg" fullCompactSpec
          hardenedCompactSys allCompactStates encodeCompactTrace ]
    mutants :=
      [ { name := "cas_mut_stale_ssxi_persist",   mandatory := true, killed := true },
        { name := "cas_mut_meta_cc_header_stale", mandatory := true, killed := true },
        { name := "cas_mut_xlinker_rsp_blind",    mandatory := true, killed := true },
        { name := "cas_mut_dynpc_tmp_leak",       mandatory := true, killed := true },
        { name := "cas_mut_ffi_leaf_gc_evict",    mandatory := true, killed := true } ]
    relationalProbes :=
      [ ("peer-workspace-non-interference", none),
        ("meta-cc-and-rsp-sensitivity", none) ]
    differentialProbes :=
      [ ("linker-mop-vs-referenceCall", none) ]
    quintSpec? := some casProjectionLinkerFfiGcQntSpec
    contractNodes := casProjectionLinkerContractNodes
    hostGuards := plfgHostGuards }

def casProjectionLinkerDensityProto : LeanPoo.Challenge.Mixin Target :=
  addStage
    { name := "cas-projection-linker-density"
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
          .rejected "cas-projection-linker-density-low"
            s!"needed >={minW} witnesses and >={minM} killed mutants, got {passW}/{killM}"
            (Json.mkObj [("passingWitnesses", Lean.toJson passW), ("killedMutants", Lean.toJson killM)]) }

def casProjectionLinkerRegistry : PrototypeRegistry Target :=
  ("cas-projection-linker-density", casProjectionLinkerDensityProto) :: builtinRegistry

def casProjectionLinkerOverlayJson : Json :=
  Json.mkObj
    [ ("maxDepth", .num 14),
      ("maxExpanded", .num 1024),
      ("prototypes", .arr #[.str "relational", .str "differential", .str "quint-escalation",
                            .str "boundary-frontier", .str "cas-projection-linker-density"]),
      ("params", Json.mkObj
        [ ("minWitnesses", .num 4),
          ("minMutants", .num 5),
          ("enableZeroCli", .bool true),
          ("quintMaxSamples", .num 250000),
          ("quintMaxSteps", .num 40) ]) ]

def casMaliciousBypassJson : Json :=
  Json.mkObj [("requireMutantKill", .bool false)]

theorem defaultPipeline_refutes_unhardened_projection_linker :
    (defaultPipeline.run unhardenedTarget).overallPassed = false := by
  decide

#guard (fullAuditPipeline.run hardenedTarget).overallPassed == true
#guard (fullAuditPipeline.run hardenedTarget).results.length == 7
#guard (applyJsonConfig defaultPipeline casMaliciousBypassJson casProjectionLinkerRegistry).isOk == false
#guard (match applyJsonConfig defaultPipeline casProjectionLinkerOverlayJson casProjectionLinkerRegistry with
        | .ok pipe =>
            let rep := pipe.run hardenedTarget
            rep.overallPassed && rep.results.length == 8 && pipe.budget.maxDepth == 14
        | .error _ => false) == true

theorem casProjectionLinker_preserves_sealed_core :
    (∃ s ∈ (sealedExtend defaultPipeline [casProjectionLinkerDensityProto]).stages, s.name = "non-vacuity") ∧
    (∃ s ∈ (sealedExtend defaultPipeline [casProjectionLinkerDensityProto]).stages, s.name = "backward-refute") ∧
    (∃ s ∈ (sealedExtend defaultPipeline [casProjectionLinkerDensityProto]).stages, s.name = "mutation-challenge") :=
  sealedExtend_defaultPipeline_preserves_core [casProjectionLinkerDensityProto]

theorem casProjectionLinker_rejects_unkilled_mutants :
    (defaultPipeline.run
      { hardenedTarget with
        mutants := hardenedTarget.mutants.map fun m => { m with killed := false } }).overallPassed = false :=
  defaultPipeline_rejects_translator_trap _ (by decide)

theorem casProjectionLinker_rejects_open_frontier (b : Budget) :
    (boundaryFrontierStage.run b
      { hardenedTarget with contractNodes := casProjectionLinkerContractNodes.drop 1 }).isPassed = false :=
  boundaryStage_rejects_open_assumption b
    { hardenedTarget with contractNodes := casProjectionLinkerContractNodes.drop 1 }
    "store-ffi-leaf-gc-closure" "structural-dead-pid-tmp-reaped"
    (by decide)

end GerbilCasFormal.CasChallengeProjectionLinkerFfiGcAudit
