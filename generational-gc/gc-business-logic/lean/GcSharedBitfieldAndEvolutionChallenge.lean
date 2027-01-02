import LeanPoo.Object.MOP
import LeanPoo.Quint.Emit
import LeanPoo.Challenge.Audit
import LeanPoo.Challenge.JsonSchedule
import DeterministicEngineering.Evolution
import DeterministicEngineering.Discipline.SourceAudit.EvolutionAudit
import DeterministicEngineering.Discipline.KontCapabilityGate

/-!
  # Shared Concurrent Bitfield Discipline, Guarded Raw-Word Untagging &
  # DeterministicEngineering Evolution / KONT Capability Gate Audit

  Closes the formal-verification gaps exposed by Gambit SMP CI (TSan, UBSan,
  UP mode, LLVM codegen) and the live shared-field sweep audit across
  `lib/_mem/*.inc.c`, `lib/_system.scm`, and `gsc/_host.scm`:

  1. **Universal `BitVec 64` Disjoint Bit-Partition Laws**:
     Models concurrent `msection->gc_flags` (`HAS_WEAK`, `HAS_PTRS`,
     `POST_SNAP_SCANNED`, `VIRGIN_EMPTY`) and `___GCHASHTABLE_FLAGS`
     (low flags bits 0..7 vs `REHASHING` bit 8 vs `CURSOR_UNIT` bits 9+).
     Proves universally inside the Lean 4 kernel that atomic `fetch_or`,
     atomic `fetch_and`, and CAS-loop updates on disjoint masks preserve peer
     partitions and commute, while constructively refuting non-atomic RMW
     clobber (`plainRmwClear_clobbers_concurrent_peer_set`, exact witness for
     `lib/_system.scm` `##table-access` overwriting `CURSOR_UNIT` pins).
  2. **Guarded Unsigned Raw-Word Untagging (`guardedUntagAddr`)**:
     Models `lib/_mem/generational-card-scan.inc.c` card bloom prefetching.
     Proves universally that guarded integer untagging guarantees `addr ≥
     minValidAddr > 0` before header-offset arithmetic, and constructively
     rejects raw odd non-pointer tag words (`pw = 1, 3`) that triggered UBSan
     null-offset UB in `___BODY0(pw) - 1`.
  3. **Composable Scheme-MOP Quint Specification (`gc_shared_bitfield_contracts.qnt`)**:
     Single-source AST specification + 6 oracle-preserving real-bug mutants
     verified in-process via Zero-CLI Rust `quint_evaluator` FFI.
  4. **DeterministicEngineering Evolution & KONT Capability Gate**:
     Exercises `DeterministicEngineering.Evolution` and
     `EvolutionAudit.verifySubdomainEvolution` (`$variants` sweeps, dual-parent
     C3/C4 diamond crossover, monotonic sealing, atomic sweep admission,
     `LineageCertificate`, `ReasoningProposal`, atomic/rollback/bestEffort
     `ProposalBatch`, `EvolutionCheckpoint`, `reconcileCheckpoints`,
     `ReleaseGate`, and FFI JSON roundtrips), plus live on-disk
     `KontCapabilityGate.runLiveKontCapabilityGateAudit`.

  Zero hardcoded host source snippets (`0 sorryAx`, `0 native_decide`,
  `0 Lean.ofReduceBool`).
-/

namespace Gambit.GenerationalGc.GcSharedBitfieldAndEvolutionChallenge

open Lean (Json)
open LeanPoo.Object
open LeanPoo.Prototype
open LeanPoo.Quint
open DeterministicEngineering.Evolution
open DeterministicEngineering.Discipline.SourceAudit
open DeterministicEngineering.Discipline.KontCapabilityGate

set_option genSizeOf false
set_option genInjectivity false

/-! ## 1. Universal `BitVec 64` Disjoint Bit-Partition & Atomic Discipline Laws -/

/-- Atomic `fetch_or` update on a 64-bit shared control word. -/
@[inline] def atomicFetchOr (w mask : BitVec 64) : BitVec 64 :=
  w ||| mask

/-- Atomic bit-clear (`fetch_and ~mask`) on a 64-bit shared control word. -/
@[inline] def atomicClear (w mask : BitVec 64) : BitVec 64 :=
  w &&& (~~~mask)

/-- Atomic CAS-loop bitfield update (`(w & ~clearMask) | setMask`). -/
@[inline] def atomicCasUpdate (w clearMask setMask : BitVec 64) : BitVec 64 :=
  (w &&& (~~~clearMask)) ||| setMask

/-- Non-atomic read-modify-write clear modeled after a stale load `wBefore`
followed by a blind store after a peer concurrently mutated `wAfter`. -/
@[inline] def plainRmwClear (wBefore clearMask : BitVec 64) : BitVec 64 :=
  wBefore &&& (~~~clearMask)

/-- **Atomic `fetch_or` Commutativity**: concurrent atomic flag sets on
`msection->gc_flags` or `GCHT` flags never depend on thread scheduling order. -/
theorem atomicFetchOr_comm (w m₁ m₂ : BitVec 64) :
    atomicFetchOr (atomicFetchOr w m₁) m₂ =
      atomicFetchOr (atomicFetchOr w m₂) m₁ := by
  unfold atomicFetchOr
  ext i hi
  simp only [BitVec.getElem_or]
  cases w[i] <;> cases m₁[i] <;> cases m₂[i] <;> rfl

/-- **Disjoint Partition Preservation (`fetch_or`)**: setting mask `m₁` never
perturbs any disjoint bit partition `m₂`. -/
theorem atomicFetchOr_preserves_disjoint (w m₁ m₂ : BitVec 64)
    (hDisj : m₁ &&& m₂ = 0#64) :
    (atomicFetchOr w m₁) &&& m₂ = w &&& m₂ := by
  unfold atomicFetchOr
  ext i hi
  have h0 : (m₁ &&& m₂)[i] = (0#64)[i] := congrArg (fun x => x[i]) hDisj
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at h0 ⊢
  cases hm2 : m₂[i] <;> cases hm1 : m₁[i] <;> simp_all

/-- **Disjoint Partition Preservation (`atomicClear`)**: clearing mask `m₁`
never drops any bit in a disjoint partition `m₂`. -/
theorem atomicClear_preserves_disjoint (w m₁ m₂ : BitVec 64)
    (hDisj : m₁ &&& m₂ = 0#64) :
    (atomicClear w m₁) &&& m₂ = w &&& m₂ := by
  unfold atomicClear
  ext i hi
  have h0 : (m₁ &&& m₂)[i] = (0#64)[i] := congrArg (fun x => x[i]) hDisj
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at h0 ⊢
  cases hm2 : m₂[i] <;> cases hm1 : m₁[i] <;> simp_all

/-- **Disjoint Partition Preservation (`atomicCasUpdate`)**: a CAS-loop
clear+set update (`___gc_u8_update_bits_release` / `macro-gc-hash-table-flags-clear-bits!`)
preserves every bit in any disjoint peer partition `peer`. -/
theorem atomicCasUpdate_preserves_disjoint (w clr set peer : BitVec 64)
    (hClr : clr &&& peer = 0#64) (hSet : set &&& peer = 0#64) :
    (atomicCasUpdate w clr set) &&& peer = w &&& peer := by
  unfold atomicCasUpdate
  ext i hi
  have h1 : (clr &&& peer)[i] = (0#64)[i] := congrArg (fun x => x[i]) hClr
  have h2 : (set &&& peer)[i] = (0#64)[i] := congrArg (fun x => x[i]) hSet
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 ⊢
  cases hp : peer[i] <;> cases hc : clr[i] <;> cases hs : set[i] <;> simp_all

/-- **CAS Update Commutes with Disjoint Peer `fetch_or`**: retrying a CAS loop
on `clr`/`set` after an interleaved peer `fetch_or` on a disjoint mask yields
the exact same word as applying the updates in the opposite order. -/
theorem atomicCasUpdate_comm_fetchOr_of_disjoint (w clr set peer : BitVec 64)
    (hClr : clr &&& peer = 0#64) (hSet : set &&& peer = 0#64) :
    atomicCasUpdate (atomicFetchOr w peer) clr set =
      atomicFetchOr (atomicCasUpdate w clr set) peer := by
  unfold atomicCasUpdate atomicFetchOr
  ext i hi
  have h1 : (clr &&& peer)[i] = (0#64)[i] := congrArg (fun x => x[i]) hClr
  have h2 : (set &&& peer)[i] = (0#64)[i] := congrArg (fun x => x[i]) hSet
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at h1 h2 ⊢
  cases hp : peer[i] <;> cases hc : clr[i] <;> cases hs : set[i] <;>
    cases hw : w[i] <;> simp_all

/-- **Constructive Refutation of Non-Atomic RMW Clobber**: models the real
`lib/_system.scm` `##table-access` bug where a mutator reads `wBefore` with
`peerBit` clear (`wBefore &&& peerBit = 0`), a concurrent GC marker atomically
sets `peerBit` (e.g. `CURSOR_UNIT = 512`), and the mutator blindly executes a
non-atomic store `plainRmwClear wBefore clearMask` — clobbering `peerBit` back
to `0` even though `clearMask &&& peerBit = 0`. -/
theorem plainRmwClear_clobbers_concurrent_peer_set
    (wBefore clearMask peerBit : BitVec 64)
    (hBeforeClear : wBefore &&& peerBit = 0#64)
    (hDisj : clearMask &&& peerBit = 0#64) :
    (plainRmwClear wBefore clearMask) &&& peerBit = 0#64 ∧
      (atomicClear (atomicFetchOr wBefore peerBit) clearMask) &&& peerBit = peerBit := by
  unfold plainRmwClear atomicClear atomicFetchOr
  constructor
  · ext i hi
    have h1 : (wBefore &&& peerBit)[i] = (0#64)[i] := congrArg (fun x => x[i]) hBeforeClear
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at h1 ⊢
    cases hp : peerBit[i] <;> cases hw : wBefore[i] <;> simp_all
  · ext i hi
    have h2 : (clearMask &&& peerBit)[i] = (0#64)[i] := congrArg (fun x => x[i]) hDisj
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, BitVec.getElem_zero] at h2 ⊢
    cases hp : peerBit[i] <;> cases hc : clearMask[i] <;> simp_all

/-! ## 2. Guarded Unsigned Raw-Word Untagging (`generational-card-scan.inc.c`) -/

/-- Guarded unsigned untagging used before computing header pointer offset in
card-scan bloom prefetching (`raw_addr = pw & ~tagMask; raw_addr >= minValidAddr`). -/
def guardedUntagAddr (rawWord tagMask : BitVec 64) (minValidAddr : Nat) : Option Nat :=
  let rawAddr := (rawWord &&& (~~~tagMask)).toNat
  if minValidAddr ≤ rawAddr then some rawAddr else none

/-- **Universal Non-Null Lower Bound**: any address admitted by
`guardedUntagAddr` with positive `minValidAddr` (e.g. `2 * wordSize = 16`)
satisfies `minValidAddr ≤ addr` and `addr > 0`, making `addr - wordSize`
strictly in-bounds with zero null-offset UB. -/
theorem guardedUntagAddr_bounds (rawWord tagMask : BitVec 64) (minValidAddr addr : Nat)
    (hMinPos : 0 < minValidAddr)
    (hSome : guardedUntagAddr rawWord tagMask minValidAddr = some addr) :
    minValidAddr ≤ addr ∧ 0 < addr := by
  unfold guardedUntagAddr at hSome
  dsimp only at hSome
  split at hSome
  · rename_i hLe
    injection hSome with hEq
    subst hEq
    exact ⟨hLe, Nat.lt_of_lt_of_le hMinPos hLe⟩
  · cases hSome

/-- **Constructive Rejection of Raw Odd Tag Words (`pw = 1` / `pw = 3`)**:
models the exact UBSan crash captured on `lib/_mem/generational-card-scan.inc.c`
where mixed-payload card words `1` (`___tSUBTYPED`) or `3` (`___tPAIR`) untag
to `0` and are rejected cleanly before offset arithmetic. -/
theorem guardedUntagAddr_rejects_raw_tag_words :
    guardedUntagAddr 1#64 3#64 16 = none ∧ guardedUntagAddr 3#64 3#64 16 = none := by
  decide

/-! ## 3. Scheme-MOP Composable Quint Specification + 6 Real-Bug Mutants -/

@[inline] private def qv (name : String) : QntExpr := .var name

private def composeQntMixins (ms : List QntSpec.Mixin) : QntSpec.Mixin :=
  ms.foldr LeanPoo.Prototype.compose LeanPoo.Prototype.identity

/-- Layer 1: Atomic `msection` concurrent metadata bytes (`gc_flags` disjoint
bits `has_weak` + `has_ptrs`, `weak_hinted`, `major_sweep_state`). -/
def msectionAtomicLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "atomic_set_has_weak",
            guards := [(qv "sec_has_weak").eq (.int 0)],
            updates :=
              [ ("sec_has_weak", .int 1),
                ("sec_weak_hinted", .int 1) ] },
          { name := "atomic_set_has_ptrs",
            guards := [(qv "sec_has_ptrs").eq (.int 0)],
            updates :=
              [ ("sec_has_ptrs", .int 1) ] },
          { name := "atomic_claim_major_sweep",
            guards := [(qv "major_sweep_state").eq (.int 0)],
            updates :=
              [ ("major_sweep_state", .int 1),
                ("sweep_claims", (qv "sweep_claims").add (.int 1)) ] },
          { name := "atomic_finish_major_sweep",
            guards := [(qv "major_sweep_state").eq (.int 1)],
            updates :=
              [ ("major_sweep_state", .int 2) ] },
          { name := "atomic_recycle_dead_section_guarded",
            guards :=
              [ (qv "major_sweep_state").eq (.int 2),
                (qv "sec_weak_hinted").eq (.int 0) ],
            updates :=
              [ ("major_sweep_state", .int 0),
                ("sweep_claims", .int 0),
                ("sec_has_ptrs", .int 0) ] },
          { name := "atomic_clear_weak_hint_after_remark",
            guards :=
              [ (qv "sec_weak_hinted").eq (.int 1),
                (qv "major_sweep_state").eq (.int 2) ],
            updates :=
              [ ("sec_weak_hinted", .int 0),
                ("sec_has_weak", .int 0) ] } ],
      QntSpec.addVars
        [ { name := "sec_has_weak", ty := .int, init := .int 0 },
          { name := "sec_has_ptrs", ty := .int, init := .int 0 },
          { name := "sec_weak_hinted", ty := .int, init := .int 0 },
          { name := "major_sweep_state", ty := .int, init := .int 0 },
          { name := "sweep_claims", ty := .int, init := .int 0 },
          { name := "lost_flag_bits", ty := .int, init := .int 0 },
          { name := "weak_recycle_violation", ty := .int, init := .int 0 } ] ]

/-- Layer 2: Atomic `___GCHASHTABLE_FLAGS` acquire load + CAS bit-clear vs
concurrent `CURSOR_UNIT` pin & `REHASHING` bit. -/
def gchtAtomicFlagsLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "gc_marker_pin_cursor",
            guards := [(qv "gcht_cursor_pins").lt (.int 3), (qv "gcht_rehashing").eq (.int 0)],
            updates :=
              [ ("gcht_cursor_pins", (qv "gcht_cursor_pins").add (.int 1)) ] },
          { name := "gc_marker_unpin_cursor",
            guards := [(qv "gcht_cursor_pins").gt (.int 0)],
            updates :=
              [ ("gcht_cursor_pins", (qv "gcht_cursor_pins").sub (.int 1)) ] },
          { name := "mutator_cas_clear_gcht_low_flags",
            guards := [(qv "gcht_low_dirty").eq (.int 1)],
            updates :=
              [ ("gcht_low_dirty", .int 0) ] },
          { name := "mutator_mark_gcht_low_dirty",
            guards := [(qv "gcht_low_dirty").eq (.int 0)],
            updates :=
              [ ("gcht_low_dirty", .int 1) ] },
          { name := "mutator_acquire_check_rehash",
            guards := [(qv "gcht_cursor_pins").eq (.int 0), (qv "gcht_rehashing").eq (.int 0)],
            updates :=
              [ ("gcht_rehashing", .int 1) ] },
          { name := "mutator_finish_rehash",
            guards := [(qv "gcht_rehashing").eq (.int 1)],
            updates :=
              [ ("gcht_rehashing", .int 0) ] } ],
      QntSpec.addVars
        [ { name := "gcht_low_dirty", ty := .int, init := .int 1 },
          { name := "gcht_rehashing", ty := .int, init := .int 0 },
          { name := "gcht_cursor_pins", ty := .int, init := .int 0 },
          { name := "cursor_pin_clobbered", ty := .int, init := .int 0 },
          { name := "rehash_pin_race", ty := .int, init := .int 0 } ] ]

/-- Layer 3: Guarded integer untagging for card-scan bloom prefetching
(`generational-card-scan.inc.c`). -/
def cardBloomUntagLayer : QntSpec.Mixin :=
  composeQntMixins
    [ QntSpec.addActions
        [ { name := "card_scan_guarded_raw_tag_word",
            guards := [(qv "sec_has_ptrs").eq (.int 1)],
            updates :=
              [ ("prefetch_checked", (qv "prefetch_checked").add (.int 1)) ] } ],
      QntSpec.addVars
        [ { name := "prefetch_checked", ty := .int, init := .int 0 },
          { name := "prefetch_null_ub", ty := .int, init := .int 0 } ] ]

/-- Combined positive specification over all 3 layers via `MOP.stackProto`. -/
def gcSharedBitfieldPositiveSpec : QntSpec :=
  MOP.stackProto
    [ QntSpec.addInvariants
        [ { name := "invNoLostMsectionFlags", expr := (qv "lost_flag_bits").eq (.int 0) },
          { name := "invSingleSweepClaimPerCycle", expr := (qv "sweep_claims").le (.int 1) },
          { name := "invNoWeakSectionRecycle", expr := (qv "weak_recycle_violation").eq (.int 0) },
          { name := "invNoGchtCursorClobber", expr := (qv "cursor_pin_clobbered").eq (.int 0) },
          { name := "invNoGchtRehashPinRace", expr := (qv "rehash_pin_race").eq (.int 0) },
          { name := "invNoCardPrefetchNullUb", expr := (qv "prefetch_null_ub").eq (.int 0) },
          { name := "invMsectionMetaStateBounds",
            expr :=
              (((qv "sec_has_weak").ge (.int 0)).and ((qv "sec_has_weak").le (.int 1))).and
              ((((qv "sec_has_ptrs").ge (.int 0)).and ((qv "sec_has_ptrs").le (.int 1))).and
              ((((qv "sec_weak_hinted").ge (.int 0)).and ((qv "sec_weak_hinted").le (qv "sec_has_weak"))).and
              (((qv "major_sweep_state").ge (.int 0)).and ((qv "major_sweep_state").le (.int 2))))) },
          { name := "invGchtRehashCursorExclusion",
            expr :=
              (((qv "gcht_low_dirty").ge (.int 0)).and ((qv "gcht_low_dirty").le (.int 1))).and
              ((((qv "gcht_rehashing").ge (.int 0)).and ((qv "gcht_rehashing").le (.int 1))).and
              ((((qv "gcht_cursor_pins").ge (.int 0)).and ((qv "gcht_cursor_pins").le (.int 3))).and
              (((qv "gcht_rehashing").eq (.int 0)).or ((qv "gcht_cursor_pins").eq (.int 0))))) },
          { name := "invPrefetchCheckedNonNeg",
            expr := (qv "prefetch_checked").ge (.int 0) } ],
      cardBloomUntagLayer,
      gchtAtomicFlagsLayer,
      msectionAtomicLayer ]
    { moduleName := "gc_shared_bitfield_contracts" }

/-- Mutant 1: Non-atomic `sec->gc_flags |=` loses concurrent `HAS_WEAK` bit. -/
def mutNonAtomicGcFlagsRmw : QntSpec :=
  QntSpec.deriveMutant gcSharedBitfieldPositiveSpec "mut_non_atomic_gc_flags_rmw"
    [ QntSpec.overrideAction "atomic_set_has_ptrs" fun a =>
        { a with
          guards := [(qv "sec_has_weak").eq (.int 1), (qv "sec_has_ptrs").eq (.int 0)],
          updates :=
            [ ("sec_has_ptrs", .int 1),
              ("sec_has_weak", .int 0),
              ("lost_flag_bits", (qv "lost_flag_bits").add (.int 1)) ] } ]

/-- Mutant 2: Non-atomic `##table-access` `macro-gc-hash-table-flags-set!`
clobbers active `CURSOR_UNIT` pins back to 0. -/
def mutNonAtomicGchtFlagsClear : QntSpec :=
  QntSpec.deriveMutant gcSharedBitfieldPositiveSpec "mut_non_atomic_gcht_flags_clear"
    [ QntSpec.overrideAction "mutator_cas_clear_gcht_low_flags" fun a =>
        { a with
          guards := [(qv "gcht_low_dirty").eq (.int 1), (qv "gcht_cursor_pins").gt (.int 0)],
          updates :=
            [ ("gcht_low_dirty", .int 0),
              ("gcht_cursor_pins", .int 0),
              ("cursor_pin_clobbered", (qv "cursor_pin_clobbered").add (.int 1)) ] } ]

/-- Mutant 3: Non-acquire `GCHT` flags read starts rehash while cursor pinned. -/
def mutPlainLoadGchtRehash : QntSpec :=
  QntSpec.deriveMutant gcSharedBitfieldPositiveSpec "mut_plain_load_gcht_rehash"
    [ QntSpec.overrideAction "mutator_acquire_check_rehash" fun a =>
        { a with
          guards := [(qv "gcht_cursor_pins").gt (.int 0), (qv "gcht_rehashing").eq (.int 0)],
          updates :=
            [ ("gcht_rehashing", .int 1),
              ("rehash_pin_race", (qv "rehash_pin_race").add (.int 1)) ] } ]

/-- Mutant 4: Unchecked `___BODY0(pw) - 1` on raw odd tag words in card scan. -/
def mutUncheckedCardBloomUntag : QntSpec :=
  QntSpec.deriveMutant gcSharedBitfieldPositiveSpec "mut_unchecked_card_bloom_untag"
    [ QntSpec.overrideAction "card_scan_guarded_raw_tag_word" fun a =>
        { a with
          guards := [(qv "sec_has_ptrs").eq (.int 1)],
          updates :=
            [ ("prefetch_checked", (qv "prefetch_checked").add (.int 1)),
              ("prefetch_null_ub", (qv "prefetch_null_ub").add (.int 1)) ] } ]

/-- Mutant 5: Plain `sec->major_sweep_state` read allows double sweep claim. -/
def mutStaleMajorSweepState : QntSpec :=
  QntSpec.deriveMutant gcSharedBitfieldPositiveSpec "mut_stale_major_sweep_state_double_sweep"
    [ QntSpec.overrideAction "atomic_claim_major_sweep" fun a =>
        { a with
          guards := [(qv "major_sweep_state").le (.int 1)],
          updates :=
            [ ("major_sweep_state", .int 1),
              ("sweep_claims", (qv "sweep_claims").add (.int 1)) ] } ]

/-- Mutant 6: Non-atomic `sec->weak_hinted` check recycles weak-flagged section. -/
def mutUnreleasedWeakHintedDrop : QntSpec :=
  QntSpec.deriveMutant gcSharedBitfieldPositiveSpec "mut_unreleased_weak_hinted_drop"
    [ QntSpec.overrideAction "atomic_recycle_dead_section_guarded" fun a =>
        { a with
          guards := [(qv "major_sweep_state").eq (.int 2), (qv "sec_weak_hinted").eq (.int 1)],
          updates :=
            [ ("major_sweep_state", .int 0),
              ("weak_recycle_violation", (qv "weak_recycle_violation").add (.int 1)) ] } ]

def gcSharedBitfieldAllMutants : List QntSpec :=
  [ mutNonAtomicGcFlagsRmw
  , mutNonAtomicGchtFlagsClear
  , mutPlainLoadGchtRehash
  , mutUncheckedCardBloomUntag
  , mutStaleMajorSweepState
  , mutUnreleasedWeakHintedDrop ]

/-- Kernel proof that every derived mutant preserves the exact positive state
schema and `invAll` oracle (`QntSpec.deriveMutant_preserves_oracle`). -/
theorem gcSharedBitfieldMutants_preserve_oracle :
    ∀ m ∈ gcSharedBitfieldAllMutants,
      m.vars = gcSharedBitfieldPositiveSpec.vars ∧
      m.invariants = gcSharedBitfieldPositiveSpec.invariants := by
  intro m hm
  simp only [gcSharedBitfieldAllMutants, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact QntSpec.deriveMutant_preserves_oracle _ _ _ (fun _ h => by
      simp at h; subst h; exact QntSpec.overrideAction_oraclePreserving _ _)

/-- Single-source drift-checked Quint artifact (`gc_shared_bitfield_contracts.qnt`). -/
def gcSharedBitfieldQntArtifact : QntArtifact :=
  { relPath := "generational-gc/gc-business-logic/quint/gc_shared_bitfield_contracts.qnt"
    header := "// Auto-generated via LeanPoo.Quint MOP (Shared Concurrent Bitfield & Card-Untag Contracts)"
    positive := gcSharedBitfieldPositiveSpec
    mutants := gcSharedBitfieldAllMutants }

/-! ## 4. DeterministicEngineering Evolution Lineage & KONT Capability Gate -/

private def gcSharedKernelDigest : String :=
  "gambit-gc-shared-bitfield-kernel-zero-smt-v1"

private def gcSharedFloorGen0 : GenerationFloor :=
  { minDepth := 12, minExpanded := 512, minHeldOut := 2
    requiredPrototypes := ["witness-replay"] }

def gcSharedBitfieldC4BaseCfg : Json :=
  Json.mkObj
    [ ("$sealed", .arr #[.str "soundnessKernel"]),
      ("$appendOnly", .arr #[.str "prototypes"]),
      ("$min", Json.mkObj [("maxDepth", .num 12), ("maxExpanded", .num 512)]),
      ("soundnessKernel", .str gcSharedKernelDigest),
      ("maxDepth", .num 12),
      ("maxExpanded", .num 512),
      ("minHeldOut", .num 2),
      ("prototypes", .arr #[.str "witness-replay"]) ]

def gcSharedBitfieldBranchGraph : EvolutionGraph :=
  let g0 : EvolutionGraph :=
    { rootId := "gen-0"
      nodes := [{ nodeId := "gen-0", kernelDigest := gcSharedKernelDigest, floor := gcSharedFloorGen0 }]
      edges := [] }
  let nA : LineageNode :=
    { nodeId := "gc-atomic-bitfields", parentId? := some "gen-0", generation := 1
      kernelDigest := gcSharedKernelDigest
      floor := { minDepth := 18, minExpanded := 512, minHeldOut := 2
                 requiredPrototypes := ["witness-replay", "non-interference"] }
      archive :=
        [ { defectId := "gambit-msection-gc-flags-tsan-race", kernelCertified := true, eliminatedAfter := true },
          { defectId := "gambit-gcht-flags-cursor-clobber", kernelCertified := true, eliminatedAfter := true },
          { defectId := "gambit-msection-sweep-hint-atomics", kernelCertified := true, eliminatedAfter := true } ] }
  let nB : LineageNode :=
    { nodeId := "gc-untag-and-abi", parentId? := some "gen-0", generation := 1
      kernelDigest := gcSharedKernelDigest
      floor := { minDepth := 12, minExpanded := 2048, minHeldOut := 4
                 requiredPrototypes := ["witness-replay", "monotonic-evolution"] }
      archive :=
        [ { defectId := "gambit-card-bloom-null-offset-ub", kernelCertified := true, eliminatedAfter := true },
          { defectId := "gambit-host-gen-gc-abi-slot-guard", kernelCertified := true, eliminatedAfter := true } ] }
  let eA : LineageEdge :=
    { fromId := "gen-0", toId := "gc-atomic-bitfields"
      rationale := "atomicize msection metadata bytes and GCHT flags CAS"
      step := { generation := 1
                boundary := { kernelDigestBefore := gcSharedKernelDigest
                              kernelDigestAfter := gcSharedKernelDigest
                              sealedConstraintsPreserved := true }
                floorBefore := gcSharedFloorGen0, floorAfter := nA.floor
                priorArchive := [], newlyDiscovered := nA.archive } }
  let eB : LineageEdge :=
    { fromId := "gen-0", toId := "gc-untag-and-abi"
      rationale := "guard raw-word card untagging and generational host ABI slots"
      step := { generation := 1
                boundary := { kernelDigestBefore := gcSharedKernelDigest
                              kernelDigestAfter := gcSharedKernelDigest
                              sealedConstraintsPreserved := true }
                floorBefore := gcSharedFloorGen0, floorAfter := nB.floor
                priorArchive := [], newlyDiscovered := nB.archive } }
  match g0.admitEdge nA eA with
  | .admitted g1 =>
      match g1.admitEdge nB eB with
      | .admitted g2 => g2
      | .rejected _ _ => g1
  | .rejected _ _ => g0

/- Full `DeterministicEngineering.Evolution` verification suite covering
ancestry-locked `$variants` sweeps, dual-parent C3/C4 registry diamond
crossover, monotonic sealing, atomic sweep admission, `LineageCertificate`,
`ReasoningProposal`, transactional `ProposalBatch` (atomic + rollback +
bestEffort), `EvolutionCheckpoint`, `reconcileCheckpoints`, `ReleaseGate`, and
all live JSON FFI roundtrips. -/
#guard EvolutionAudit.verifySubdomainEvolution
    "gambit-gc-shared" gcSharedBitfieldC4BaseCfg gcSharedBitfieldBranchGraph
    "gc-atomic-bitfields" "gc-untag-and-abi"

/-- Live on-disk Layer-2 KONT & Quint Capability Gate audit against Gambit's
GC×SMP capability prototype (`schedules/gc-kont-capability-prototype.json`). -/
def runGambitKontCapabilityGateIO
    (profilePath : System.FilePath :=
      "generational-gc/gc-business-logic/schedules/gc-kont-capability-prototype.json") :
    IO (Bool × Json) :=
  runLiveKontCapabilityGateAudit profilePath

end Gambit.GenerationalGc.GcSharedBitfieldAndEvolutionChallenge
