import PooQuintTraits

/-!
  POO-Managed Official Gambit Runtime Specifications:
  Permanent Allocator / Still-RC / GCHT Clear, Symkey Intern & Snapshot,
  and Processor-Deq Ring & Thread-Start-On Interleaving.

  Migrates three `official-gambit/quint/` specifications onto `LeanPoo.Quint`
  (`QntSpec.Mixin`, `composeSpecByC4`, `QntSpec.deriveMutant`, `BoundedQuintProjection`)
  with zero hand-copied frame conditions and zero `sed` mutants:
  1. `perm_alloc_and_still_rc_contracts`: permanent bump allocator lock, unique
     global-var publication, atomic still-object refcount, and CAS GCHT rehash-clear
     (4 POO mutants).
  2. `symkey_intern_and_snapshot_contracts`: symbol/keyword intern lock, lock-free
     snapshot foldl, and geometric headroom convergence (3 POO mutants).
  3. `processor_deq_and_start_on_interleaving`: 4-node concrete intrusive circular
     doubly-linked `vm.processor-deq` ring bijection & reachability, atomic pop in
     `##wake-up-one-processor`, and `##thread-start-on!` processor lock (3 POO mutants).
-/

namespace Gambit.Common.PooQuintOfficialMemSymkeyDeq

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. `perm_alloc_and_still_rc_contracts` (4 POO Layers + 4 Zero-`sed` Mutants) -/

def permBumpAllocLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_perm_alloc_disjoint",
            expr := (((v "a1_stage").eq (.int 2)).and ((v "a2_stage").eq (.int 2))).implies
              ((((v "a1_base").add (.int 2)).le (v "a2_base")).or
                (((v "a2_base").add (.int 2)).le (v "a1_base"))) } ],
      QntSpec.addActions
        [ { name := "a1_begin",
            guards := [(v "a1_stage").eq (.int 0), (v "perm_lock").eq (.str "none")],
            updates :=
              [ ("perm_lock", .str "a1"),
                ("a1_base", v "palloc_ptr"),
                ("a1_stage", .int 1) ] },
          { name := "a1_commit",
            guards := [(v "a1_stage").eq (.int 1)],
            updates :=
              [ ("palloc_ptr", (v "a1_base").add (.int 2)),
                ("perm_lock",
                  QntExpr.ite ((v "perm_lock").eq (.str "a1")) (.str "none") (v "perm_lock")),
                ("a1_stage", .int 2) ] },
          { name := "a2_begin",
            guards := [(v "a2_stage").eq (.int 0), (v "perm_lock").eq (.str "none")],
            updates :=
              [ ("perm_lock", .str "a2"),
                ("a2_base", v "palloc_ptr"),
                ("a2_stage", .int 1) ] },
          { name := "a2_commit",
            guards := [(v "a2_stage").eq (.int 1)],
            updates :=
              [ ("palloc_ptr", (v "a2_base").add (.int 2)),
                ("perm_lock",
                  QntExpr.ite ((v "perm_lock").eq (.str "a2")) (.str "none") (v "perm_lock")),
                ("a2_stage", .int 2) ] } ],
      QntSpec.addVars
        [ { name := "perm_lock", ty := .str, init := .str "none" },
          { name := "palloc_ptr", ty := .int, init := .int 0 },
          { name := "a1_base", ty := .int, init := .int (-1) },
          { name := "a2_base", ty := .int, init := .int (-1) },
          { name := "a1_stage", ty := .int, init := .int 0 },
          { name := "a2_stage", ty := .int, init := .int 0 } ] ]

def globalVarUniqueLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_global_var_unique",
            expr :=
              ((v "glo_count").le (.int 1)).and
                ((((v "sym_glo").eq (.int 0)).implies ((v "glo_count").eq (.int 0))).and
                  ((((v "g1_stage").eq (.int 2)).and ((v "g2_stage").eq (.int 2))).implies
                    (((v "g1_seen").eq (v "g2_seen")).and ((v "glo_count").eq (.int 1))))) } ],
      QntSpec.addActions
        [ { name := "g1_check",
            guards := [(v "g1_stage").eq (.int 0), (v "glo_lock").eq (.str "none")],
            updates :=
              [ ("glo_lock",
                  QntExpr.ite ((v "sym_glo").eq (.int 0)) (.str "g1") (v "glo_lock")),
                ("g1_seen", v "sym_glo"),
                ("g1_stage", QntExpr.ite ((v "sym_glo").eq (.int 0)) (.int 1) (.int 2)) ] },
          { name := "g1_publish",
            guards := [(v "g1_stage").eq (.int 1)],
            updates :=
              [ ("sym_glo", .int 1),
                ("glo_count", (v "glo_count").add (.int 1)),
                ("g1_seen", .int 1),
                ("glo_lock",
                  QntExpr.ite ((v "glo_lock").eq (.str "g1")) (.str "none") (v "glo_lock")),
                ("g1_stage", .int 2) ] },
          { name := "g2_check",
            guards := [(v "g2_stage").eq (.int 0), (v "glo_lock").eq (.str "none")],
            updates :=
              [ ("glo_lock",
                  QntExpr.ite ((v "sym_glo").eq (.int 0)) (.str "g2") (v "glo_lock")),
                ("g2_seen", v "sym_glo"),
                ("g2_stage", QntExpr.ite ((v "sym_glo").eq (.int 0)) (.int 1) (.int 2)) ] },
          { name := "g2_publish",
            guards := [(v "g2_stage").eq (.int 1)],
            updates :=
              [ ("sym_glo", .int 2),
                ("glo_count", (v "glo_count").add (.int 1)),
                ("g2_seen", .int 2),
                ("glo_lock",
                  QntExpr.ite ((v "glo_lock").eq (.str "g2")) (.str "none") (v "glo_lock")),
                ("g2_stage", .int 2) ] } ],
      QntSpec.addVars
        [ { name := "glo_lock", ty := .str, init := .str "none" },
          { name := "sym_glo", ty := .int, init := .int 0 },
          { name := "glo_count", ty := .int, init := .int 0 },
          { name := "g1_stage", ty := .int, init := .int 0 },
          { name := "g2_stage", ty := .int, init := .int 0 },
          { name := "g1_seen", ty := .int, init := .int 0 },
          { name := "g2_seen", ty := .int, init := .int 0 } ] ]

def stillObjectRefcountLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_still_rc_exact",
            expr := (((v "rc_inc_stage").eq (.int 2)).and ((v "rc_dec_stage").eq (.int 2))).implies
              ((v "still_rc").eq (.int 1)) } ],
      QntSpec.addActions
        [ { name := "still_rc_inc_load",
            guards := [(v "rc_inc_stage").eq (.int 0)],
            updates := [("rc_inc_snap", v "still_rc"), ("rc_inc_stage", .int 1)] },
          { name := "still_rc_inc_commit",
            guards := [(v "rc_inc_stage").eq (.int 1)],
            updates := [("still_rc", (v "still_rc").add (.int 1)), ("rc_inc_stage", .int 2)] },
          { name := "still_rc_dec_load",
            guards := [(v "rc_dec_stage").eq (.int 0)],
            updates := [("rc_dec_snap", v "still_rc"), ("rc_dec_stage", .int 1)] },
          { name := "still_rc_dec_commit",
            guards := [(v "rc_dec_stage").eq (.int 1)],
            updates := [("still_rc", (v "still_rc").sub (.int 1)), ("rc_dec_stage", .int 2)] } ],
      QntSpec.addVars
        [ { name := "still_rc", ty := .int, init := .int 1 },
          { name := "rc_inc_stage", ty := .int, init := .int 0 },
          { name := "rc_dec_stage", ty := .int, init := .int 0 },
          { name := "rc_inc_snap", ty := .int, init := .int 0 },
          { name := "rc_dec_snap", ty := .int, init := .int 0 } ] ]

def gchtClearCasLayer : QntSpec.Mixin :=
  let casOk := (v "gcht_cursors").eq (v "rehash_snap_cursors")
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_gcht_no_cursor_leak",
            expr := (((v "rehash_stage").eq (.int 2)).and (v "unpin_done")).implies
              ((v "gcht_cursors").eq (.int 0)) } ],
      QntSpec.addActions
        [ { name := "rehash_load_flags",
            guards := [(v "rehash_stage").eq (.int 0)],
            updates :=
              [ ("rehash_snap_cursors", v "gcht_cursors"),
                ("rehash_stage", .int 1) ] },
          { name := "cursor_unpin_step",
            guards := [(v "unpin_done").not, (v "gcht_cursors").gt (.int 0)],
            updates :=
              [ ("gcht_cursors", (v "gcht_cursors").sub (.int 1)),
                ("unpin_done", .bool true) ] },
          { name := "rehash_clear_flags",
            guards := [(v "rehash_stage").eq (.int 1)],
            updates :=
              [ ("gcht_rehashing", QntExpr.ite casOk (.bool false) (v "gcht_rehashing")),
                ("gcht_cursors", v "gcht_cursors"),
                ("rehash_stage", QntExpr.ite casOk (.int 2) (.int 0)) ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "gcht_rehashing", ty := .bool, init := .bool true },
          { name := "gcht_cursors", ty := .int, init := .int 1 },
          { name := "rehash_snap_cursors", ty := .int, init := .int 1 },
          { name := "rehash_stage", ty := .int, init := .int 0 },
          { name := "unpin_done", ty := .bool, init := .bool false } ] ]

structure PermAllocStillRcSuite where
  base : Unit := ()

instance : C4Dispatch PermAllocStillRcSuite where
  precedence _ :=
    [ "GchtClearCasLayer",
      "StillObjectRefcountLayer",
      "GlobalVarUniqueLayer",
      "PermBumpAllocLayer" ]

def permAllocStillRcPositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("PermBumpAllocLayer", permBumpAllocLayer),
      ("GlobalVarUniqueLayer", globalVarUniqueLayer),
      ("StillObjectRefcountLayer", stillObjectRefcountLayer),
      ("GchtClearCasLayer", gchtClearCasLayer) ]
    ({} : PermAllocStillRcSuite)
    (QntSpec.empty "perm_alloc_and_still_rc_contracts")

def negPermAllocUnlocked : QntSpec :=
  QntSpec.deriveMutant permAllocStillRcPositiveSpec "neg_perm_alloc_unlocked"
    [ QntSpec.dropActionGuard "a1_begin" 1,
      QntSpec.dropActionGuard "a2_begin" 1 ]

def negGloVarUnlocked : QntSpec :=
  QntSpec.deriveMutant permAllocStillRcPositiveSpec "neg_glo_var_unlocked"
    [ QntSpec.dropActionGuard "g1_check" 1,
      QntSpec.dropActionGuard "g2_check" 1 ]

def negStillRcNonatomic : QntSpec :=
  QntSpec.deriveMutant permAllocStillRcPositiveSpec "neg_still_rc_nonatomic"
    [ QntSpec.replaceActionUpdate "still_rc_inc_commit" "still_rc"
        ((v "rc_inc_snap").add (.int 1)),
      QntSpec.replaceActionUpdate "still_rc_dec_commit" "still_rc"
        ((v "rc_dec_snap").sub (.int 1)) ]

def negGchtClearNoncas : QntSpec :=
  QntSpec.deriveMutant permAllocStillRcPositiveSpec "neg_gcht_clear_noncas"
    [ QntSpec.replaceActionUpdate "rehash_clear_flags" "gcht_rehashing" (.bool false),
      QntSpec.replaceActionUpdate "rehash_clear_flags" "gcht_cursors" (v "rehash_snap_cursors"),
      QntSpec.replaceActionUpdate "rehash_clear_flags" "rehash_stage" (.int 2) ]

theorem permAllocStillRc_mutants_preserve_oracle :
    (negPermAllocUnlocked.vars = permAllocStillRcPositiveSpec.vars ∧
      negPermAllocUnlocked.invariants = permAllocStillRcPositiveSpec.invariants) ∧
    (negGloVarUnlocked.vars = permAllocStillRcPositiveSpec.vars ∧
      negGloVarUnlocked.invariants = permAllocStillRcPositiveSpec.invariants) ∧
    (negStillRcNonatomic.vars = permAllocStillRcPositiveSpec.vars ∧
      negStillRcNonatomic.invariants = permAllocStillRcPositiveSpec.invariants) ∧
    (negGchtClearNoncas.vars = permAllocStillRcPositiveSpec.vars ∧
      negGchtClearNoncas.invariants = permAllocStillRcPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem permAllocStillRc_frame_disjoint_and_total :
    (∀ act ∈ permAllocStillRcPositiveSpec.actions, ∀ s ∈ permAllocStillRcPositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ permAllocStillRcPositiveSpec.actions, ∀ s ∈ permAllocStillRcPositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ permAllocStillRcPositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates permAllocStillRcPositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars permAllocStillRcPositiveSpec act s hv⟩

def permAllocStillRcProjection :
    BoundedQuintProjection RefcountState RefcountEffect where
  protocol := refcountReclamationProtocol
  positiveSpec := permAllocStillRcPositiveSpec
  mutants :=
    [ negPermAllocUnlocked,
      negGloVarUnlocked,
      negStillRcNonatomic,
      negGchtClearNoncas ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialMemSymkeyDeq.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit permanent allocator, global-variable publication, still-object\n" ++
    "// atomic refcount, and GCHT rehash-clear CAS with 4 zero-sed POO mutants."

/-! ## 2. `symkey_intern_and_snapshot_contracts` (2 POO Layers + 3 Zero-`sed` Mutants) -/

def symkeyInternLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_symkey_unique",
            expr := (((v "s1_stage").eq (.int 2)).and ((v "s2_stage").eq (.int 2))).implies
              (((v "s1_sym").eq (v "s2_sym")).and ((v "s1_sym").ne (.int 0))) } ],
      QntSpec.addActions
        [ { name := "s1_lookup",
            guards := [(v "s1_stage").eq (.int 0), (v "sym_lock").eq (.str "none")],
            updates :=
              [ ("sym_lock",
                  QntExpr.ite ((v "sym_table_entry").eq (.int 0)) (.str "s1") (v "sym_lock")),
                ("s1_sym", v "sym_table_entry"),
                ("s1_stage", QntExpr.ite ((v "sym_table_entry").eq (.int 0)) (.int 1) (.int 2)) ] },
          { name := "s1_insert",
            guards := [(v "s1_stage").eq (.int 1)],
            updates :=
              [ ("sym_table_entry", .int 1),
                ("s1_sym", .int 1),
                ("sym_lock",
                  QntExpr.ite ((v "sym_lock").eq (.str "s1")) (.str "none") (v "sym_lock")),
                ("s1_stage", .int 2),
                ("sym_fold_missed",
                  (v "sym_fold_missed").or ((v "sym_fold_stage").eq (.int 1))) ] },
          { name := "s2_lookup",
            guards := [(v "s2_stage").eq (.int 0), (v "sym_lock").eq (.str "none")],
            updates :=
              [ ("sym_lock",
                  QntExpr.ite ((v "sym_table_entry").eq (.int 0)) (.str "s2") (v "sym_lock")),
                ("s2_sym", v "sym_table_entry"),
                ("s2_stage", QntExpr.ite ((v "sym_table_entry").eq (.int 0)) (.int 1) (.int 2)) ] },
          { name := "s2_insert",
            guards := [(v "s2_stage").eq (.int 1)],
            updates :=
              [ ("sym_table_entry", .int 2),
                ("s2_sym", .int 2),
                ("sym_lock",
                  QntExpr.ite ((v "sym_lock").eq (.str "s2")) (.str "none") (v "sym_lock")),
                ("s2_stage", .int 2) ] } ],
      QntSpec.addVars
        [ { name := "sym_table_entry", ty := .int, init := .int 0 },
          { name := "sym_lock", ty := .str, init := .str "none" },
          { name := "s1_stage", ty := .int, init := .int 0 },
          { name := "s2_stage", ty := .int, init := .int 0 },
          { name := "s1_sym", ty := .int, init := .int 0 },
          { name := "s2_sym", ty := .int, init := .int 0 } ] ]

def symkeySnapshotFoldlLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_symkey_foldl_no_missed",
            expr := (v "sym_fold_missed").not },
          { name := "inv_symkey_snapshot_converges",
            expr := (v "sym_fold_stage").ne (.int 5) } ],
      QntSpec.addActions
        [ { name := "sym_fold_begin",
            guards := [(v "sym_fold_stage").eq (.int 0)],
            updates := [("sym_fold_stage", .int 2)] },
          { name := "sym_fold_capture",
            guards := [((v "sym_fold_stage").eq (.int 2)).or ((v "sym_fold_stage").eq (.int 3))],
            updates :=
              [ ("sym_fold_stage",
                  QntExpr.ite ((v "sym_fold_stage").eq (.int 2)) (.int 3) (.int 4)) ] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "sym_fold_stage", ty := .int, init := .int 0 },
          { name := "sym_fold_missed", ty := .bool, init := .bool false } ] ]

structure SymkeyInternSnapshotSuite where
  base : Unit := ()

instance : C4Dispatch SymkeyInternSnapshotSuite where
  precedence _ := ["SymkeySnapshotFoldlLayer", "SymkeyInternLayer"]

def symkeyInternSnapshotPositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("SymkeyInternLayer", symkeyInternLayer),
      ("SymkeySnapshotFoldlLayer", symkeySnapshotFoldlLayer) ]
    ({} : SymkeyInternSnapshotSuite)
    (QntSpec.empty "symkey_intern_and_snapshot_contracts")

def negSymkeyUnlocked : QntSpec :=
  QntSpec.deriveMutant symkeyInternSnapshotPositiveSpec "neg_symkey_unlocked"
    [ QntSpec.dropActionGuard "s1_lookup" 1,
      QntSpec.dropActionGuard "s2_lookup" 1 ]

def negSymkeyFoldlUnlocked : QntSpec :=
  QntSpec.deriveMutant symkeyInternSnapshotPositiveSpec "neg_symkey_foldl_unlocked"
    [ QntSpec.replaceActionUpdate "sym_fold_begin" "sym_fold_stage" (.int 1) ]

def negSymkeyExactFitLivelock : QntSpec :=
  QntSpec.deriveMutant symkeyInternSnapshotPositiveSpec "neg_symkey_exact_fit_livelock"
    [ QntSpec.replaceActionUpdate "sym_fold_capture" "sym_fold_stage"
        (QntExpr.ite ((v "sym_fold_stage").eq (.int 2)) (.int 3) (.int 5)) ]

theorem symkeyInternSnapshot_mutants_preserve_oracle :
    (negSymkeyUnlocked.vars = symkeyInternSnapshotPositiveSpec.vars ∧
      negSymkeyUnlocked.invariants = symkeyInternSnapshotPositiveSpec.invariants) ∧
    (negSymkeyFoldlUnlocked.vars = symkeyInternSnapshotPositiveSpec.vars ∧
      negSymkeyFoldlUnlocked.invariants = symkeyInternSnapshotPositiveSpec.invariants) ∧
    (negSymkeyExactFitLivelock.vars = symkeyInternSnapshotPositiveSpec.vars ∧
      negSymkeyExactFitLivelock.invariants = symkeyInternSnapshotPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem symkeyInternSnapshot_frame_disjoint_and_total :
    (∀ act ∈ symkeyInternSnapshotPositiveSpec.actions, ∀ s ∈ symkeyInternSnapshotPositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ symkeyInternSnapshotPositiveSpec.actions, ∀ s ∈ symkeyInternSnapshotPositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ symkeyInternSnapshotPositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates symkeyInternSnapshotPositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars symkeyInternSnapshotPositiveSpec act s hv⟩

def symkeyInternSnapshotProjection :
    BoundedQuintProjection PublicationState PublicationEffect where
  protocol := monotonicPublicationProtocol
  positiveSpec := symkeyInternSnapshotPositiveSpec
  mutants :=
    [ negSymkeyUnlocked,
      negSymkeyFoldlUnlocked,
      negSymkeyExactFitLivelock ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialMemSymkeyDeq.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit symbol/keyword interning uniqueness, lock-free snapshot foldl,\n" ++
    "// and geometric headroom convergence with 3 zero-sed POO mutants."

/-! ## 3. `processor_deq_and_start_on_interleaving` (2 POO Layers + 3 Zero-`sed` Mutants) -/

private def nextSlotName (k : Nat) : String := s!"deq_next_{k}"
private def prevSlotName (k : Nat) : String := s!"deq_prev_{k}"
private def procStateName (p : Nat) : String := s!"proc_state_{p}"
private def claimedName (p : Nat) : String := s!"sleep_claimed_{p}"

private def nextAt (i : QntExpr) : QntExpr :=
  QntExpr.ite (i.eq (.int 0)) (v "deq_next_0")
    (QntExpr.ite (i.eq (.int 1)) (v "deq_next_1")
      (QntExpr.ite (i.eq (.int 2)) (v "deq_next_2") (v "deq_next_3")))

private def prevAt (i : QntExpr) : QntExpr :=
  QntExpr.ite (i.eq (.int 0)) (v "deq_prev_0")
    (QntExpr.ite (i.eq (.int 1)) (v "deq_prev_1")
      (QntExpr.ite (i.eq (.int 2)) (v "deq_prev_2") (v "deq_prev_3")))

private def claimedAt (p : QntExpr) : QntExpr :=
  QntExpr.ite (p.eq (.int 1)) (v "sleep_claimed_1")
    (QntExpr.ite (p.eq (.int 2)) (v "sleep_claimed_2") (v "sleep_claimed_3"))

private def ringContains (target : Int) : QntExpr :=
  let n1 := v "deq_next_0"
  let n2 := nextAt n1
  let n3 := nextAt n2
  (n1.eq (.int target)).or
    ((((n1.ne (.int 0)).and (n2.eq (.int target)))).or
      (((n1.ne (.int 0)).and ((n2.ne (.int 0)).and (n3.eq (.int target))))))

private def removeRingUpdates (x : QntExpr) (resetLinks : Bool) : List (String × QntExpr) :=
  let nx := nextAt x
  let pv := prevAt x
  let updNext (k : Nat) : String × QntExpr :=
    let base := QntExpr.ite (pv.eq (.int k)) nx (v (nextSlotName k))
    (nextSlotName k,
      if resetLinks then QntExpr.ite (x.eq (.int k)) (.int k) base else base)
  let updPrev (k : Nat) : String × QntExpr :=
    let base := QntExpr.ite (nx.eq (.int k)) pv (v (prevSlotName k))
    (prevSlotName k,
      if resetLinks then QntExpr.ite (x.eq (.int k)) (.int k) base else base)
  [ updNext 0, updNext 1, updNext 2, updNext 3,
    updPrev 0, updPrev 1, updPrev 2, updPrev 3 ]

private def insertTailUpdates (p : Nat) : List (String × QntExpr) :=
  let last := v "deq_prev_0"
  let updNext (k : Nat) : String × QntExpr :=
    (nextSlotName k,
      if k == p then .int 0
      else QntExpr.ite (last.eq (.int k)) (.int p) (v (nextSlotName k)))
  let updPrev (k : Nat) : String × QntExpr :=
    (prevSlotName k,
      if k == 0 then .int p
      else if k == p then last
      else v (prevSlotName k))
  [ updNext 0, updNext 1, updNext 2, updNext 3,
    updPrev 0, updPrev 1, updPrev 2, updPrev 3 ]

private def markHeadWokenUpdates (h : QntExpr) : List (String × QntExpr) :=
  let upd (p : Nat) : String × QntExpr :=
    let st := v (procStateName p)
    (procStateName p,
      QntExpr.ite ((h.eq (.int p)).and (st.eq (.str "sleeping_in_deq")))
        (.str "woken_pending_exit") st)
  [upd 1, upd 2, upd 3]

private def markHeadClaimedUpdates (h : QntExpr) : List (String × QntExpr) :=
  let upd (p : Nat) : String × QntExpr :=
    (claimedName p, QntExpr.ite (h.eq (.int p)) (.bool true) (v (claimedName p)))
  [upd 1, upd 2, upd 3]

private def waitEnterAction (p : Nat) : QntAction :=
  { name := s!"wait_enter_p{p}",
    guards := [(v (procStateName p)).eq (.str "running")],
    updates :=
      insertTailUpdates p ++
        [ (procStateName p, .str "sleeping_in_deq"),
          (claimedName p, .bool false) ] }

private def waitAbortAction (p : Nat) : QntAction :=
  { name := s!"wait_abort_p{p}",
    guards := [],
    updates :=
      removeRingUpdates (.int p) true ++
        [ (procStateName p,
            QntExpr.ite ((v (procStateName p)).eq (.str "sleeping_in_deq"))
              (.str "woken_pending_exit") (v (procStateName p))) ] }

private def waitExitAction (p : Nat) : QntAction :=
  { name := s!"wait_exit_p{p}",
    guards :=
      [ ((v (procStateName p)).eq (.str "sleeping_in_deq")).or
          ((v (procStateName p)).eq (.str "woken_pending_exit")) ],
    updates :=
      removeRingUpdates (.int p) true ++
        [ (procStateName p, .str "running") ] }

private def invBijectionNode (u : Nat) : QntExpr :=
  ((nextAt (v (prevSlotName u))).eq (.int u)).and
    ((prevAt (v (nextSlotName u))).eq (.int u))

private def invWaitingProc (p : Nat) : QntExpr :=
  QntExpr.ite ((v (procStateName p)).eq (.str "sleeping_in_deq"))
    (ringContains p)
    (((ringContains p).not).and
      (((v (nextSlotName p)).eq (.int p)).and ((v (prevSlotName p)).eq (.int p))))

def processorDeqRingLayer : QntSpec.Mixin :=
  let h := v "deq_next_0"
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_ring_bijection",
            expr := (invBijectionNode 0).and
              ((invBijectionNode 1).and ((invBijectionNode 2).and (invBijectionNode 3))) },
          { name := "inv_waiting_exact",
            expr := (invWaitingProc 1).and ((invWaitingProc 2).and (invWaitingProc 3)) },
          { name := "inv_no_duplicate_wake",
            expr := (v "dup_wake_fault").not } ],
      QntSpec.addActions
        [ waitEnterAction 1, waitEnterAction 2, waitEnterAction 3,
          waitAbortAction 1, waitAbortAction 2, waitAbortAction 3,
          waitExitAction 1, waitExitAction 2, waitExitAction 3,
          { name := "claim_idle_head",
            guards := [h.ne (.int 0)],
            updates := removeRingUpdates h true ++ markHeadWokenUpdates h },
          { name := "wakeup_one",
            guards := [h.ne (.int 0)],
            updates :=
              removeRingUpdates h true ++
                markHeadWokenUpdates h ++
                [ ("dup_wake_fault", (v "dup_wake_fault").or (claimedAt h)) ] ++
                markHeadClaimedUpdates h } ],
      QntSpec.addVars
        [ { name := "deq_next_0", ty := .int, init := .int 0 },
          { name := "deq_next_1", ty := .int, init := .int 1 },
          { name := "deq_next_2", ty := .int, init := .int 2 },
          { name := "deq_next_3", ty := .int, init := .int 3 },
          { name := "deq_prev_0", ty := .int, init := .int 0 },
          { name := "deq_prev_1", ty := .int, init := .int 1 },
          { name := "deq_prev_2", ty := .int, init := .int 2 },
          { name := "deq_prev_3", ty := .int, init := .int 3 },
          { name := "proc_state_1", ty := .str, init := .str "running" },
          { name := "proc_state_2", ty := .str, init := .str "running" },
          { name := "proc_state_3", ty := .str, init := .str "running" },
          { name := "sleep_claimed_1", ty := .bool, init := .bool false },
          { name := "sleep_claimed_2", ty := .bool, init := .bool false },
          { name := "sleep_claimed_3", ty := .bool, init := .bool false },
          { name := "dup_wake_fault", ty := .bool, init := .bool false } ] ]

def threadStartOnBtqLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_btq_race",
            expr := (v "btq_race_fault").not } ],
      QntSpec.addActions
        [ { name := "p1_sched_btq_enter",
            guards := [(v "p1_btq_lock").not],
            updates := [("p1_btq_lock", .bool true), ("p1_sched_in_btq", .bool true)] },
          { name := "p1_sched_btq_exit",
            guards := [v "p1_sched_in_btq"],
            updates := [("p1_btq_lock", .bool false), ("p1_sched_in_btq", .bool false)] },
          { name := "thread_start_on_p1",
            guards := [(v "p1_btq_lock").not],
            updates := [("btq_race_fault", (v "btq_race_fault").or (v "p1_sched_in_btq"))] },
          { name := "stutter", guards := [], updates := [] } ],
      QntSpec.addVars
        [ { name := "p1_btq_lock", ty := .bool, init := .bool false },
          { name := "p1_sched_in_btq", ty := .bool, init := .bool false },
          { name := "btq_race_fault", ty := .bool, init := .bool false } ] ]

structure ProcessorDeqStartOnSuite where
  base : Unit := ()

instance : C4Dispatch ProcessorDeqStartOnSuite where
  precedence _ := ["ThreadStartOnBtqLayer", "ProcessorDeqRingLayer"]

def processorDeqStartOnPositiveSpec : QntSpec :=
  composeSpecByC4
    [ ("ProcessorDeqRingLayer", processorDeqRingLayer),
      ("ThreadStartOnBtqLayer", threadStartOnBtqLayer) ]
    ({} : ProcessorDeqStartOnSuite)
    (QntSpec.empty "processor_deq_and_start_on_interleaving")

private def staleRemoveMixins (actName : String) (x : QntExpr) : List QntSpec.Mixin :=
  (removeRingUpdates x false).map (fun (k, rhs) => QntSpec.replaceActionUpdate actName k rhs)

def negDeqStaleLinks : QntSpec :=
  QntSpec.deriveMutant processorDeqStartOnPositiveSpec "neg_deq_stale_links"
    (staleRemoveMixins "wait_abort_p1" (.int 1) ++
     staleRemoveMixins "wait_abort_p2" (.int 2) ++
     staleRemoveMixins "wait_abort_p3" (.int 3) ++
     staleRemoveMixins "wait_exit_p1" (.int 1) ++
     staleRemoveMixins "wait_exit_p2" (.int 2) ++
     staleRemoveMixins "wait_exit_p3" (.int 3) ++
     staleRemoveMixins "claim_idle_head" (v "deq_next_0") ++
     staleRemoveMixins "wakeup_one" (v "deq_next_0"))

def negWakeupOneToctou : QntSpec :=
  let keepRing : List QntSpec.Mixin :=
    [0, 1, 2, 3].flatMap fun k =>
      [ QntSpec.replaceActionUpdate "wakeup_one" (nextSlotName k) (v (nextSlotName k)),
        QntSpec.replaceActionUpdate "wakeup_one" (prevSlotName k) (v (prevSlotName k)) ]
  let keepStates : List QntSpec.Mixin :=
    [1, 2, 3].map fun p =>
      QntSpec.replaceActionUpdate "wakeup_one" (procStateName p) (v (procStateName p))
  QntSpec.deriveMutant processorDeqStartOnPositiveSpec "neg_wakeup_one_toctou"
    (keepRing ++ keepStates)

def negStartOnUnlockedBtq : QntSpec :=
  QntSpec.deriveMutant processorDeqStartOnPositiveSpec "neg_start_on_unlocked_btq"
    [ QntSpec.dropActionGuard "thread_start_on_p1" 0 ]

private theorem staleRemoveMixins_oraclePreserving (actName : String) (x : QntExpr) :
    ∀ m ∈ staleRemoveMixins actName x, QntSpec.OraclePreserving m := by
  intro m hm
  unfold staleRemoveMixins at hm
  rw [List.mem_map] at hm
  rcases hm with ⟨⟨k, rhs⟩, _, rfl⟩
  exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem processorDeqStartOn_mutants_preserve_oracle :
    (negDeqStaleLinks.vars = processorDeqStartOnPositiveSpec.vars ∧
      negDeqStaleLinks.invariants = processorDeqStartOnPositiveSpec.invariants) ∧
    (negWakeupOneToctou.vars = processorDeqStartOnPositiveSpec.vars ∧
      negWakeupOneToctou.invariants = processorDeqStartOnPositiveSpec.invariants) ∧
    (negStartOnUnlockedBtq.vars = processorDeqStartOnPositiveSpec.vars ∧
      negStartOnUnlockedBtq.invariants = processorDeqStartOnPositiveSpec.invariants) := by
  refine ⟨?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_append] at hm
    rcases hm with (((((((h | h) | h) | h) | h) | h) | h) | h) <;>
      exact staleRemoveMixins_oraclePreserving _ _ _ h
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨k, _, h | h⟩ | ⟨p, _, rfl⟩
    · subst h; exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · subst h; exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
    · exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _

theorem processorDeqStartOn_frame_disjoint_and_total :
    (∀ act ∈ processorDeqStartOnPositiveSpec.actions, ∀ s ∈ processorDeqStartOnPositiveSpec.frameVars act, s ∉ act.updatedVars) ∧
    (∀ act ∈ processorDeqStartOnPositiveSpec.actions, ∀ s ∈ processorDeqStartOnPositiveSpec.vars,
      s.name ∈ act.updatedVars ∨ s.name ∈ processorDeqStartOnPositiveSpec.frameVars act) :=
  ⟨fun act _ s hv => frameVars_disjoint_updates processorDeqStartOnPositiveSpec act s hv,
   fun act _ s hv => frameVars_cover_all_vars processorDeqStartOnPositiveSpec act s hv⟩

def processorDeqStartOnProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := processorDeqStartOnPositiveSpec
  mutants :=
    [ negDeqStaleLinks,
      negWakeupOneToctou,
      negStartOnUnlockedBtq ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialMemSymkeyDeq.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit 4-node concrete intrusive `vm.processor-deq` ring bijection,\n" ++
    "// atomic wakeup pop, and `##thread-start-on!` BTQ lock with 3 zero-sed POO mutants."

end Gambit.Common.PooQuintOfficialMemSymkeyDeq
