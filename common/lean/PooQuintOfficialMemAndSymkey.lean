import PooQuintTraits

/-!
  POO-Managed Official Gambit Permanent Allocator / Still-RC / GCHT Clear and
  Symkey Intern & Snapshot Specifications.

  Provides two `official-gambit/quint/` specifications on `LeanPoo.Quint`:
  1. `perm_alloc_and_still_rc_contracts`: permanent bump allocator lock, unique
     global-var publication, atomic still-object refcount, and CAS GCHT rehash-clear
     (4 POO mutants).
  2. `symkey_intern_and_snapshot_contracts`: symbol/keyword intern lock, lock-free
     snapshot foldl, and geometric headroom convergence (3 POO mutants).
-/

namespace Gambit.Common.PooQuintOfficialMemAndSymkey

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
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
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialMemAndSymkey.lean`\n" ++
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
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintOfficialMemAndSymkey.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit symbol/keyword interning uniqueness, lock-free snapshot foldl,\n" ++
    "// and geometric headroom convergence with 3 zero-sed POO mutants."

end Gambit.Common.PooQuintOfficialMemAndSymkey
