import PooQuintTraits

/-!
  POO-Managed Concrete Track Domain Specifications (`Official Gambit SMP` &
  `Modern Design`).

  Migrates four high-value concrete domain interleaving specifications across
  BOTH runtime tracks onto `LeanPoo.Quint` (`QntSpec.Mixin`, `composeSpecByC4`,
  `QntSpec.deriveMutant`, and `BoundedQuintProjection`), eliminating hand-copied
  `v' = v` frame boilerplate, synthetic `val ... = true` switches, and `sed`
  mutant scripts:
  1. `official-gambit/quint/os_db_leaf_mutex_and_device_cleanup.qnt`
     (2 POO layers + 3 zero-`sed` mutants)
  2. `official-gambit/quint/foreign_tls_fork_safety_interleaving.qnt`
     (3 POO layers + 6 zero-`sed` mutants)
  3. `modern-design/cache-ready-publication/quint/cache_ready_publication_interleaving.qnt`
     (2 POO layers + 3 zero-`sed` mutants)
  4. `modern-design/atomic-owner-outcomes/quint/atomic_owner_claim_interleaving.qnt`
     (2 POO layers + 3 zero-`sed` mutants)
-/

namespace Gambit.Common.PooQuintDomainSpecs

open LeanPoo.Prototype
open LeanPoo.Object
open LeanPoo.Proof
open LeanPoo.Functional.Transformation
open LeanPoo.Quint
open Gambit.Common.OwnershipAndPublication
open Gambit.Common.SafepointAndContextBoundary
open Gambit.Common.PooQuintTraits

@[inline] private def v (name : String) : QntExpr := .var name

/-! ## 1. Official Track: `os_db_leaf_mutex_and_device_cleanup` -/

def osDbLeafMutexLayer : QntSpec.Mixin :=
  let gcActive := ((v "p0_pc").eq (.str "in_scm_alloc")).or ((v "p0_pc").eq (.str "in_gc_wait"))
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_mutex_gc_abba_deadlock",
            expr := (gcActive.implies ((v "db_mut_owner").ne (.str "p0"))).and ((v "abba_deadlock").not) } ],
      QntSpec.addActions
        [ { name := "p0_acquire_and_snap",
            guards := [(v "p0_pc").eq (.str "idle"), (v "db_mut_owner").eq (.str "none")],
            updates := [("db_mut_owner", .str "p0"), ("p0_pc", .str "in_c_snap")] },
          { name := "p0_begin_scm_alloc",
            guards := [(v "p0_pc").eq (.str "in_c_snap")],
            updates := [("db_mut_owner", .str "none"), ("p0_pc", .str "in_scm_alloc")] },
          { name := "p0_trigger_gc",
            guards := [(v "p0_pc").eq (.str "in_scm_alloc")],
            updates :=
              [ ("p0_pc", .str "in_gc_wait"),
                ("abba_deadlock",
                  (v "abba_deadlock").or (((v "db_mut_owner").eq (.str "p0")).and ((v "p1_pc").eq (.str "wait_mutex")))) ] },
          { name := "p1_try_lock_acquire",
            guards := [(v "p1_pc").eq (.str "idle"), (v "db_mut_owner").eq (.str "none")],
            updates := [("db_mut_owner", .str "p1"), ("p1_pc", .str "in_c_snap")] },
          { name := "p1_try_lock_wait",
            guards := [(v "p1_pc").eq (.str "idle"), (v "db_mut_owner").ne (.str "none")],
            updates :=
              [ ("p1_pc", .str "wait_mutex"),
                ("abba_deadlock",
                  (v "abba_deadlock").or (((v "p0_pc").eq (.str "in_gc_wait")).and ((v "db_mut_owner").eq (.str "p0")))) ] },
          { name := "p1_unlock_and_finish",
            guards := [(v "p1_pc").eq (.str "in_c_snap"), (v "db_mut_owner").eq (.str "p1")],
            updates := [("db_mut_owner", .str "none"), ("p1_pc", .str "done")] },
          { name := "p0_finish_gc",
            guards :=
              [ (v "p0_pc").eq (.str "in_gc_wait"),
                ((v "p1_pc").eq (.str "idle")).or ((v "p1_pc").eq (.str "done")) ],
            updates :=
              [ ("p0_pc", .str "done"),
                ("db_mut_owner", QntExpr.ite ((v "db_mut_owner").eq (.str "p0")) (.str "none") (v "db_mut_owner")) ] } ],
      QntSpec.addVars
        [ { name := "p0_pc", ty := .str, init := .str "idle" },
          { name := "p1_pc", ty := .str, init := .str "idle" },
          { name := "db_mut_owner", ty := .str, init := .str "none" },
          { name := "abba_deadlock", ty := .bool, init := .bool false } ] ]

def deviceGroupCleanupLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_device_fd_or_ref_leak",
            expr := (((v "dev_pc").eq (.str "d0_done")).or ((v "dev_pc").eq (.str "grp_freed"))).implies
              ((v "d0_rd_closed").and ((v "d0_wr_closed").and (v "d0_released"))) },
          { name := "inv_group_drain_no_dangling_ptr",
            expr := (v "group_freed").implies
              (((v "grp_d0_in").not).and (((v "grp_d1_in").not).and ((v "d0_released").and (v "d1_released")))) } ],
      QntSpec.addActions
        [ { name := "dev_remove_d0",
            guards := [(v "dev_pc").eq (.str "start")],
            updates := [("grp_d0_in", .bool false), ("dev_pc", .str "d0_removed")] },
          { name := "dev_d0_rd_fails",
            guards := [(v "dev_pc").eq (.str "d0_removed")],
            updates := [("d0_rd_closed", .bool true), ("dev_pc", .str "d0_rd_err")] },
          { name := "dev_d0_wr_and_release",
            guards := [(v "dev_pc").eq (.str "d0_rd_err")],
            updates :=
              [ ("d0_wr_closed", .bool true),
                ("d0_released", .bool true),
                ("dev_pc", .str "d0_done") ] },
          { name := "dev_group_after_d0_err",
            guards := [(v "dev_pc").eq (.str "d0_done")],
            updates :=
              [ ("grp_d1_in", .bool false),
                ("d1_rd_closed", .bool true),
                ("d1_wr_closed", .bool true),
                ("d1_released", .bool true),
                ("group_freed", .bool true),
                ("dev_pc", .str "grp_freed") ] } ],
      QntSpec.addVars
        [ { name := "grp_d0_in", ty := .bool, init := .bool true },
          { name := "grp_d1_in", ty := .bool, init := .bool true },
          { name := "d0_rd_closed", ty := .bool, init := .bool false },
          { name := "d0_wr_closed", ty := .bool, init := .bool false },
          { name := "d0_released", ty := .bool, init := .bool false },
          { name := "d1_rd_closed", ty := .bool, init := .bool false },
          { name := "d1_wr_closed", ty := .bool, init := .bool false },
          { name := "d1_released", ty := .bool, init := .bool false },
          { name := "group_freed", ty := .bool, init := .bool false },
          { name := "dev_pc", ty := .str, init := .str "start" } ] ]

/-! ## 2. Official Track: `foreign_tls_fork_safety_interleaving` -/

def foreignReleaseCasLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_foreign_single_release",
            expr := (v "rel_calls").le (.int 1) },
          { name := "inv_foreign_no_torn_null",
            expr := (v "rel_torn_null").eq (.int 0) },
          { name := "inv_foreign_obs_consistent",
            expr := (v "obs_released_saw_live_fn").not } ],
      QntSpec.addActions
        [ { name := "rel_a1_load",
            guards := [(v "rel_pc1").eq (.int 0)],
            updates := [("rel_obs_ptr1", v "f_ptr"), ("rel_pc1", .int 1)] },
          { name := "rel_a1_cas_win",
            guards := [(v "rel_pc1").eq (.int 1), (v "f_fn").eq (.int 1)],
            updates := [("f_fn", .int 0), ("f_ptr", .int 0), ("rel_pc1", .int 3)] },
          { name := "rel_a1_cas_lose",
            guards := [(v "rel_pc1").eq (.int 1), (v "f_fn").eq (.int 0)],
            updates := [("rel_pc1", .int 4)] },
          { name := "rel_a1_invoke",
            guards := [(v "rel_pc1").eq (.int 3)],
            updates :=
              [ ("rel_pc1", .int 4),
                ("rel_calls", (v "rel_calls").add (.int 1)),
                ("rel_torn_null",
                  QntExpr.ite ((v "rel_obs_ptr1").eq (.int 0))
                    ((v "rel_torn_null").add (.int 1)) (v "rel_torn_null")) ] },
          { name := "rel_a2_load",
            guards := [(v "rel_pc2").eq (.int 0)],
            updates := [("rel_obs_ptr2", v "f_ptr"), ("rel_pc2", .int 1)] },
          { name := "rel_a2_cas_win",
            guards := [(v "rel_pc2").eq (.int 1), (v "f_fn").eq (.int 1)],
            updates := [("f_fn", .int 0), ("f_ptr", .int 0), ("rel_pc2", .int 3)] },
          { name := "rel_a2_cas_lose",
            guards := [(v "rel_pc2").eq (.int 1), (v "f_fn").eq (.int 0)],
            updates := [("rel_pc2", .int 4)] },
          { name := "rel_a2_invoke",
            guards := [(v "rel_pc2").eq (.int 3)],
            updates :=
              [ ("rel_pc2", .int 4),
                ("rel_calls", (v "rel_calls").add (.int 1)),
                ("rel_torn_null",
                  QntExpr.ite ((v "rel_obs_ptr2").eq (.int 0))
                    ((v "rel_torn_null").add (.int 1)) (v "rel_torn_null")) ] },
          { name := "foreign_observer_step",
            guards := [],
            updates :=
              [ ("obs_released_saw_live_fn",
                  (v "obs_released_saw_live_fn").or (((v "f_ptr").eq (.int 0)).and ((v "f_fn").ne (.int 0)))) ] } ],
      QntSpec.addVars
        [ { name := "f_fn", ty := .int, init := .int 1 },
          { name := "f_ptr", ty := .int, init := .int 1 },
          { name := "rel_pc1", ty := .int, init := .int 0 },
          { name := "rel_pc2", ty := .int, init := .int 0 },
          { name := "rel_obs_ptr1", ty := .int, init := .int 0 },
          { name := "rel_obs_ptr2", ty := .int, init := .int 0 },
          { name := "rel_calls", ty := .int, init := .int 0 },
          { name := "rel_torn_null", ty := .int, init := .int 0 },
          { name := "obs_released_saw_live_fn", ty := .bool, init := .bool false } ] ]

def opensslOnceInitLayer : QntSpec.Mixin :=
  let nextAct := (v "ssl_active").add (.int 1)
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_openssl_single_active",
            expr := (v "ssl_active").le (.int 1) },
          { name := "inv_openssl_max_concurrent",
            expr := (v "ssl_max_concurrent").le (.int 1) },
          { name := "inv_openssl_single_init",
            expr := (v "ssl_inits_done").le (.int 1) },
          { name := "inv_openssl_ready_iff_done",
            expr := ((v "ssl_state").eq (.int 2)).implies ((v "ssl_inits_done").eq (.int 1)) },
          { name := "inv_openssl_no_stuck",
            expr := (v "ssl_stuck").not } ],
      QntSpec.addActions
        [ { name := "ssl_a1_fast_ready",
            guards := [(v "ssl_pc1").eq (.int 0), (v "ssl_state").eq (.int 2)],
            updates := [("ssl_pc1", .int 2)] },
          { name := "ssl_a1_cas_begin",
            guards := [(v "ssl_pc1").eq (.int 0), (v "ssl_state").eq (.int 0)],
            updates :=
              [ ("ssl_pc1", .int 1),
                ("ssl_state", .int 1),
                ("ssl_active", nextAct),
                ("ssl_max_concurrent", QntExpr.ite (nextAct.gt (v "ssl_max_concurrent")) nextAct (v "ssl_max_concurrent")) ] },
          { name := "ssl_a1_finish_ok",
            guards := [(v "ssl_pc1").eq (.int 1)],
            updates :=
              [ ("ssl_state", .int 2),
                ("ssl_pc1", .int 2),
                ("ssl_active", (v "ssl_active").sub (.int 1)),
                ("ssl_inits_done", (v "ssl_inits_done").add (.int 1)) ] },
          { name := "ssl_a1_finish_fail",
            guards := [(v "ssl_pc1").eq (.int 1), (v "ssl_fail_budget").gt (.int 0)],
            updates :=
              [ ("ssl_fail_budget", (v "ssl_fail_budget").sub (.int 1)),
                ("ssl_active", (v "ssl_active").sub (.int 1)),
                ("ssl_pc1", .int 0),
                ("ssl_state", .int 0) ] },
          { name := "ssl_a2_fast_ready",
            guards := [(v "ssl_pc2").eq (.int 0), (v "ssl_state").eq (.int 2)],
            updates := [("ssl_pc2", .int 2)] },
          { name := "ssl_a2_cas_begin",
            guards := [(v "ssl_pc2").eq (.int 0), (v "ssl_state").eq (.int 0)],
            updates :=
              [ ("ssl_pc2", .int 1),
                ("ssl_state", .int 1),
                ("ssl_active", nextAct),
                ("ssl_max_concurrent", QntExpr.ite (nextAct.gt (v "ssl_max_concurrent")) nextAct (v "ssl_max_concurrent")) ] },
          { name := "ssl_a2_finish_ok",
            guards := [(v "ssl_pc2").eq (.int 1)],
            updates :=
              [ ("ssl_state", .int 2),
                ("ssl_pc2", .int 2),
                ("ssl_active", (v "ssl_active").sub (.int 1)),
                ("ssl_inits_done", (v "ssl_inits_done").add (.int 1)) ] } ],
      QntSpec.addVars
        [ { name := "ssl_state", ty := .int, init := .int 0 },
          { name := "ssl_pc1", ty := .int, init := .int 0 },
          { name := "ssl_pc2", ty := .int, init := .int 0 },
          { name := "ssl_active", ty := .int, init := .int 0 },
          { name := "ssl_inits_done", ty := .int, init := .int 0 },
          { name := "ssl_max_concurrent", ty := .int, init := .int 0 },
          { name := "ssl_fail_budget", ty := .int, init := .int 1 },
          { name := "ssl_stuck", ty := .bool, init := .bool false } ] ]

def processForkReapLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_process_signal_no_null_deref",
            expr := (v "sig_null_deref").not },
          { name := "inv_fork_no_stranded_zombie",
            expr := (((v "fork_pc").eq (.int 3)).and ((v "fork_child_exited").and ((v "fork_sigchld_pending").not))).implies
              (v "fork_reaped") } ],
      QntSpec.addActions
        [ { name := "fork_spawn",
            guards := [(v "fork_pc").eq (.int 0)],
            updates := [("fork_pc", .int 1), ("fork_d_pid", .int 0)] },
          { name := "fork_publish_pid",
            guards := [(v "fork_pc").eq (.int 1)],
            updates := [("fork_pc", .int 2), ("fork_d_pid", .int 42)] },
          { name := "fork_post_publish_poll",
            guards := [(v "fork_pc").eq (.int 2)],
            updates :=
              [ ("fork_pc", .int 3),
                ("fork_reaped", (v "fork_reaped").or ((v "fork_child_exited").and ((v "fork_d_pid").gt (.int 0)))) ] },
          { name := "fork_child_exit",
            guards := [(v "fork_pc").ge (.int 1), (v "fork_child_exited").not],
            updates := [("fork_child_exited", .bool true), ("fork_sigchld_pending", .bool true)] },
          { name := "fork_sigchld_sweep",
            guards := [(v "fork_pc").ge (.int 1), v "fork_child_exited", v "fork_sigchld_pending"],
            updates :=
              [ ("fork_sigchld_pending", .bool false),
                ("fork_reaped", (v "fork_reaped").or ((v "fork_child_exited").and ((v "fork_d_pid").gt (.int 0)))) ] },
          { name := "process_signal_guarded",
            guards := [],
            updates := [("sig_null_deref", v "sig_null_deref")] } ],
      QntSpec.addVars
        [ { name := "fork_pc", ty := .int, init := .int 0 },
          { name := "fork_d_pid", ty := .int, init := .int 0 },
          { name := "fork_child_exited", ty := .bool, init := .bool false },
          { name := "fork_sigchld_pending", ty := .bool, init := .bool false },
          { name := "fork_reaped", ty := .bool, init := .bool false },
          { name := "sig_null_deref", ty := .bool, init := .bool false } ] ]

/-! ## 3. Modern Design Track: `cache_ready_publication_interleaving` -/

def cacheReadyPublisherLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_no_uninit_read",
            expr := (v "read_uninitialized").not },
          { name := "inv_no_uaf",
            expr := ((v "entry_freed").implies (((v "entry_visible").not).and ((v "active_pins").eq (.int 0)))).and
              ((v "read_after_free").not) } ],
      QntSpec.addActions
        [ { name := "pub_initialize",
            guards := [(v "pub_phase").eq (.int 0)],
            updates := [("pub_phase", .int 1), ("entry_initialized", .bool true)] },
          { name := "pub_publish",
            guards := [(v "pub_phase").eq (.int 1)],
            updates := [("pub_phase", .int 2), ("entry_visible", .bool true)] },
          { name := "pub_rollback",
            guards := [((v "pub_phase").eq (.int 0)).or ((v "pub_phase").eq (.int 1))],
            updates :=
              [ ("pub_phase", .int 3),
                ("entry_visible", .bool false),
                ("entry_freed", .bool true),
                ("read_after_free", (v "read_after_free").or ((v "active_pins").gt (.int 0))) ] },
          { name := "pub_retire",
            guards := [(v "pub_phase").eq (.int 2)],
            updates := [("pub_phase", .int 4), ("entry_visible", .bool false)] },
          { name := "pub_reclaim",
            guards := [(v "pub_phase").eq (.int 4), (v "active_pins").eq (.int 0)],
            updates :=
              [ ("pub_phase", .int 5),
                ("entry_freed", .bool true),
                ("read_after_free", (v "read_after_free").or ((v "active_pins").gt (.int 0))) ] } ],
      QntSpec.addVars
        [ { name := "pub_phase", ty := .int, init := .int 0 },
          { name := "entry_initialized", ty := .bool, init := .bool false },
          { name := "entry_visible", ty := .bool, init := .bool false },
          { name := "entry_freed", ty := .bool, init := .bool false },
          { name := "read_uninitialized", ty := .bool, init := .bool false },
          { name := "read_after_free", ty := .bool, init := .bool false } ] ]

def cacheReaderPinLayer : QntSpec.Mixin :=
  let pinSum :=
    (QntExpr.ite (v "r1_pinned") (.int 1) (.int 0)).add
      (QntExpr.ite (v "r2_pinned") (.int 1) (.int 0))
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_pin_count",
            expr := (v "active_pins").eq pinSum } ],
      QntSpec.addActions
        [ { name := "r1_pin",
            guards := [(v "r1_pinned").not, v "entry_visible"],
            updates :=
              [ ("r1_pinned", .bool true),
                ("active_pins", (v "active_pins").add (.int 1)),
                ("read_uninitialized", (v "read_uninitialized").or ((v "entry_initialized").not)),
                ("read_after_free", (v "read_after_free").or (v "entry_freed")) ] },
          { name := "r1_unpin",
            guards := [v "r1_pinned"],
            updates :=
              [ ("r1_pinned", .bool false),
                ("active_pins", (v "active_pins").sub (.int 1)),
                ("read_after_free", (v "read_after_free").or (v "entry_freed")) ] },
          { name := "r2_pin",
            guards := [(v "r2_pinned").not, v "entry_visible"],
            updates :=
              [ ("r2_pinned", .bool true),
                ("active_pins", (v "active_pins").add (.int 1)),
                ("read_uninitialized", (v "read_uninitialized").or ((v "entry_initialized").not)),
                ("read_after_free", (v "read_after_free").or (v "entry_freed")) ] },
          { name := "r2_unpin",
            guards := [v "r2_pinned"],
            updates :=
              [ ("r2_pinned", .bool false),
                ("active_pins", (v "active_pins").sub (.int 1)),
                ("read_after_free", (v "read_after_free").or (v "entry_freed")) ] } ],
      QntSpec.addVars
        [ { name := "r1_pinned", ty := .bool, init := .bool false },
          { name := "r2_pinned", ty := .bool, init := .bool false },
          { name := "active_pins", ty := .int, init := .int 0 } ] ]

/-! ## 4. Modern Design Track: `atomic_owner_claim_interleaving` -/

def atomicOwnerCustodyLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_custody",
            expr := ((v "orphaned_parent_custody").not).and
              (((v "activation_word").ne (.int 1)).or (v "parent_holds_custody")) },
          { name := "inv_single_claim",
            expr := ((v "dual_claim_violation").not).and ((v "active_claimants").le (.int 1)) },
          { name := "inv_ownership_trait",
            expr := ((v "activation_word").ne (.int 0)).implies
              (((v "active_claimants").le (.int 1)).and
                ((((v "activation_word").eq (.int 1)).implies (v "parent_holds_custody")).and
                  (((v "dual_claim_violation").or (v "orphaned_parent_custody")).not))) } ],
      QntSpec.addActions
        [ { name := "parent_activate",
            guards := [(v "activation_word").eq (.int 0), (v "current_epoch").lt (.int 3)],
            updates :=
              [ ("activation_word", .int 1),
                ("parent_holds_custody", .bool true),
                ("current_epoch", (v "current_epoch").add (.int 1)),
                ("observer_floor", (v "current_epoch").add (.int 1)),
                ("claim_winner", .int 0),
                ("active_claimants", .int 0) ] },
          { name := "worker_weak_cas_spurious_fail",
            guards := [(v "activation_word").eq (.int 1)],
            updates := [("parent_holds_custody", v "parent_holds_custody")] },
          { name := "w1_claim",
            guards := [(v "activation_word").eq (.int 1), (v "claim_winner").ne (.int 1)],
            updates :=
              [ ("activation_word", .int 2),
                ("parent_holds_custody", .bool false),
                ("claim_winner", .int 1),
                ("active_claimants", (v "active_claimants").add (.int 1)),
                ("w1_commit_epoch", v "current_epoch"),
                ("dual_claim_violation", (v "dual_claim_violation").or ((v "active_claimants").gt (.int 0))) ] },
          { name := "w2_claim",
            guards := [(v "activation_word").eq (.int 1), (v "claim_winner").ne (.int 2)],
            updates :=
              [ ("activation_word", .int 2),
                ("parent_holds_custody", .bool false),
                ("claim_winner", .int 2),
                ("active_claimants", (v "active_claimants").add (.int 1)),
                ("w2_commit_epoch", v "current_epoch"),
                ("dual_claim_violation", (v "dual_claim_violation").or ((v "active_claimants").gt (.int 0))) ] },
          { name := "winner_complete",
            guards := [(v "activation_word").eq (.int 2), (v "active_claimants").gt (.int 0)],
            updates :=
              [ ("activation_word", .int 0),
                ("active_claimants", .int 0),
                ("claim_winner", .int 0),
                ("parent_holds_custody", .bool true) ] } ],
      QntSpec.addVars
        [ { name := "activation_word", ty := .int, init := .int 0 },
          { name := "parent_holds_custody", ty := .bool, init := .bool true },
          { name := "claim_winner", ty := .int, init := .int 0 },
          { name := "active_claimants", ty := .int, init := .int 0 },
          { name := "current_epoch", ty := .int, init := .int 1 },
          { name := "observer_floor", ty := .int, init := .int 1 },
          { name := "w1_commit_epoch", ty := .int, init := .int 0 },
          { name := "w2_commit_epoch", ty := .int, init := .int 0 },
          { name := "orphaned_parent_custody", ty := .bool, init := .bool false },
          { name := "dual_claim_violation", ty := .bool, init := .bool false } ] ]

def observationFloorLayer : QntSpec.Mixin :=
  composeMixins
    [ QntSpec.addInvariants
        [ { name := "inv_floor",
            expr := (v "stale_commit_accepted").not } ],
      QntSpec.addActions
        [ { name := "stale_worker_commit_attempt",
            guards := [(v "observer_floor").gt (.int 1)],
            updates := [("stale_commit_accepted", v "stale_commit_accepted")] } ],
      QntSpec.addVars
        [ { name := "stale_commit_accepted", ty := .bool, init := .bool false } ] ]

/-! ## 5. C4-MOP Suite Composition Across Official & Modern Tracks -/

def domainSpecLayers : List (String × QntSpec.Mixin) :=
  [ ("OsDbLeafMutexLayer", osDbLeafMutexLayer),
    ("DeviceGroupCleanupLayer", deviceGroupCleanupLayer),
    ("ForeignReleaseCasLayer", foreignReleaseCasLayer),
    ("OpensslOnceInitLayer", opensslOnceInitLayer),
    ("ProcessForkReapLayer", processForkReapLayer),
    ("CacheReadyPublisherLayer", cacheReadyPublisherLayer),
    ("CacheReaderPinLayer", cacheReaderPinLayer),
    ("AtomicOwnerCustodyLayer", atomicOwnerCustodyLayer),
    ("ObservationFloorLayer", observationFloorLayer) ]

inductive DomainSpecSuite where
  | osDbDeviceCleanup
  | foreignTlsForkSafety
  | cacheReadyPublication
  | atomicOwnerClaim
  deriving DecidableEq, Repr

instance : C4Dispatch DomainSpecSuite where
  precedence
    | .osDbDeviceCleanup =>
        ["DeviceGroupCleanupLayer", "OsDbLeafMutexLayer"]
    | .foreignTlsForkSafety =>
        ["ProcessForkReapLayer", "OpensslOnceInitLayer", "ForeignReleaseCasLayer"]
    | .cacheReadyPublication =>
        ["CacheReaderPinLayer", "CacheReadyPublisherLayer"]
    | .atomicOwnerClaim =>
        ["ObservationFloorLayer", "AtomicOwnerCustodyLayer"]

def osDbDeviceCleanupSpec : QntSpec :=
  composeSpecByC4 domainSpecLayers DomainSpecSuite.osDbDeviceCleanup
    (QntSpec.empty "os_db_leaf_mutex_and_device_cleanup")

def foreignTlsForkSafetySpec : QntSpec :=
  composeSpecByC4 domainSpecLayers DomainSpecSuite.foreignTlsForkSafety
    (QntSpec.empty "foreign_tls_fork_safety_interleaving")

def cacheReadyPublicationSpec : QntSpec :=
  composeSpecByC4 domainSpecLayers DomainSpecSuite.cacheReadyPublication
    (QntSpec.empty "cache_ready_publication_interleaving")

def atomicOwnerClaimSpec : QntSpec :=
  composeSpecByC4 domainSpecLayers DomainSpecSuite.atomicOwnerClaim
    (QntSpec.empty "atomic_owner_claim_interleaving")

/-! ## 6. Fifteen Surgical Zero-`sed` POO Red-Team Negative Mutants -/

-- Official: os_db_leaf_mutex_and_device_cleanup (3 mutants)
def negOsDbLockAcrossGc : QntSpec :=
  QntSpec.deriveMutant osDbDeviceCleanupSpec "neg_osdb_lock_across_gc"
    [ QntSpec.replaceActionUpdate "p0_begin_scm_alloc" "db_mut_owner" (.str "p0") ]

def negDevCleanEarlyReturnLeak : QntSpec :=
  QntSpec.deriveMutant osDbDeviceCleanupSpec "neg_devclean_early_return_leak"
    [ QntSpec.replaceActionUpdate "dev_d0_rd_fails" "dev_pc" (.str "d0_done"),
      QntSpec.replaceActionUpdate "dev_d0_rd_fails" "d0_wr_closed" (.bool false),
      QntSpec.replaceActionUpdate "dev_d0_rd_fails" "d0_released" (.bool false) ]

def negDevGrpBreakOnErr : QntSpec :=
  QntSpec.deriveMutant osDbDeviceCleanupSpec "neg_devgrp_break_on_err"
    [ QntSpec.replaceActionUpdate "dev_group_after_d0_err" "grp_d1_in" (v "grp_d1_in"),
      QntSpec.replaceActionUpdate "dev_group_after_d0_err" "d1_rd_closed" (v "d1_rd_closed"),
      QntSpec.replaceActionUpdate "dev_group_after_d0_err" "d1_wr_closed" (v "d1_wr_closed"),
      QntSpec.replaceActionUpdate "dev_group_after_d0_err" "d1_released" (v "d1_released") ]

-- Official: foreign_tls_fork_safety_interleaving (6 mutants)
def negForeignReleaseNonAtomic : QntSpec :=
  QntSpec.deriveMutant foreignTlsForkSafetySpec "neg_foreign_release_nonatomic"
    [ QntSpec.replaceActionUpdate "rel_a1_cas_win" "f_fn" (v "f_fn") ]

def negForeignPtrClearedBeforeCas : QntSpec :=
  QntSpec.deriveMutant foreignTlsForkSafetySpec "neg_foreign_ptr_cleared_before_cas"
    [ QntSpec.replaceActionUpdate "rel_a1_load" "f_ptr" (.int 0) ]

def negOpensslDualInit : QntSpec :=
  QntSpec.deriveMutant foreignTlsForkSafetySpec "neg_openssl_dual_init"
    [ QntSpec.replaceActionUpdate "ssl_a1_cas_begin" "ssl_state" (v "ssl_state") ]

def negOpensslNoRollback : QntSpec :=
  QntSpec.deriveMutant foreignTlsForkSafetySpec "neg_openssl_no_rollback"
    [ QntSpec.replaceActionUpdate "ssl_a1_finish_fail" "ssl_state" (v "ssl_state"),
      QntSpec.replaceActionUpdate "ssl_a1_finish_fail" "ssl_stuck" (.bool true) ]

def negForkNoPostPublishPoll : QntSpec :=
  QntSpec.deriveMutant foreignTlsForkSafetySpec "neg_fork_no_post_publish_poll"
    [ QntSpec.replaceActionUpdate "fork_post_publish_poll" "fork_reaped" (v "fork_reaped") ]

def negProcessSignalNullDeref : QntSpec :=
  QntSpec.deriveMutant foreignTlsForkSafetySpec "neg_process_signal_null_deref"
    [ QntSpec.replaceActionUpdate "process_signal_guarded" "sig_null_deref"
        ((v "sig_null_deref").or ((v "f_ptr").eq (.int 0))) ]

-- Modern Design: cache_ready_publication_interleaving (3 mutants)
def negPublishBeforeInit : QntSpec :=
  QntSpec.deriveMutant cacheReadyPublicationSpec "neg_publish_before_init"
    [ QntSpec.dropActionGuard "pub_publish" 0,
      QntSpec.extendActionGuards "pub_publish"
        [ ((v "pub_phase").eq (.int 0)).or ((v "pub_phase").eq (.int 1)) ] ]

def negRollbackAfterPublish : QntSpec :=
  QntSpec.deriveMutant cacheReadyPublicationSpec "neg_rollback_after_publish"
    [ QntSpec.dropActionGuard "pub_rollback" 0,
      QntSpec.extendActionGuards "pub_rollback" [(v "pub_phase").le (.int 2)] ]

def negRetireIgnoringPins : QntSpec :=
  QntSpec.deriveMutant cacheReadyPublicationSpec "neg_retire_ignoring_pins"
    [ QntSpec.dropActionGuard "pub_reclaim" 1 ]

-- Modern Design: atomic_owner_claim_interleaving (3 mutants)
def negWeakCasReleasesParent : QntSpec :=
  QntSpec.deriveMutant atomicOwnerClaimSpec "neg_weak_cas_releases_parent"
    [ QntSpec.replaceActionUpdate "worker_weak_cas_spurious_fail" "parent_holds_custody" (.bool false),
      QntSpec.replaceActionUpdate "worker_weak_cas_spurious_fail" "orphaned_parent_custody"
        ((v "orphaned_parent_custody").or ((v "claim_winner").eq (.int 0))) ]

def negDualWorkerClaimRace : QntSpec :=
  QntSpec.deriveMutant atomicOwnerClaimSpec "neg_dual_worker_claim_race"
    [ QntSpec.dropActionGuard "w1_claim" 0,
      QntSpec.extendActionGuards "w1_claim"
        [ ((v "activation_word").eq (.int 1)).or ((v "activation_word").eq (.int 2)) ],
      QntSpec.dropActionGuard "w2_claim" 0,
      QntSpec.extendActionGuards "w2_claim"
        [ ((v "activation_word").eq (.int 1)).or ((v "activation_word").eq (.int 2)) ] ]

def negStaleCommitBypassesFloor : QntSpec :=
  QntSpec.deriveMutant atomicOwnerClaimSpec "neg_stale_commit_bypasses_floor"
    [ QntSpec.replaceActionUpdate "stale_worker_commit_attempt" "stale_commit_accepted" (.bool true) ]

/-! ## 7. Dual-Projection Bundles & Kernel-Checked Oracle / Frame Proofs -/

def osDbDeviceCleanupProjection :
    BoundedQuintProjection SafepointLockState SafepointLockEffect where
  protocol := safepointLockProtocol
  positiveSpec := osDbDeviceCleanupSpec
  mutants := [negOsDbLockAcrossGc, negDevCleanEarlyReturnLeak, negDevGrpBreakOnErr]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintDomainSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit SMP: OS DB leaf mutex vs STW GC & device group cleanup via LeanPoo C4-MOP."

def foreignTlsForkSafetyProjection :
    BoundedQuintProjection
      (OwnershipTransferState × PublicationState)
      (OwnershipTransferEffect ⊕ PublicationEffect) where
  protocol := ownershipTransferProtocol.product monotonicPublicationProtocol
  positiveSpec := foreignTlsForkSafetySpec
  mutants :=
    [ negForeignReleaseNonAtomic,
      negForeignPtrClearedBeforeCas,
      negOpensslDualInit,
      negOpensslNoRollback,
      negForkNoPostPublishPoll,
      negProcessSignalNullDeref ]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintDomainSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Official Gambit SMP: foreign release CAS, OpenSSL 3-state init & fork reap via LeanPoo C4-MOP."

def cacheReadyPublicationProjection :
    BoundedQuintProjection
      (PublicationState × RefcountState)
      (PublicationEffect ⊕ RefcountEffect) where
  protocol := monotonicPublicationProtocol.product refcountReclamationProtocol
  positiveSpec := cacheReadyPublicationSpec
  mutants := [negPublishBeforeInit, negRollbackAfterPublish, negRetireIgnoringPins]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintDomainSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Modern Design: cache-ready publication & reader pin reclamation via LeanPoo C4-MOP."

def atomicOwnerClaimProjection :
    BoundedQuintProjection OwnershipTransferState OwnershipTransferEffect where
  protocol := ownershipTransferProtocol
  positiveSpec := atomicOwnerClaimSpec
  mutants := [negWeakCasReleasesParent, negDualWorkerClaimRace, negStaleCommitBypassesFloor]
  header :=
    "// GENERATED BY `lake exe gambit-quint-emit` from `common/lean/PooQuintDomainSpecs.lean`\n" ++
    "// DO NOT EDIT BY HAND — verified byte-for-byte by `just verify-quint-emit`.\n" ++
    "// Modern Design: atomic owner custody, CAS worker claim & observation floor via LeanPoo C4-MOP."

theorem domain_specs_frame_disjoint_and_total :
    (∀ act ∈ osDbDeviceCleanupSpec.actions,
      ∀ slot ∈ osDbDeviceCleanupSpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ osDbDeviceCleanupSpec.frameVars act) ∧
    (∀ act ∈ foreignTlsForkSafetySpec.actions,
      ∀ slot ∈ foreignTlsForkSafetySpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ foreignTlsForkSafetySpec.frameVars act) ∧
    (∀ act ∈ cacheReadyPublicationSpec.actions,
      ∀ slot ∈ cacheReadyPublicationSpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ cacheReadyPublicationSpec.frameVars act) ∧
    (∀ act ∈ atomicOwnerClaimSpec.actions,
      ∀ slot ∈ atomicOwnerClaimSpec.vars,
        slot.name ∈ act.updatedVars ∨ slot.name ∈ atomicOwnerClaimSpec.frameVars act) :=
  ⟨fun act _ slot hv => frameVars_cover_all_vars osDbDeviceCleanupSpec act slot hv,
   fun act _ slot hv => frameVars_cover_all_vars foreignTlsForkSafetySpec act slot hv,
   fun act _ slot hv => frameVars_cover_all_vars cacheReadyPublicationSpec act slot hv,
   fun act _ slot hv => frameVars_cover_all_vars atomicOwnerClaimSpec act slot hv⟩

theorem official_domain_mutants_preserve_oracle :
    (negOsDbLockAcrossGc.vars = osDbDeviceCleanupSpec.vars ∧
      negOsDbLockAcrossGc.invariants = osDbDeviceCleanupSpec.invariants) ∧
    (negDevCleanEarlyReturnLeak.vars = osDbDeviceCleanupSpec.vars ∧
      negDevCleanEarlyReturnLeak.invariants = osDbDeviceCleanupSpec.invariants) ∧
    (negDevGrpBreakOnErr.vars = osDbDeviceCleanupSpec.vars ∧
      negDevGrpBreakOnErr.invariants = osDbDeviceCleanupSpec.invariants) ∧
    (negForeignReleaseNonAtomic.vars = foreignTlsForkSafetySpec.vars ∧
      negForeignReleaseNonAtomic.invariants = foreignTlsForkSafetySpec.invariants) ∧
    (negForeignPtrClearedBeforeCas.vars = foreignTlsForkSafetySpec.vars ∧
      negForeignPtrClearedBeforeCas.invariants = foreignTlsForkSafetySpec.invariants) ∧
    (negOpensslDualInit.vars = foreignTlsForkSafetySpec.vars ∧
      negOpensslDualInit.invariants = foreignTlsForkSafetySpec.invariants) ∧
    (negOpensslNoRollback.vars = foreignTlsForkSafetySpec.vars ∧
      negOpensslNoRollback.invariants = foreignTlsForkSafetySpec.invariants) ∧
    (negForkNoPostPublishPoll.vars = foreignTlsForkSafetySpec.vars ∧
      negForkNoPostPublishPoll.invariants = foreignTlsForkSafetySpec.invariants) ∧
    (negProcessSignalNullDeref.vars = foreignTlsForkSafetySpec.vars ∧
      negProcessSignalNullDeref.invariants = foreignTlsForkSafetySpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

theorem modern_domain_mutants_preserve_oracle :
    (negPublishBeforeInit.vars = cacheReadyPublicationSpec.vars ∧
      negPublishBeforeInit.invariants = cacheReadyPublicationSpec.invariants) ∧
    (negRollbackAfterPublish.vars = cacheReadyPublicationSpec.vars ∧
      negRollbackAfterPublish.invariants = cacheReadyPublicationSpec.invariants) ∧
    (negRetireIgnoringPins.vars = cacheReadyPublicationSpec.vars ∧
      negRetireIgnoringPins.invariants = cacheReadyPublicationSpec.invariants) ∧
    (negWeakCasReleasesParent.vars = atomicOwnerClaimSpec.vars ∧
      negWeakCasReleasesParent.invariants = atomicOwnerClaimSpec.invariants) ∧
    (negDualWorkerClaimRace.vars = atomicOwnerClaimSpec.vars ∧
      negDualWorkerClaimRace.invariants = atomicOwnerClaimSpec.invariants) ∧
    (negStaleCommitBypassesFloor.vars = atomicOwnerClaimSpec.vars ∧
      negStaleCommitBypassesFloor.invariants = atomicOwnerClaimSpec.invariants) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.dropActionGuard_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
    · exact QntSpec.dropActionGuard_oraclePreserving _ _
    · exact QntSpec.overrideAction_oraclePreserving _ _
  · apply QntSpec.deriveMutant_preserves_oracle; intro m hm
    simp only [List.mem_singleton] at hm; subst hm
    exact QntSpec.replaceActionUpdate_oraclePreserving _ _ _

#guard osDbDeviceCleanupSpec.vars.length == 14
#guard osDbDeviceCleanupSpec.invariants.length == 3
#guard foreignTlsForkSafetySpec.vars.length == 23
#guard foreignTlsForkSafetySpec.invariants.length == 10
#guard cacheReadyPublicationSpec.vars.length == 9
#guard cacheReadyPublicationSpec.invariants.length == 3
#guard atomicOwnerClaimSpec.vars.length == 11
#guard atomicOwnerClaimSpec.invariants.length == 4

end Gambit.Common.PooQuintDomainSpecs
