// Bounded formal model for Gambit SMP symbol/keyword interning uniqueness,
// lock-free snapshot foldl under rehash, and geometric headroom convergence.
module symkey_intern_and_snapshot_contracts {
  val use_sym_lock = true
  val use_snapshot = true
  val use_geometric_headroom = true

  var sym_table_entry: int      // 0=absent, 1=sym1, 2=sym2
  var sym_lock: str             // "none" | "s1" | "s2"
  var s1_stage: int             // 0=idle, 1=missed, 2=done
  var s2_stage: int
  var s1_sym: int
  var s2_sym: int
  var sym_fold_stage: int       // 0=idle, 1=walking_unlocked, 2=snap_try1, 3=snap_retry1, 4=snap_done, 5=livelock
  var sym_fold_missed: bool

  action init = all {
    sym_table_entry' = 0,
    sym_lock' = "none",
    s1_stage' = 0,
    s2_stage' = 0,
    s1_sym' = 0,
    s2_sym' = 0,
    sym_fold_stage' = 0,
    sym_fold_missed' = false,
  }

  action s1_lookup = all {
    s1_stage == 0,
    not(use_sym_lock) or sym_lock == "none",
    sym_lock' = if (use_sym_lock and sym_table_entry == 0) "s1" else sym_lock,
    s1_sym' = sym_table_entry,
    s1_stage' = if (sym_table_entry == 0) 1 else 2,
    sym_table_entry' = sym_table_entry,
    s2_stage' = s2_stage,
    s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage,
    sym_fold_missed' = sym_fold_missed,
  }

  action s1_insert = all {
    s1_stage == 1,
    sym_table_entry' = 1,
    s1_sym' = 1,
    sym_lock' = if (sym_lock == "s1") "none" else sym_lock,
    s1_stage' = 2,
    sym_fold_missed' = (sym_fold_missed or sym_fold_stage == 1),
    sym_fold_stage' = sym_fold_stage,
    s2_stage' = s2_stage,
    s2_sym' = s2_sym,
  }

  action s2_lookup = all {
    s2_stage == 0,
    not(use_sym_lock) or sym_lock == "none",
    sym_lock' = if (use_sym_lock and sym_table_entry == 0) "s2" else sym_lock,
    s2_sym' = sym_table_entry,
    s2_stage' = if (sym_table_entry == 0) 1 else 2,
    sym_table_entry' = sym_table_entry,
    s1_stage' = s1_stage,
    s1_sym' = s1_sym,
    sym_fold_stage' = sym_fold_stage,
    sym_fold_missed' = sym_fold_missed,
  }

  action s2_insert = all {
    s2_stage == 1,
    sym_table_entry' = 2,
    s2_sym' = 2,
    sym_lock' = if (sym_lock == "s2") "none" else sym_lock,
    s2_stage' = 2,
    sym_fold_missed' = sym_fold_missed,
    sym_fold_stage' = sym_fold_stage,
    s1_stage' = s1_stage,
    s1_sym' = s1_sym,
  }

  action sym_fold_begin = all {
    sym_fold_stage == 0,
    sym_fold_stage' = if (use_snapshot) 2 else 1,
    sym_fold_missed' = sym_fold_missed,
    sym_table_entry' = sym_table_entry,
    sym_lock' = sym_lock,
    s1_stage' = s1_stage,
    s2_stage' = s2_stage,
    s1_sym' = s1_sym,
    s2_sym' = s2_sym,
  }

  action sym_fold_capture = {
    val burst = 2
    val cap_try1 = if (use_geometric_headroom) 1 else 0
    val cap_try2 = if (use_geometric_headroom) 2 else 0
    all {
      sym_fold_stage == 2 or sym_fold_stage == 3,
      sym_fold_stage' =
        if (sym_fold_stage == 2) (if (cap_try1 >= burst) 4 else 3)
        else (if (cap_try2 >= burst) 4 else 5),
      sym_fold_missed' = sym_fold_missed,
      sym_table_entry' = sym_table_entry,
      sym_lock' = sym_lock,
      s1_stage' = s1_stage,
      s2_stage' = s2_stage,
      s1_sym' = s1_sym,
      s2_sym' = s2_sym,
    }
  }

  action stutter = all {
    sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
  }

  action step = any {
    s1_lookup, s1_insert, s2_lookup, s2_insert,
    sym_fold_begin, sym_fold_capture,
    stutter,
  }

  val inv_symkey_unique =
    (s1_stage == 2 and s2_stage == 2) implies (s1_sym == s2_sym and s1_sym != 0)

  val inv_symkey_foldl_no_missed =
    not(sym_fold_missed)

  val inv_symkey_snapshot_converges =
    sym_fold_stage != 5

  val inv_all = and {
    inv_symkey_unique,
    inv_symkey_foldl_no_missed,
    inv_symkey_snapshot_converges,
  }
}
