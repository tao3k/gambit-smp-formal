// Bounded formal model for Gambit SMP global permanent allocator, symbol/keyword
// interning table, global-variable creation/list publication, still-object
// refcount atomicity, and GCHT rehash-clear CAS vs concurrent cursor unpin.
module global_perm_symkey_contracts {
  // --- 1. Permanent bump allocator (3 concurrent allocators of size 2) ---
  var perm_lock: str            // "none" | "a1" | "a2" | "a3"
  var palloc_ptr: int
  var a1_base: int
  var a2_base: int
  var a3_base: int
  var a1_stage: int             // 0=idle, 1=loaded, 2=done
  var a2_stage: int
  var a3_stage: int

  // --- 2. Symbol interning check-then-insert & snapshot foldl under rehash ---
  var sym_table_entry: int      // 0=absent, 1=sym1, 2=sym2
  var sym_lock: str             // "none" | "s1" | "s2"
  var s1_stage: int             // 0=idle, 1=missed, 2=done
  var s2_stage: int
  var s1_sym: int
  var s2_sym: int
  var sym_fold_stage: int       // 0=idle, 1=walking_unlocked, 2=snap_try1, 3=snap_retry1, 4=snap_done, 5=livelock
  var sym_fold_missed: bool

  // --- 3. Global variable creation & multi-VM slot index (2 racers on same sym) ---
  var glo_lock: str             // "none" | "g1" | "g2"
  var sym_glo: int              // 0=unset, 1=glo1, 2=glo2
  var glo_count: int
  var g1_stage: int             // 0=idle, 1=checked_zero, 2=done
  var g2_stage: int
  var g1_seen: int
  var g2_seen: int

  // --- 4. Still-object refcount atomic inc/dec (starts at 1; +1 and -1 race) ---
  var still_rc: int
  var rc_inc_stage: int         // 0=idle, 1=loaded, 2=done
  var rc_dec_stage: int         // 0=idle, 1=loaded, 2=done
  var rc_inc_snap: int
  var rc_dec_snap: int

  // --- 5. GCHT rehash-finish CAS clear vs concurrent cursor-unpin ---
  // flags_rehash: bit 8 (REHASHING), flags_cursors: cursor count (starts at 1)
  var gcht_rehashing: bool
  var gcht_cursors: int
  var rehash_snap_cursors: int
  var rehash_stage: int         // 0=rehashing, 1=loaded_flags, 2=done
  var unpin_done: bool

  action init = all {
    perm_lock' = "none",
    palloc_ptr' = 0,
    a1_base' = -1, a2_base' = -1, a3_base' = -1,
    a1_stage' = 0, a2_stage' = 0, a3_stage' = 0,

    sym_table_entry' = 0,
    sym_lock' = "none",
    s1_stage' = 0, s2_stage' = 0,
    s1_sym' = 0, s2_sym' = 0,
    sym_fold_stage' = 0, sym_fold_missed' = false,

    glo_lock' = "none",
    sym_glo' = 0,
    glo_count' = 0,
    g1_stage' = 0, g2_stage' = 0,
    g1_seen' = 0, g2_seen' = 0,

    still_rc' = 1,
    rc_inc_stage' = 0, rc_dec_stage' = 0,
    rc_inc_snap' = 0, rc_dec_snap' = 0,

    gcht_rehashing' = true,
    gcht_cursors' = 1,
    rehash_snap_cursors' = 1,
    rehash_stage' = 0,
    unpin_done' = false,
  }

  // --- 1. Permanent bump allocator (guarded by global_mem_lock) ---
  action a1_begin = {
    val use_perm_lock = true
    all {
      a1_stage == 0,
      (not(use_perm_lock)) or (perm_lock == "none"),
      perm_lock' = if (use_perm_lock) "a1" else perm_lock,
      a1_base' = palloc_ptr,
      a1_stage' = 1,
      palloc_ptr' = palloc_ptr, a2_base' = a2_base, a3_base' = a3_base,
      a2_stage' = a2_stage, a3_stage' = a3_stage,
      sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
      s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
      glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
      g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
      still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
      rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
    }
  }

  action a1_commit = all {
    a1_stage == 1,
    palloc_ptr' = a1_base + 2,
    perm_lock' = if (perm_lock == "a1") "none" else perm_lock,
    a1_stage' = 2,
    a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
    a2_stage' = a2_stage, a3_stage' = a3_stage,
    sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action a2_begin = {
    val use_perm_lock = true
    all {
      a2_stage == 0,
      (not(use_perm_lock)) or (perm_lock == "none"),
      perm_lock' = if (use_perm_lock) "a2" else perm_lock,
      a2_base' = palloc_ptr,
      a2_stage' = 1,
      palloc_ptr' = palloc_ptr, a1_base' = a1_base, a3_base' = a3_base,
      a1_stage' = a1_stage, a3_stage' = a3_stage,
      sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
      s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
      glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
      g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
      still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
      rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
    }
  }

  action a2_commit = all {
    a2_stage == 1,
    palloc_ptr' = a2_base + 2,
    perm_lock' = if (perm_lock == "a2") "none" else perm_lock,
    a2_stage' = 2,
    a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
    a1_stage' = a1_stage, a3_stage' = a3_stage,
    sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  // --- 2. Symbol interning check-then-insert ---
  action s1_lookup = {
    val use_sym_lock = true
    all {
      s1_stage == 0,
      (not(use_sym_lock)) or (sym_lock == "none"),
      sym_lock' = if (use_sym_lock and sym_table_entry == 0) "s1" else sym_lock,
      s1_sym' = sym_table_entry,
      s1_stage' = if (sym_table_entry == 0) 1 else 2,
      sym_table_entry' = sym_table_entry,
      s2_stage' = s2_stage, s2_sym' = s2_sym,
      sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
      perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
      a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
      a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
      glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
      g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
      still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
      rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
    }
  }

  action s1_insert = all {
    s1_stage == 1,
    sym_table_entry' = 1,
    s1_sym' = 1,
    sym_lock' = if (sym_lock == "s1") "none" else sym_lock,
    s1_stage' = 2,
    // Concurrent table growth/rehash rewrites bucket NEXT links in place; an
    // unlocked foldl (stage == 1) loses pre-existing symbols!
    sym_fold_missed' = (sym_fold_missed or sym_fold_stage == 1),
    sym_fold_stage' = sym_fold_stage,
    s2_stage' = s2_stage, s2_sym' = s2_sym,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
    a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action sym_fold_begin = {
    val use_snapshot = true
    all {
      sym_fold_stage == 0,
      sym_fold_stage' = if (use_snapshot) 2 else 1,
      sym_fold_missed' = sym_fold_missed,
      sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
      s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
      perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
      a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
      a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
      glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
      g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
      still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
      rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
    }
  }

  // ___symkey_table_snapshot retry convergence under continuous concurrent symbol interning:
  // Concurrent burst adds 2 symbols during lockless allocation. Initial headroom=1 retries once;
  // geometric doubling (headroom=2 >= 2) converges to stage 4, whereas exact-fit (headroom=0)
  // fails again into livelock stage 5.
  action sym_fold_capture = {
    val use_geometric_headroom = true
    val burst = 2
    val cap_try1 = if (use_geometric_headroom) 1 else 0
    val cap_try2 = if (use_geometric_headroom) 2 else 0
    all {
      sym_fold_stage == 2 or sym_fold_stage == 3,
      sym_fold_stage' =
        if (sym_fold_stage == 2) (if (cap_try1 >= burst) 4 else 3)
        else (if (cap_try2 >= burst) 4 else 5),
      sym_fold_missed' = sym_fold_missed,
      sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
      s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
      perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
      a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
      a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
      glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
      g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
      still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
      rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
    }
  }

  action s2_lookup = {
    val use_sym_lock = true
    all {
      s2_stage == 0,
      (not(use_sym_lock)) or (sym_lock == "none"),
      sym_lock' = if (use_sym_lock and sym_table_entry == 0) "s2" else sym_lock,
      s2_sym' = sym_table_entry,
      s2_stage' = if (sym_table_entry == 0) 1 else 2,
      sym_table_entry' = sym_table_entry,
      s1_stage' = s1_stage, s1_sym' = s1_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
      perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
      a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
      a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
      glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
      g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
      still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
      rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
    }
  }

  action s2_insert = all {
    s2_stage == 1,
    sym_table_entry' = 2,
    s2_sym' = 2,
    sym_lock' = if (sym_lock == "s2") "none" else sym_lock,
    s2_stage' = 2,
    s1_stage' = s1_stage, s1_sym' = s1_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
    a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  // --- 3. Global variable creation (double-checked under global_mem_lock) ---
  action g1_check = {
    val use_glo_lock = true
    all {
      g1_stage == 0,
      (not(use_glo_lock)) or (glo_lock == "none"),
      glo_lock' = if (use_glo_lock and sym_glo == 0) "g1" else glo_lock,
      g1_seen' = sym_glo,
      g1_stage' = if (sym_glo == 0) 1 else 2,
      sym_glo' = sym_glo, glo_count' = glo_count,
      g2_stage' = g2_stage, g2_seen' = g2_seen,
      perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
      a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
      a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
      sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
      s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
      still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
      rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
    }
  }

  action g1_publish = all {
    g1_stage == 1,
    sym_glo' = 1,
    glo_count' = glo_count + 1,
    g1_seen' = 1,
    glo_lock' = if (glo_lock == "g1") "none" else glo_lock,
    g1_stage' = 2,
    g2_stage' = g2_stage, g2_seen' = g2_seen,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
    a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
    sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action g2_check = {
    val use_glo_lock = true
    all {
      g2_stage == 0,
      (not(use_glo_lock)) or (glo_lock == "none"),
      glo_lock' = if (use_glo_lock and sym_glo == 0) "g2" else glo_lock,
      g2_seen' = sym_glo,
      g2_stage' = if (sym_glo == 0) 1 else 2,
      sym_glo' = sym_glo, glo_count' = glo_count,
      g1_stage' = g1_stage, g1_seen' = g1_seen,
      perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
      a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
      a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
      sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
      s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
      still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
      rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
    }
  }

  action g2_publish = all {
    g2_stage == 1,
    sym_glo' = 2,
    glo_count' = glo_count + 1,
    g2_seen' = 2,
    glo_lock' = if (glo_lock == "g2") "none" else glo_lock,
    g2_stage' = 2,
    g1_stage' = g1_stage, g1_seen' = g1_seen,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
    a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
    sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  // --- 4. Still-object refcount atomic inc/dec ---
  action still_rc_inc_load = all {
    rc_inc_stage == 0,
    rc_inc_snap' = still_rc,
    rc_inc_stage' = 1,
    still_rc' = still_rc, rc_dec_stage' = rc_dec_stage, rc_dec_snap' = rc_dec_snap,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
    a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
    sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action still_rc_inc_commit = {
    val atomic_still_rc = true
    all {
      rc_inc_stage == 1,
      still_rc' = if (atomic_still_rc) still_rc + 1 else rc_inc_snap + 1,
      rc_inc_stage' = 2,
      rc_inc_snap' = rc_inc_snap, rc_dec_stage' = rc_dec_stage, rc_dec_snap' = rc_dec_snap,
      perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
      a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
      a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
      sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
      s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
      glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
      g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
    }
  }

  action still_rc_dec_load = all {
    rc_dec_stage == 0,
    rc_dec_snap' = still_rc,
    rc_dec_stage' = 1,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_inc_snap' = rc_inc_snap,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
    a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
    sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action still_rc_dec_commit = {
    val atomic_still_rc = true
    all {
      rc_dec_stage == 1,
      still_rc' = if (atomic_still_rc) still_rc - 1 else rc_dec_snap - 1,
      rc_dec_stage' = 2,
      rc_dec_snap' = rc_dec_snap, rc_inc_stage' = rc_inc_stage, rc_inc_snap' = rc_inc_snap,
      perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
      a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
      a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
      sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
      s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
      glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
      g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
      gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
      rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
    }
  }

  // --- 5. GCHT rehash-finish CAS clear vs concurrent cursor-unpin ---
  action rehash_load_flags = all {
    rehash_stage == 0,
    rehash_snap_cursors' = gcht_cursors,
    rehash_stage' = 1,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors, unpin_done' = unpin_done,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
    a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
    sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
  }

  action cursor_unpin_step = all {
    not(unpin_done),
    gcht_cursors > 0,
    gcht_cursors' = gcht_cursors - 1,
    unpin_done' = true,
    gcht_rehashing' = gcht_rehashing, rehash_snap_cursors' = rehash_snap_cursors,
    rehash_stage' = rehash_stage,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
    a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
    sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
    s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
  }

  action rehash_clear_flags = {
    val cas_clear_rehash = true
    val cas_ok = (gcht_cursors == rehash_snap_cursors)
    all {
      rehash_stage == 1,
      gcht_rehashing' = if (not(cas_clear_rehash) or cas_ok) false else gcht_rehashing,
      gcht_cursors' = if (cas_clear_rehash) gcht_cursors else rehash_snap_cursors,
      rehash_stage' = if (not(cas_clear_rehash) or cas_ok) 2 else 0,
      rehash_snap_cursors' = rehash_snap_cursors, unpin_done' = unpin_done,
      perm_lock' = perm_lock, palloc_ptr' = palloc_ptr,
      a1_base' = a1_base, a2_base' = a2_base, a3_base' = a3_base,
      a1_stage' = a1_stage, a2_stage' = a2_stage, a3_stage' = a3_stage,
      sym_table_entry' = sym_table_entry, sym_lock' = sym_lock,
      s1_stage' = s1_stage, s2_stage' = s2_stage, s1_sym' = s1_sym, s2_sym' = s2_sym,
    sym_fold_stage' = sym_fold_stage, sym_fold_missed' = sym_fold_missed,
      glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
      g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
      still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
      rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    }
  }

  action step = any {
    a1_begin, a1_commit, a2_begin, a2_commit,
    s1_lookup, s1_insert, s2_lookup, s2_insert, sym_fold_begin, sym_fold_capture,
    g1_check, g1_publish, g2_check, g2_publish,
    still_rc_inc_load, still_rc_inc_commit,
    still_rc_dec_load, still_rc_dec_commit,
    rehash_load_flags, cursor_unpin_step, rehash_clear_flags,
  }

  val inv_perm_alloc_disjoint =
    (a1_stage == 2 and a2_stage == 2) implies (a1_base + 2 <= a2_base or a2_base + 2 <= a1_base)

  val inv_symkey_unique =
    (s1_stage == 2 and s2_stage == 2) implies (s1_sym == s2_sym and s1_sym != 0)

  val inv_global_var_unique =
    (g1_stage == 2 and g2_stage == 2) implies (g1_seen == g2_seen and glo_count == 1)

  val inv_still_rc_exact =
    (rc_inc_stage == 2 and rc_dec_stage == 2) implies (still_rc == 1)

  val inv_gcht_no_cursor_leak =
    (rehash_stage == 2 and unpin_done) implies (gcht_cursors == 0)

  val inv_symkey_foldl_no_missed =
    not(sym_fold_missed)

  val inv_symkey_snapshot_converges =
    sym_fold_stage != 5

  val inv_all = and {
    inv_perm_alloc_disjoint,
    inv_symkey_unique,
    inv_symkey_foldl_no_missed,
    inv_symkey_snapshot_converges,
    inv_global_var_unique,
    inv_still_rc_exact,
    inv_gcht_no_cursor_leak,
  }
}
