// Bounded formal model for Gambit SMP global permanent bump allocator,
// global-variable creation/list publication, still-object refcount atomicity,
// and GCHT rehash-clear CAS vs concurrent cursor unpin.
module perm_alloc_and_still_rc_contracts {
  import architecture_traits.* from "../../common/quint/architecture_traits"
  val use_perm_lock = true
  val use_glo_lock = true
  val atomic_still_rc = true
  val cas_clear_rehash = true

  // 1. Permanent bump allocator (2 concurrent allocators of size 2)
  var perm_lock: str
  var palloc_ptr: int
  var a1_base: int
  var a2_base: int
  var a1_stage: int
  var a2_stage: int

  // 2. Global variable creation & multi-VM slot index (2 racers on same sym)
  var glo_lock: str
  var sym_glo: int
  var glo_count: int
  var g1_stage: int
  var g2_stage: int
  var g1_seen: int
  var g2_seen: int

  // 3. Still-object refcount atomic inc/dec (starts at 1; +1 and -1 race)
  var still_rc: int
  var rc_inc_stage: int
  var rc_dec_stage: int
  var rc_inc_snap: int
  var rc_dec_snap: int

  // 4. GCHT rehash-finish CAS clear vs concurrent cursor-unpin
  var gcht_rehashing: bool
  var gcht_cursors: int
  var rehash_snap_cursors: int
  var rehash_stage: int
  var unpin_done: bool

  action init = all {
    perm_lock' = "none", palloc_ptr' = 0, a1_base' = -1, a2_base' = -1, a1_stage' = 0, a2_stage' = 0,
    glo_lock' = "none", sym_glo' = 0, glo_count' = 0, g1_stage' = 0, g2_stage' = 0, g1_seen' = 0, g2_seen' = 0,
    still_rc' = 1, rc_inc_stage' = 0, rc_dec_stage' = 0, rc_inc_snap' = 0, rc_dec_snap' = 0,
    gcht_rehashing' = true, gcht_cursors' = 1, rehash_snap_cursors' = 1, rehash_stage' = 0, unpin_done' = false,
  }

  action a1_begin = all {
    a1_stage == 0,
    not(use_perm_lock) or perm_lock == "none",
    perm_lock' = if (use_perm_lock) "a1" else perm_lock,
    a1_base' = palloc_ptr, a1_stage' = 1,
    palloc_ptr' = palloc_ptr, a2_base' = a2_base, a2_stage' = a2_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action a1_commit = all {
    a1_stage == 1,
    palloc_ptr' = a1_base + 2,
    perm_lock' = if (perm_lock == "a1") "none" else perm_lock,
    a1_stage' = 2,
    a1_base' = a1_base, a2_base' = a2_base, a2_stage' = a2_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action a2_begin = all {
    a2_stage == 0,
    not(use_perm_lock) or perm_lock == "none",
    perm_lock' = if (use_perm_lock) "a2" else perm_lock,
    a2_base' = palloc_ptr, a2_stage' = 1,
    palloc_ptr' = palloc_ptr, a1_base' = a1_base, a1_stage' = a1_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action a2_commit = all {
    a2_stage == 1,
    palloc_ptr' = a2_base + 2,
    perm_lock' = if (perm_lock == "a2") "none" else perm_lock,
    a2_stage' = 2,
    a1_base' = a1_base, a2_base' = a2_base, a1_stage' = a1_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action g1_check = all {
    g1_stage == 0,
    not(use_glo_lock) or glo_lock == "none",
    glo_lock' = if (use_glo_lock and sym_glo == 0) "g1" else glo_lock,
    g1_seen' = sym_glo, g1_stage' = if (sym_glo == 0) 1 else 2,
    sym_glo' = sym_glo, glo_count' = glo_count, g2_stage' = g2_stage, g2_seen' = g2_seen,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action g1_publish = all {
    g1_stage == 1,
    sym_glo' = 1, glo_count' = glo_count + 1, g1_seen' = 1,
    glo_lock' = if (glo_lock == "g1") "none" else glo_lock, g1_stage' = 2,
    g2_stage' = g2_stage, g2_seen' = g2_seen,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action g2_check = all {
    g2_stage == 0,
    not(use_glo_lock) or glo_lock == "none",
    glo_lock' = if (use_glo_lock and sym_glo == 0) "g2" else glo_lock,
    g2_seen' = sym_glo, g2_stage' = if (sym_glo == 0) 1 else 2,
    sym_glo' = sym_glo, glo_count' = glo_count, g1_stage' = g1_stage, g1_seen' = g1_seen,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action g2_publish = all {
    g2_stage == 1,
    sym_glo' = 2, glo_count' = glo_count + 1, g2_seen' = 2,
    glo_lock' = if (glo_lock == "g2") "none" else glo_lock, g2_stage' = 2,
    g1_stage' = g1_stage, g1_seen' = g1_seen,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action still_rc_inc_load = all {
    rc_inc_stage == 0,
    rc_inc_snap' = still_rc, rc_inc_stage' = 1,
    still_rc' = still_rc, rc_dec_stage' = rc_dec_stage, rc_dec_snap' = rc_dec_snap,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action still_rc_inc_commit = all {
    rc_inc_stage == 1,
    still_rc' = if (atomic_still_rc) still_rc + 1 else rc_inc_snap + 1,
    rc_inc_stage' = 2,
    rc_inc_snap' = rc_inc_snap, rc_dec_stage' = rc_dec_stage, rc_dec_snap' = rc_dec_snap,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action still_rc_dec_load = all {
    rc_dec_stage == 0,
    rc_dec_snap' = still_rc, rc_dec_stage' = 1,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_inc_snap' = rc_inc_snap,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action still_rc_dec_commit = all {
    rc_dec_stage == 1,
    still_rc' = if (atomic_still_rc) still_rc - 1 else rc_dec_snap - 1,
    rc_dec_stage' = 2,
    rc_dec_snap' = rc_dec_snap, rc_inc_stage' = rc_inc_stage, rc_inc_snap' = rc_inc_snap,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action rehash_load_flags = all {
    rehash_stage == 0,
    rehash_snap_cursors' = gcht_cursors, rehash_stage' = 1,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors, unpin_done' = unpin_done,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
  }

  action cursor_unpin_step = all {
    not(unpin_done), gcht_cursors > 0,
    gcht_cursors' = gcht_cursors - 1, unpin_done' = true,
    gcht_rehashing' = gcht_rehashing, rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage,
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
  }

  action rehash_clear_flags = {
    val cas_ok = (gcht_cursors == rehash_snap_cursors)
    all {
      rehash_stage == 1,
      gcht_rehashing' = if (not(cas_clear_rehash) or cas_ok) false else gcht_rehashing,
      gcht_cursors' = if (cas_clear_rehash) gcht_cursors else rehash_snap_cursors,
      rehash_stage' = if (not(cas_clear_rehash) or cas_ok) 2 else 0,
      rehash_snap_cursors' = rehash_snap_cursors, unpin_done' = unpin_done,
      perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
      a1_stage' = a1_stage, a2_stage' = a2_stage,
      glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
      g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
      still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
      rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    }
  }

  action stutter = all {
    perm_lock' = perm_lock, palloc_ptr' = palloc_ptr, a1_base' = a1_base, a2_base' = a2_base,
    a1_stage' = a1_stage, a2_stage' = a2_stage,
    glo_lock' = glo_lock, sym_glo' = sym_glo, glo_count' = glo_count,
    g1_stage' = g1_stage, g2_stage' = g2_stage, g1_seen' = g1_seen, g2_seen' = g2_seen,
    still_rc' = still_rc, rc_inc_stage' = rc_inc_stage, rc_dec_stage' = rc_dec_stage,
    rc_inc_snap' = rc_inc_snap, rc_dec_snap' = rc_dec_snap,
    gcht_rehashing' = gcht_rehashing, gcht_cursors' = gcht_cursors,
    rehash_snap_cursors' = rehash_snap_cursors, rehash_stage' = rehash_stage, unpin_done' = unpin_done,
  }

  action step = any {
    a1_begin, a1_commit, a2_begin, a2_commit,
    g1_check, g1_publish, g2_check, g2_publish,
    still_rc_inc_load, still_rc_inc_commit,
    still_rc_dec_load, still_rc_dec_commit,
    rehash_load_flags, cursor_unpin_step, rehash_clear_flags,
    stutter,
  }

  val inv_perm_alloc_disjoint =
    (a1_stage == 2 and a2_stage == 2) implies (a1_base + 2 <= a2_base or a2_base + 2 <= a1_base)

  val inv_global_var_unique = all {
    ownership_transfer_inv(sym_glo == 0, true, glo_count, false),
    (g1_stage == 2 and g2_stage == 2) implies (g1_seen == g2_seen and glo_count == 1),
  }

  val inv_still_rc_exact =
    (rc_inc_stage == 2 and rc_dec_stage == 2) implies (still_rc == 1)

  val inv_gcht_no_cursor_leak =
    (rehash_stage == 2 and unpin_done) implies (gcht_cursors == 0)

  val inv_all = and {
    inv_perm_alloc_disjoint,
    inv_global_var_unique,
    inv_still_rc_exact,
    inv_gcht_no_cursor_leak,
  }
}
