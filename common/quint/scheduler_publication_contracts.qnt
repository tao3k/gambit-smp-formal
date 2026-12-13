// Bounded formal model for SMP scheduler publication protocols:
// 1. Thread-group locked enumeration vs concurrent thread-end! unlink
// 2. Cross-core C-return migration target pinning & R1 preservation
// 3. Lazy mailbox double-checked locked single-identity publication
// 4. Multi-hop promise chain (root -> middle -> leaf) memoization & atomic CAS publication
module scheduler_publication_contracts {
  // --- 1. Thread-group enumeration vs unlink ---
  // node_linked: true while in tgroup circular deque; false after thread-end! self-loops node
  var tgroup_lock: str        // "none" | "enum" | "ender"
  var node_linked: bool
  var enum_stage: int         // 0=idle, 1=holding_lock_or_scanning, 2=done
  var enum_saw_self_loop: bool

  // --- 2. Cross-core C-return migration ---
  // target_proc = 2, source_proc = 1
  var mig_pinned_proc: int    // 0=unpinned, 2=pinned to target
  var mig_in_btq: bool
  var mig_resumed_proc: int   // 0=not resumed, 1=stolen by source/peer, 2=resumed on target
  var mig_r1_val: int         // 42 = original C return value, 2 = clobbered target_id

  // --- 3. Lazy mailbox installation ---
  // 0=none, 1=mb_from_sender1, 2=mb_from_sender2
  var published_mb: int
  var s1_seen_mb: int
  var s2_seen_mb: int
  var s1_stage: int           // 0=idle, 1=allocated, 2=done
  var s2_stage: int

  // --- 4. Promise chain (root -> middle -> leaf) atomic CAS & shared-root memoization ---
  // 0=undetermined, 10=val_from_f1, 20=val_from_f2
  var promise_cell: int
  var mid_linked: bool        // true once f1 merges middle's state cell into root
  var mid_reeval_after_resolve: bool
  var f1_ret: int
  var f2_ret: int
  var f1_stage: int           // 0=idle, 1=computed, 2=done
  var f2_stage: int

  action init = all {
    tgroup_lock' = "none",
    node_linked' = true,
    enum_stage' = 0,
    enum_saw_self_loop' = false,
    mig_pinned_proc' = 0,
    mig_in_btq' = false,
    mig_resumed_proc' = 0,
    mig_r1_val' = 42,
    published_mb' = 0,
    s1_seen_mb' = 0,
    s2_seen_mb' = 0,
    s1_stage' = 0,
    s2_stage' = 0,
    promise_cell' = 0,
    mid_linked' = false,
    mid_reeval_after_resolve' = false,
    f1_ret' = 0,
    f2_ret' = 0,
    f1_stage' = 0,
    f2_stage' = 0,
  }

  // --- 1. Tgroup actions ---
  action tgroup_enum_start = all {
    enum_stage == 0,
    tgroup_lock == "none",
    tgroup_lock' = "enum", // fixed: acquires macro-lock-tgroup!
    enum_stage' = 1,
    node_linked' = node_linked, enum_saw_self_loop' = enum_saw_self_loop,
    mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
    mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
    published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
    s1_stage' = s1_stage, s2_stage' = s2_stage,
    promise_cell' = promise_cell, mid_linked' = mid_linked,
    mid_reeval_after_resolve' = mid_reeval_after_resolve,
    f1_ret' = f1_ret, f2_ret' = f2_ret, f1_stage' = f1_stage, f2_stage' = f2_stage,
  }

  action tgroup_ender_unlink = all {
    node_linked,
    tgroup_lock == "none", // thread-end! holds macro-lock-tgroup!
    node_linked' = false,
    // If an unlocked enumerator were currently mid-scan, it would hit the self-loop!
    enum_saw_self_loop' = (enum_saw_self_loop or (enum_stage == 1)),
    tgroup_lock' = tgroup_lock, enum_stage' = enum_stage,
    mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
    mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
    published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
    s1_stage' = s1_stage, s2_stage' = s2_stage,
    promise_cell' = promise_cell, mid_linked' = mid_linked,
    mid_reeval_after_resolve' = mid_reeval_after_resolve,
    f1_ret' = f1_ret, f2_ret' = f2_ret, f1_stage' = f1_stage, f2_stage' = f2_stage,
  }

  action tgroup_enum_finish = all {
    enum_stage == 1,
    tgroup_lock' = "none",
    enum_stage' = 2,
    node_linked' = node_linked, enum_saw_self_loop' = enum_saw_self_loop,
    mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
    mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
    published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
    s1_stage' = s1_stage, s2_stage' = s2_stage,
    promise_cell' = promise_cell, mid_linked' = mid_linked,
    mid_reeval_after_resolve' = mid_reeval_after_resolve,
    f1_ret' = f1_ret, f2_ret' = f2_ret, f1_stage' = f1_stage, f2_stage' = f2_stage,
  }

  // --- 2. Migration actions ---
  action migrate_enqueue = all {
    not(mig_in_btq),
    mig_resumed_proc == 0,
    mig_pinned_proc' = 2, // fixed: pin to target processor before btq insert
    mig_in_btq' = true,
    mig_r1_val' = 42,     // fixed: preserve R1 across 2-arg call
    mig_resumed_proc' = mig_resumed_proc,
    tgroup_lock' = tgroup_lock, node_linked' = node_linked,
    enum_stage' = enum_stage, enum_saw_self_loop' = enum_saw_self_loop,
    published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
    s1_stage' = s1_stage, s2_stage' = s2_stage,
    promise_cell' = promise_cell, mid_linked' = mid_linked,
    mid_reeval_after_resolve' = mid_reeval_after_resolve,
    f1_ret' = f1_ret, f2_ret' = f2_ret, f1_stage' = f1_stage, f2_stage' = f2_stage,
  }

  action migrate_dequeue = {
    nondet proc = Set(1, 2).oneOf()
    val allowed = (mig_pinned_proc == 0) or (mig_pinned_proc == proc)
    all {
      mig_in_btq,
      allowed,
      mig_in_btq' = false,
      mig_resumed_proc' = proc,
      mig_pinned_proc' = 0, // restore old pin on resume
      mig_r1_val' = mig_r1_val,
      tgroup_lock' = tgroup_lock, node_linked' = node_linked,
      enum_stage' = enum_stage, enum_saw_self_loop' = enum_saw_self_loop,
      published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
      s1_stage' = s1_stage, s2_stage' = s2_stage,
      promise_cell' = promise_cell, mid_linked' = mid_linked,
      mid_reeval_after_resolve' = mid_reeval_after_resolve,
      f1_ret' = f1_ret, f2_ret' = f2_ret, f1_stage' = f1_stage, f2_stage' = f2_stage,
    }
  }

  // --- 3. Lazy mailbox installation actions ---
  action mb_s1_alloc = all {
    s1_stage == 0,
    published_mb == 0,
    s1_stage' = 1,
    published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
    s2_stage' = s2_stage,
    tgroup_lock' = tgroup_lock, node_linked' = node_linked,
    enum_stage' = enum_stage, enum_saw_self_loop' = enum_saw_self_loop,
    mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
    mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
    promise_cell' = promise_cell, mid_linked' = mid_linked,
    mid_reeval_after_resolve' = mid_reeval_after_resolve,
    f1_ret' = f1_ret, f2_ret' = f2_ret, f1_stage' = f1_stage, f2_stage' = f2_stage,
  }

  action mb_s1_commit = {
    val winner = if (published_mb == 0) 1 else published_mb // locked check-and-publish
    all {
      s1_stage == 1,
      published_mb' = winner,
      s1_seen_mb' = winner,
      s1_stage' = 2,
      s2_seen_mb' = s2_seen_mb, s2_stage' = s2_stage,
      tgroup_lock' = tgroup_lock, node_linked' = node_linked,
      enum_stage' = enum_stage, enum_saw_self_loop' = enum_saw_self_loop,
      mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
      mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
      promise_cell' = promise_cell, mid_linked' = mid_linked,
      mid_reeval_after_resolve' = mid_reeval_after_resolve,
      f1_ret' = f1_ret, f2_ret' = f2_ret, f1_stage' = f1_stage, f2_stage' = f2_stage,
    }
  }

  action mb_s2_alloc = all {
    s2_stage == 0,
    published_mb == 0,
    s2_stage' = 1,
    published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
    s1_stage' = s1_stage,
    tgroup_lock' = tgroup_lock, node_linked' = node_linked,
    enum_stage' = enum_stage, enum_saw_self_loop' = enum_saw_self_loop,
    mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
    mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
    promise_cell' = promise_cell, mid_linked' = mid_linked,
    mid_reeval_after_resolve' = mid_reeval_after_resolve,
    f1_ret' = f1_ret, f2_ret' = f2_ret, f1_stage' = f1_stage, f2_stage' = f2_stage,
  }

  action mb_s2_commit = {
    val winner = if (published_mb == 0) 2 else published_mb
    all {
      s2_stage == 1,
      published_mb' = winner,
      s2_seen_mb' = winner,
      s2_stage' = 2,
      s1_seen_mb' = s1_seen_mb, s1_stage' = s1_stage,
      tgroup_lock' = tgroup_lock, node_linked' = node_linked,
      enum_stage' = enum_stage, enum_saw_self_loop' = enum_saw_self_loop,
      mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
      mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
      promise_cell' = promise_cell, mid_linked' = mid_linked,
      mid_reeval_after_resolve' = mid_reeval_after_resolve,
      f1_ret' = f1_ret, f2_ret' = f2_ret, f1_stage' = f1_stage, f2_stage' = f2_stage,
    }
  }

  // --- 4. Promise chain (root -> middle -> leaf) CAS & shared-root memoization ---
  action promise_f1_compute = {
    val merge_middle = true
    all {
      f1_stage == 0,
      promise_cell == 0,
      mid_linked' = merge_middle, // union-find links intermediate `middle` to shared root
      f1_stage' = 1,
      promise_cell' = promise_cell, mid_reeval_after_resolve' = mid_reeval_after_resolve,
      f1_ret' = f1_ret, f2_ret' = f2_ret, f2_stage' = f2_stage,
      tgroup_lock' = tgroup_lock, node_linked' = node_linked,
      enum_stage' = enum_stage, enum_saw_self_loop' = enum_saw_self_loop,
      mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
      mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
      published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
      s1_stage' = s1_stage, s2_stage' = s2_stage,
    }
  }

  action promise_f1_cas = {
    val winner = if (promise_cell == 0) 10 else promise_cell
    all {
      f1_stage == 1,
      promise_cell' = winner,
      f1_ret' = winner,
      f1_stage' = 2,
      mid_linked' = mid_linked, mid_reeval_after_resolve' = mid_reeval_after_resolve,
      f2_ret' = f2_ret, f2_stage' = f2_stage,
      tgroup_lock' = tgroup_lock, node_linked' = node_linked,
      enum_stage' = enum_stage, enum_saw_self_loop' = enum_saw_self_loop,
      mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
      mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
      published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
      s1_stage' = s1_stage, s2_stage' = s2_stage,
    }
  }

  // f2 forces `middle` either concurrently with f1 (promise_cell == 0) or after f1 resolved root
  action promise_f2_compute = {
    val already_memoized = (promise_cell != 0 and mid_linked)
    all {
      f2_stage == 0,
      f2_stage' = if (already_memoized) 2 else 1,
      f2_ret' = if (already_memoized) promise_cell else f2_ret,
      // If root already resolved but middle was NOT merged, f2 re-runs middle's thunk!
      mid_reeval_after_resolve' =
        (mid_reeval_after_resolve or (promise_cell != 0 and not(mid_linked))),
      promise_cell' = promise_cell, mid_linked' = mid_linked,
      f1_ret' = f1_ret, f1_stage' = f1_stage,
      tgroup_lock' = tgroup_lock, node_linked' = node_linked,
      enum_stage' = enum_stage, enum_saw_self_loop' = enum_saw_self_loop,
      mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
      mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
      published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
      s1_stage' = s1_stage, s2_stage' = s2_stage,
    }
  }

  action promise_f2_cas = {
    val winner = if (promise_cell == 0) 20 else promise_cell
    all {
      f2_stage == 1,
      promise_cell' = winner,
      f2_ret' = winner,
      f2_stage' = 2,
      mid_linked' = mid_linked, mid_reeval_after_resolve' = mid_reeval_after_resolve,
      f1_ret' = f1_ret, f1_stage' = f1_stage,
      tgroup_lock' = tgroup_lock, node_linked' = node_linked,
      enum_stage' = enum_stage, enum_saw_self_loop' = enum_saw_self_loop,
      mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
      mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
      published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
      s1_stage' = s1_stage, s2_stage' = s2_stage,
    }
  }

  action done_stutter = all {
    enum_stage == 2,
    not(node_linked),
    mig_resumed_proc != 0,
    s1_stage == 2,
    s2_stage == 2,
    f1_stage == 2,
    f2_stage == 2,
    tgroup_lock' = tgroup_lock, node_linked' = node_linked,
    enum_stage' = enum_stage, enum_saw_self_loop' = enum_saw_self_loop,
    mig_pinned_proc' = mig_pinned_proc, mig_in_btq' = mig_in_btq,
    mig_resumed_proc' = mig_resumed_proc, mig_r1_val' = mig_r1_val,
    published_mb' = published_mb, s1_seen_mb' = s1_seen_mb, s2_seen_mb' = s2_seen_mb,
    s1_stage' = s1_stage, s2_stage' = s2_stage,
    promise_cell' = promise_cell, mid_linked' = mid_linked,
    mid_reeval_after_resolve' = mid_reeval_after_resolve,
    f1_ret' = f1_ret, f2_ret' = f2_ret, f1_stage' = f1_stage, f2_stage' = f2_stage,
  }

  action step = any {
    tgroup_enum_start, tgroup_ender_unlink, tgroup_enum_finish,
    migrate_enqueue, migrate_dequeue,
    mb_s1_alloc, mb_s1_commit, mb_s2_alloc, mb_s2_commit,
    promise_f1_compute, promise_f1_cas, promise_f2_compute, promise_f2_cas,
    done_stutter,
  }

  val inv_no_self_loop_spin = not(enum_saw_self_loop)
  val inv_no_peer_steal = (mig_resumed_proc != 0) implies (mig_resumed_proc == 2)
  val inv_r1_preserved = (mig_r1_val == 42)
  val inv_single_mailbox = (s1_stage == 2 and s2_stage == 2) implies (s1_seen_mb == s2_seen_mb and s1_seen_mb == published_mb)
  val inv_single_promise = (f1_stage == 2 and f2_stage == 2) implies (f1_ret == f2_ret and f1_ret == promise_cell)
  val inv_promise_chain_memoized = not(mid_reeval_after_resolve)

  val inv_all = and {
    inv_no_self_loop_spin,
    inv_no_peer_steal,
    inv_r1_preserved,
    inv_single_mailbox,
    inv_single_promise,
    inv_promise_chain_memoized,
  }
}
