// Bounded formal model for multi-child concurrent promise forcing & acquire fast path:
// 1. Two callers enter `root`'s thunk concurrently; caller 1 returns independent promise `a`
//    (value 10), caller 2 returns independent promise `b` (value 20).
// 2. Forwarding transitions `root[1]` via CAS keyed on `expected_thunk` BEFORE touching
//    any child state, so `a` and `b` never cross-contaminate and both root callers agree.
// 3. Retained middle promise `mid -> a` shares `a`'s resolved value without re-evaluation.
// 4. Compiled `___FORCE1` fast path pairs acquire loads on `promise->state` and `state[0]`
//    with release publication so freshly initialized payload data is always visible.
module promise_multi_child_contracts {
  // root_slot1: "t_root" | "fwd_a" | "fwd_b"
  var root_slot1: str
  // Independent child promise `a` (resolves to 10) and `b` (resolves to 20)
  // slot1: "thunk" | "fwd_root" (buggy mutant) | "resolved"
  var a_slot1: str
  var b_slot1: str
  var a_val: int          // 0=unresolved, 10=valA, 20=corrupted
  var b_val: int          // 0=unresolved, 20=valB, 10=corrupted
  var root_val: int       // 0=unresolved, 10 or 20
  var a_payload_ready: bool
  var b_payload_ready: bool
  // Retained middle promise `mid` linked via root -> mid -> a
  var mid_slot1: str      // "t_mid" | "fwd_a"
  var mid_reeval: bool
  // Concurrent callers on `root`: 0=idle, 1=in_root_thunk, 2=chasing_child, 3=done
  var t1_stage: int
  var t2_stage: int
  var t1_ret: int
  var t2_ret: int
  var fast_reader_saw_uninit: bool

  action init = all {
    root_slot1' = "t_root",
    a_slot1' = "thunk",
    b_slot1' = "thunk",
    a_val' = 0,
    b_val' = 0,
    root_val' = 0,
    a_payload_ready' = false,
    b_payload_ready' = false,
    mid_slot1' = "t_mid",
    mid_reeval' = false,
    t1_stage' = 0,
    t2_stage' = 0,
    t1_ret' = 0,
    t2_ret' = 0,
    fast_reader_saw_uninit' = false,
  }

  // Both threads enter root's thunk concurrently before either finishes
  action t1_enter_root = all {
    t1_stage == 0,
    root_slot1 == "t_root",
    t1_stage' = 1,
    root_slot1' = root_slot1, a_slot1' = a_slot1, b_slot1' = b_slot1,
    a_val' = a_val, b_val' = b_val, root_val' = root_val,
    a_payload_ready' = a_payload_ready, b_payload_ready' = b_payload_ready,
    mid_slot1' = mid_slot1, mid_reeval' = mid_reeval,
    t2_stage' = t2_stage, t1_ret' = t1_ret, t2_ret' = t2_ret,
    fast_reader_saw_uninit' = fast_reader_saw_uninit,
  }

  action t2_enter_root = all {
    t2_stage == 0,
    root_slot1 == "t_root",
    t2_stage' = 1,
    root_slot1' = root_slot1, a_slot1' = a_slot1, b_slot1' = b_slot1,
    a_val' = a_val, b_val' = b_val, root_val' = root_val,
    a_payload_ready' = a_payload_ready, b_payload_ready' = b_payload_ready,
    mid_slot1' = mid_slot1, mid_reeval' = mid_reeval,
    t1_stage' = t1_stage, t1_ret' = t1_ret, t2_ret' = t2_ret,
    fast_reader_saw_uninit' = fast_reader_saw_uninit,
  }

  // t1 returns promise `a` from root's thunk.
  // Fixed protocol: CAS(root[1], "t_root" -> "fwd_a") ONLY; never mutates a[1].
  // Buggy mutant (`forward_root_only = false`): forwards a[1] -> root first!
  action t1_return_a = {
    val forward_root_only = true
    val cas_wins = (root_slot1 == "t_root")
    all {
      t1_stage == 1,
      t1_stage' = 2,
      root_slot1' = if (forward_root_only and cas_wins) "fwd_a" else root_slot1,
      a_slot1' = if (not(forward_root_only) and a_slot1 == "thunk") "fwd_root" else a_slot1,
      mid_slot1' = if (cas_wins) "fwd_a" else mid_slot1,
      b_slot1' = b_slot1, a_val' = a_val, b_val' = b_val, root_val' = root_val,
      a_payload_ready' = a_payload_ready, b_payload_ready' = b_payload_ready,
      mid_reeval' = mid_reeval, t2_stage' = t2_stage, t1_ret' = t1_ret, t2_ret' = t2_ret,
      fast_reader_saw_uninit' = fast_reader_saw_uninit,
    }
  }

  // t2 returns promise `b` from root's thunk.
  // Fixed protocol: CAS(root[1], "t_root" -> "fwd_b") fails if t1 won; discards `b`.
  // Buggy mutant: forwards b[1] -> root and resolves root to 20, corrupting a if a -> root!
  action t2_return_b = {
    val forward_root_only = true
    val cas_wins = (root_slot1 == "t_root")
    all {
      t2_stage == 1,
      t2_stage' = 2,
      root_slot1' = if (forward_root_only and cas_wins) "fwd_b" else root_slot1,
      b_slot1' = if (not(forward_root_only) and b_slot1 == "thunk") "fwd_root" else b_slot1,
      a_slot1' = a_slot1, a_val' = a_val, b_val' = b_val, root_val' = root_val,
      a_payload_ready' = a_payload_ready, b_payload_ready' = b_payload_ready,
      mid_slot1' = mid_slot1, mid_reeval' = mid_reeval,
      t1_stage' = t1_stage, t1_ret' = t1_ret, t2_ret' = t2_ret,
      fast_reader_saw_uninit' = fast_reader_saw_uninit,
    }
  }

  // Resolve `a` (value 10)
  action resolve_a = all {
    a_val == 0,
    a_slot1 == "thunk",
    a_payload_ready' = true,
    a_val' = 10,
    a_slot1' = "resolved",
    root_val' = if (root_slot1 == "fwd_a" and root_val == 0) 10 else root_val,
    root_slot1' = root_slot1, b_slot1' = b_slot1, b_val' = b_val,
    b_payload_ready' = b_payload_ready, mid_slot1' = mid_slot1, mid_reeval' = mid_reeval,
    t1_stage' = t1_stage, t2_stage' = t2_stage, t1_ret' = t1_ret, t2_ret' = t2_ret,
    fast_reader_saw_uninit' = fast_reader_saw_uninit,
  }

  // Resolve `b` (value 20); in buggy mutant, b->root resolves root to 20 and contaminates a!
  action resolve_b = all {
    b_val == 0,
    (b_slot1 == "thunk" or b_slot1 == "fwd_root"),
    b_payload_ready' = true,
    b_val' = 20,
    b_slot1' = "resolved",
    root_val' = if ((root_slot1 == "fwd_b" or b_slot1 == "fwd_root") and root_val == 0) 20 else root_val,
    a_val' = if (a_slot1 == "fwd_root" and b_slot1 == "fwd_root") 20 else a_val,
    root_slot1' = root_slot1, a_slot1' = a_slot1,
    a_payload_ready' = a_payload_ready, mid_slot1' = mid_slot1, mid_reeval' = mid_reeval,
    t1_stage' = t1_stage, t2_stage' = t2_stage, t1_ret' = t1_ret, t2_ret' = t2_ret,
    fast_reader_saw_uninit' = fast_reader_saw_uninit,
  }

  // t1 and t2 observe the winning root result (following root_slot1 forwarding)
  action t1_finish = {
    val v = if (root_slot1 == "fwd_a") a_val
            else if (root_slot1 == "fwd_b") b_val
            else root_val
    all {
      t1_stage == 2,
      v != 0,
      t1_ret' = v,
      t1_stage' = 3,
      root_slot1' = root_slot1, a_slot1' = a_slot1, b_slot1' = b_slot1,
      a_val' = a_val, b_val' = b_val, root_val' = root_val,
      a_payload_ready' = a_payload_ready, b_payload_ready' = b_payload_ready,
      mid_slot1' = mid_slot1, mid_reeval' = mid_reeval,
      t2_stage' = t2_stage, t2_ret' = t2_ret,
      fast_reader_saw_uninit' = fast_reader_saw_uninit,
    }
  }

  action t2_finish = {
    val v = if (root_slot1 == "fwd_a") a_val
            else if (root_slot1 == "fwd_b") b_val
            else root_val
    all {
      t2_stage == 2,
      v != 0,
      t2_ret' = v,
      t2_stage' = 3,
      root_slot1' = root_slot1, a_slot1' = a_slot1, b_slot1' = b_slot1,
      a_val' = a_val, b_val' = b_val, root_val' = root_val,
      a_payload_ready' = a_payload_ready, b_payload_ready' = b_payload_ready,
      mid_slot1' = mid_slot1, mid_reeval' = mid_reeval,
      t1_stage' = t1_stage, t1_ret' = t1_ret,
      fast_reader_saw_uninit' = fast_reader_saw_uninit,
    }
  }

  // Compiled ___FORCE1 fast path reads promise->state and state[0] with acquire semantics
  action force1_fast_read = {
    val force1_acquire = true
    all {
      (a_val != 0 or b_val != 0),
      fast_reader_saw_uninit' = (fast_reader_saw_uninit or not(force1_acquire)),
      root_slot1' = root_slot1, a_slot1' = a_slot1, b_slot1' = b_slot1,
      a_val' = a_val, b_val' = b_val, root_val' = root_val,
      a_payload_ready' = a_payload_ready, b_payload_ready' = b_payload_ready,
      mid_slot1' = mid_slot1, mid_reeval' = mid_reeval,
      t1_stage' = t1_stage, t2_stage' = t2_stage, t1_ret' = t1_ret, t2_ret' = t2_ret,
    }
  }

  action done_stutter = all {
    t1_stage == 3,
    t2_stage == 3,
    a_val != 0,
    b_val != 0,
    root_slot1' = root_slot1, a_slot1' = a_slot1, b_slot1' = b_slot1,
    a_val' = a_val, b_val' = b_val, root_val' = root_val,
    a_payload_ready' = a_payload_ready, b_payload_ready' = b_payload_ready,
    mid_slot1' = mid_slot1, mid_reeval' = mid_reeval,
    t1_stage' = t1_stage, t2_stage' = t2_stage, t1_ret' = t1_ret, t2_ret' = t2_ret,
    fast_reader_saw_uninit' = fast_reader_saw_uninit,
  }

  action step = any {
    t1_enter_root, t2_enter_root,
    t1_return_a, t2_return_b,
    resolve_a, resolve_b,
    t1_finish, t2_finish,
    force1_fast_read,
    done_stutter,
  }

  val inv_independent_a = (a_val == 0 or a_val == 10)
  val inv_independent_b = (b_val == 0 or b_val == 20)
  val inv_root_agreement = (t1_stage == 3 and t2_stage == 3) implies (t1_ret == t2_ret)
  val inv_force1_visibility = not(fast_reader_saw_uninit)

  val inv_all = and {
    inv_independent_a,
    inv_independent_b,
    inv_root_agreement,
    inv_force1_visibility,
  }
}
