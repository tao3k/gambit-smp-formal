// ============================================================================
// File: "fiber_p40_lf_broadcast_flocal_pctx_smp.qnt"
// Formal SMP Model for Program P40 (gambit/fiber):
//   1. Lock-Free Per-Slot Seqlock Multi-Subscriber fiber-broadcast Reader
//      (writer odd-seq -> buf -> even-seq -> state; reader lag clamp,
//       sq1/buf/sq2 validation, closed-EOF linearizability).
//   2. Inline Zero-Cross-Module fiber-local Scan & SRFI-226 Prompt-Stop Parity.
//   3. Inline Parallel-Context Capture, Cached Install, & Safe Wipe-for-Recycle.
// ============================================================================

module fiber_p40_lf_broadcast_flocal_pctx_smp {

  // --------------------------------------------------------------------------
  // Part 1: Lock-Free Per-Slot Seqlock Broadcast (cap=2, ring_cap=2, mask=1)
  // --------------------------------------------------------------------------
  var bc_tail: int           // committed tail (>= 0)
  var bc_closed: bool
  var bc_seq0: int           // per-slot seq[0]: 0, (t<<1)|1 (writing), (t+1)<<1 (ready)
  var bc_seq1: int           // per-slot seq[1]
  var bc_buf0: int           // payload stored in slot 0 (equals message sequence t)
  var bc_buf1: int           // payload stored in slot 1
  var bc_w_busy: bool        // writer currently inside slot write
  var bc_w_t: int            // message sequence currently being written

  // Subscriber state
  var sub_next: int
  var sub_lagged: int
  var sub_received: int
  var sub_eof: bool
  var sub_bad_payload: bool
  var sub_premature_eof: bool

  // --------------------------------------------------------------------------
  // Part 2: Inline fiber-local Lookup vs Prompt Boundary
  // --------------------------------------------------------------------------
  // fl_regime: 0=(tc=#f), 1=(mc=[]), 2=(mc=[guard]), 3=(mc=[prompt(default)])
  var fl_regime: int
  var fl_tc_allocated: bool
  var fl_outer_val: int      // 0=none, 1=outer_v
  var fl_inner_val: int      // 0=none, 2=inner_v
  var fl_mismatch: bool
  var fl_spurious_tc_alloc: bool

  // --------------------------------------------------------------------------
  // Part 3: Inline Parallel-Context Capture, Cached Install & Wipe-for-Recycle
  // --------------------------------------------------------------------------
  var pctx_cache_full: bool
  var pctx_cache_clean: bool
  var pctx_child_active: bool
  var pctx_child_mc_nonempty: bool
  var pctx_child_barriers_nonempty: bool
  var pctx_child_marks: int
  var pctx_child_handlers: int
  var pctx_leak_detected: bool

  action init = all {
    bc_tail' = 0,
    bc_closed' = false,
    bc_seq0' = 0,
    bc_seq1' = 0,
    bc_buf0' = -1,
    bc_buf1' = -1,
    bc_w_busy' = false,
    bc_w_t' = 0,
    sub_next' = 0,
    sub_lagged' = 0,
    sub_received' = 0,
    sub_eof' = false,
    sub_bad_payload' = false,
    sub_premature_eof' = false,

    fl_regime' = 0,
    fl_tc_allocated' = false,
    fl_outer_val' = 0,
    fl_inner_val' = 0,
    fl_mismatch' = false,
    fl_spurious_tc_alloc' = false,

    pctx_cache_full' = false,
    pctx_cache_clean' = true,
    pctx_child_active' = false,
    pctx_child_mc_nonempty' = false,
    pctx_child_barriers_nonempty' = false,
    pctx_child_marks' = 0,
    pctx_child_handlers' = 0,
    pctx_leak_detected' = false,
  }

  // --------------------------------------------------------------------------
  // Actions: Part 1 (Seqlock Broadcast Writer, Close, & Lock-Free Reader)
  // --------------------------------------------------------------------------
  // Step 1a: Writer marks slot seq odd = (t << 1) | 1
  action bc_write_begin = all {
    not(bc_closed),
    not(bc_w_busy),
    bc_tail < 8,
    val idx = bc_tail % 2
    val odd_seq = bc_tail * 2 + 1
    all {
      bc_w_busy' = true,
      bc_w_t' = bc_tail,
      bc_seq0' = if (idx == 0) odd_seq else bc_seq0,
      bc_seq1' = if (idx == 1) odd_seq else bc_seq1,
      bc_buf0' = bc_buf0,
      bc_buf1' = bc_buf1,
      bc_tail' = bc_tail,
      bc_closed' = bc_closed,
    },
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    sub_received' = sub_received,
    sub_eof' = sub_eof,
    sub_bad_payload' = sub_bad_payload,
    sub_premature_eof' = sub_premature_eof,
    fl_regime' = fl_regime,
    fl_tc_allocated' = fl_tc_allocated,
    fl_outer_val' = fl_outer_val,
    fl_inner_val' = fl_inner_val,
    fl_mismatch' = fl_mismatch,
    fl_spurious_tc_alloc' = fl_spurious_tc_alloc,
    pctx_cache_full' = pctx_cache_full,
    pctx_cache_clean' = pctx_cache_clean,
    pctx_child_active' = pctx_child_active,
    pctx_child_mc_nonempty' = pctx_child_mc_nonempty,
    pctx_child_barriers_nonempty' = pctx_child_barriers_nonempty,
    pctx_child_marks' = pctx_child_marks,
    pctx_child_handlers' = pctx_child_handlers,
    pctx_leak_detected' = pctx_leak_detected,
  }

  // Step 1b: Writer stores payload into buf[idx], commits even seq = (t+1)<<1, bumps tail
  action bc_write_commit = all {
    bc_w_busy,
    val idx = bc_w_t % 2
    val even_seq = (bc_w_t + 1) * 2
    all {
      bc_w_busy' = false,
      bc_w_t' = bc_w_t,
      bc_buf0' = if (idx == 0) bc_w_t else bc_buf0,
      bc_buf1' = if (idx == 1) bc_w_t else bc_buf1,
      bc_seq0' = if (idx == 0) even_seq else bc_seq0,
      bc_seq1' = if (idx == 1) even_seq else bc_seq1,
      bc_tail' = bc_w_t + 1,
      bc_closed' = bc_closed,
    },
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    sub_received' = sub_received,
    sub_eof' = sub_eof,
    sub_bad_payload' = sub_bad_payload,
    sub_premature_eof' = sub_premature_eof,
    fl_regime' = fl_regime,
    fl_tc_allocated' = fl_tc_allocated,
    fl_outer_val' = fl_outer_val,
    fl_inner_val' = fl_inner_val,
    fl_mismatch' = fl_mismatch,
    fl_spurious_tc_alloc' = fl_spurious_tc_alloc,
    pctx_cache_full' = pctx_cache_full,
    pctx_cache_clean' = pctx_cache_clean,
    pctx_child_active' = pctx_child_active,
    pctx_child_mc_nonempty' = pctx_child_mc_nonempty,
    pctx_child_barriers_nonempty' = pctx_child_barriers_nonempty,
    pctx_child_marks' = pctx_child_marks,
    pctx_child_handlers' = pctx_child_handlers,
    pctx_leak_detected' = pctx_leak_detected,
  }

  action bc_close = all {
    not(bc_closed),
    not(bc_w_busy),
    bc_closed' = true,
    bc_tail' = bc_tail,
    bc_seq0' = bc_seq0,
    bc_seq1' = bc_seq1,
    bc_buf0' = bc_buf0,
    bc_buf1' = bc_buf1,
    bc_w_busy' = bc_w_busy,
    bc_w_t' = bc_w_t,
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    sub_received' = sub_received,
    sub_eof' = sub_eof,
    sub_bad_payload' = sub_bad_payload,
    sub_premature_eof' = sub_premature_eof,
    fl_regime' = fl_regime,
    fl_tc_allocated' = fl_tc_allocated,
    fl_outer_val' = fl_outer_val,
    fl_inner_val' = fl_inner_val,
    fl_mismatch' = fl_mismatch,
    fl_spurious_tc_alloc' = fl_spurious_tc_alloc,
    pctx_cache_full' = pctx_cache_full,
    pctx_cache_clean' = pctx_cache_clean,
    pctx_child_active' = pctx_child_active,
    pctx_child_mc_nonempty' = pctx_child_mc_nonempty,
    pctx_child_barriers_nonempty' = pctx_child_barriers_nonempty,
    pctx_child_marks' = pctx_child_marks,
    pctx_child_handlers' = pctx_child_handlers,
    pctx_leak_detected' = pctx_leak_detected,
  }

  // Lock-free subscriber read step (single pass: clamp lag, check empty/eof, validate sq1/buf/sq2)
  action bc_lf_read = all {
    not(sub_eof),
    val oldest = if (bc_tail > 2) bc_tail - 2 else 0
    val lag_add = if (sub_next < oldest) oldest - sub_next else 0
    val nxt = if (sub_next < oldest) oldest else sub_next
    val idx = nxt % 2
    val exp_seq = (nxt + 1) * 2
    val cur_seq = if (idx == 0) bc_seq0 else bc_seq1
    val cur_val = if (idx == 0) bc_buf0 else bc_buf1
    if (nxt >= bc_tail) all {
      sub_next' = nxt,
      sub_lagged' = sub_lagged + lag_add,
      sub_received' = sub_received,
      sub_eof' = bc_closed,
      sub_bad_payload' = sub_bad_payload,
      sub_premature_eof' = (sub_premature_eof or (bc_closed and (nxt < bc_tail))),
    } else if (cur_seq == exp_seq) all {
      sub_next' = nxt + 1,
      sub_lagged' = sub_lagged + lag_add,
      sub_received' = sub_received + 1,
      sub_eof' = false,
      sub_bad_payload' = (sub_bad_payload or (cur_val != nxt)),
      sub_premature_eof' = sub_premature_eof,
    } else all {
      // Slot currently being overwritten -> retry without advancing next past nxt
      sub_next' = nxt,
      sub_lagged' = sub_lagged + lag_add,
      sub_received' = sub_received,
      sub_eof' = false,
      sub_bad_payload' = sub_bad_payload,
      sub_premature_eof' = sub_premature_eof,
    },
    bc_tail' = bc_tail,
    bc_closed' = bc_closed,
    bc_seq0' = bc_seq0,
    bc_seq1' = bc_seq1,
    bc_buf0' = bc_buf0,
    bc_buf1' = bc_buf1,
    bc_w_busy' = bc_w_busy,
    bc_w_t' = bc_w_t,
    fl_regime' = fl_regime,
    fl_tc_allocated' = fl_tc_allocated,
    fl_outer_val' = fl_outer_val,
    fl_inner_val' = fl_inner_val,
    fl_mismatch' = fl_mismatch,
    fl_spurious_tc_alloc' = fl_spurious_tc_alloc,
    pctx_cache_full' = pctx_cache_full,
    pctx_cache_clean' = pctx_cache_clean,
    pctx_child_active' = pctx_child_active,
    pctx_child_mc_nonempty' = pctx_child_mc_nonempty,
    pctx_child_barriers_nonempty' = pctx_child_barriers_nonempty,
    pctx_child_marks' = pctx_child_marks,
    pctx_child_handlers' = pctx_child_handlers,
    pctx_leak_detected' = pctx_leak_detected,
  }

  // --------------------------------------------------------------------------
  // Actions: Part 2 (Inline fiber-local Lookup vs SRFI-226 Reference)
  // --------------------------------------------------------------------------
  action fl_lookup(regime: int, outer_v: int, inner_v: int): bool = all {
    // Reference SRFI-226 semantics: prompt(default) (regime==3) stops scan at prompt
    val ref_res =
      if (regime == 0) 0
      else if (regime == 3) inner_v
      else if (inner_v != 0) inner_v
      else outer_v
    // P40 fast inline scan: regime 0 returns 0 without allocating tc;
    // regimes 1 & 2 scan marks inline; regime 3 falls back to continuation-mark-set-first
    val fast_res =
      if (regime == 0) 0
      else if (regime == 1 or regime == 2) (if (inner_v != 0) inner_v else outer_v)
      else inner_v
    val alloc_tc = (regime != 0)
    all {
      fl_regime' = regime,
      fl_tc_allocated' = alloc_tc,
      fl_outer_val' = outer_v,
      fl_inner_val' = inner_v,
      fl_mismatch' = (fl_mismatch or (fast_res != ref_res)),
      fl_spurious_tc_alloc' = (fl_spurious_tc_alloc or (regime == 0 and alloc_tc)),
    },
    bc_tail' = bc_tail,
    bc_closed' = bc_closed,
    bc_seq0' = bc_seq0,
    bc_seq1' = bc_seq1,
    bc_buf0' = bc_buf0,
    bc_buf1' = bc_buf1,
    bc_w_busy' = bc_w_busy,
    bc_w_t' = bc_w_t,
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    sub_received' = sub_received,
    sub_eof' = sub_eof,
    sub_bad_payload' = sub_bad_payload,
    sub_premature_eof' = sub_premature_eof,
    pctx_cache_full' = pctx_cache_full,
    pctx_cache_clean' = pctx_cache_clean,
    pctx_child_active' = pctx_child_active,
    pctx_child_mc_nonempty' = pctx_child_mc_nonempty,
    pctx_child_barriers_nonempty' = pctx_child_barriers_nonempty,
    pctx_child_marks' = pctx_child_marks,
    pctx_child_handlers' = pctx_child_handlers,
    pctx_leak_detected' = pctx_leak_detected,
  }

  // --------------------------------------------------------------------------
  // Actions: Part 3 (Inline Parallel-Context Spawn & Recycle)
  // --------------------------------------------------------------------------
  action pctx_spawn_child(ms: int, hs: int, bad_mc: bool, bad_bar: bool): bool = all {
    not(pctx_child_active),
    val use_cache = pctx_cache_full
    all {
      pctx_cache_full' = false,
      pctx_cache_clean' = true,
      pctx_child_active' = true,
      pctx_child_mc_nonempty' = bad_mc,
      pctx_child_barriers_nonempty' = bad_bar,
      pctx_child_marks' = ms,
      pctx_child_handlers' = hs,
      pctx_leak_detected' = (pctx_leak_detected or (use_cache and not(pctx_cache_clean))),
    },
    bc_tail' = bc_tail,
    bc_closed' = bc_closed,
    bc_seq0' = bc_seq0,
    bc_seq1' = bc_seq1,
    bc_buf0' = bc_buf0,
    bc_buf1' = bc_buf1,
    bc_w_busy' = bc_w_busy,
    bc_w_t' = bc_w_t,
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    sub_received' = sub_received,
    sub_eof' = sub_eof,
    sub_bad_payload' = sub_bad_payload,
    sub_premature_eof' = sub_premature_eof,
    fl_regime' = fl_regime,
    fl_tc_allocated' = fl_tc_allocated,
    fl_outer_val' = fl_outer_val,
    fl_inner_val' = fl_inner_val,
    fl_mismatch' = fl_mismatch,
    fl_spurious_tc_alloc' = fl_spurious_tc_alloc,
  }

  action pctx_exit_and_release = all {
    pctx_child_active,
    val can_recycle = (not(pctx_child_mc_nonempty) and not(pctx_child_barriers_nonempty))
    all {
      pctx_child_active' = false,
      pctx_child_mc_nonempty' = false,
      pctx_child_barriers_nonempty' = false,
      pctx_child_marks' = 0,
      pctx_child_handlers' = 0,
      pctx_cache_full' = if (not(pctx_cache_full) and can_recycle) true else pctx_cache_full,
      pctx_cache_clean' = if (not(pctx_cache_full) and can_recycle) true else pctx_cache_clean,
      pctx_leak_detected' = pctx_leak_detected,
    },
    bc_tail' = bc_tail,
    bc_closed' = bc_closed,
    bc_seq0' = bc_seq0,
    bc_seq1' = bc_seq1,
    bc_buf0' = bc_buf0,
    bc_buf1' = bc_buf1,
    bc_w_busy' = bc_w_busy,
    bc_w_t' = bc_w_t,
    sub_next' = sub_next,
    sub_lagged' = sub_lagged,
    sub_received' = sub_received,
    sub_eof' = sub_eof,
    sub_bad_payload' = sub_bad_payload,
    sub_premature_eof' = sub_premature_eof,
    fl_regime' = fl_regime,
    fl_tc_allocated' = fl_tc_allocated,
    fl_outer_val' = fl_outer_val,
    fl_inner_val' = fl_inner_val,
    fl_mismatch' = fl_mismatch,
    fl_spurious_tc_alloc' = fl_spurious_tc_alloc,
  }

  action step = any {
    bc_write_begin,
    bc_write_commit,
    bc_close,
    bc_lf_read,
    nondet reg = oneOf(Set(0, 1, 2, 3))
    nondet ov = oneOf(Set(0, 1))
    nondet iv = oneOf(Set(0, 2))
    fl_lookup(reg, ov, iv),
    nondet ms = oneOf(Set(0, 1))
    nondet hs = oneOf(Set(0, 1))
    nondet bmc = oneOf(Set(false, true))
    nondet bbar = oneOf(Set(false, true))
    pctx_spawn_child(ms, hs, bmc, bbar),
    pctx_exit_and_release,
  }

  val inv_bc_safety =
    not(sub_bad_payload) and
    not(sub_premature_eof) and
    (sub_received + sub_lagged == sub_next) and
    (sub_next <= bc_tail)

  val inv_flocal_parity =
    not(fl_mismatch) and
    not(fl_spurious_tc_alloc)

  val inv_pctx_recycle =
    not(pctx_leak_detected) and
    (pctx_cache_full implies pctx_cache_clean)

  val inv_all =
    inv_bc_safety and inv_flocal_parity and inv_pctx_recycle
}
