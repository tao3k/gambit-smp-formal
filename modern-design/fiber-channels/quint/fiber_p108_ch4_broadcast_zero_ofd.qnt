// fiber_p108_ch4_broadcast_zero_ofd.qnt
//
// Unbounded-state Quint formal model for Program P108:
//   - State-packed 4-channel select `fentry` (`meta = dmask | (armed << 4) | (flags << 8)`),
//     pre-publish linearizability, anti-ABA fresh `fentry` per fast round, SATB clear,
//     and concurrent channel senders + locked fallback.
//   - Broadcast Dekker waiter enqueue (`scnt` + `bc_seq` + `bc_closed`), 4-slot timed entry
//     (`#(est fk #f tnode)`), producer-vs-timer 5-state race, and unbounded lag clamping.

module fiber_p108_ch4_broadcast_zero_ofd {

  // --- Pure bit-packed meta helpers (unbounded int domain) ---
  pure def meta_pack(dmask: int, armed: int, flags: int): int =
    dmask + armed * 16 + flags * 256

  pure def meta_dmask(m: int): int = m % 16
  pure def meta_armed(m: int): int = (m / 16) % 16
  pure def meta_flags(m: int): int = (m / 256) % 16

  pure def meta_clear_armed(m: int): int =
    meta_dmask(m) + meta_flags(m) * 256

  pure def meta_set_armed(m: int, armed: int): int =
    meta_clear_armed(m) + armed * 16

  // --- Subsystem A: 4-Channel State-Packed Select (unbounded round_id) ---
  // ch4_phase: 0=IDLE, 1=ARMING, 2=PARKED, 3=WOKEN, 4=ABORTED, 5=LOCKED_PARKED
  var ch4_round: int
  var ch4_phase: int
  var ch4_dmask: int
  var ch4_flags: int
  var ch4_meta: int
  var ch4_fentry_fk: int       // 0=cleared, 1=live fk
  var ch4_fentry_state: int    // 0=ARMING, 1=PARKED, 2=CLAIMED, 3=ABORTED
  var ch4_wakes: int           // wakes in current round (must be <= 1)
  var ch4_stale_round: int     // round id captured by an in-flight delayed sender
  var ch4_used_fast: bool
  var ch4_ready_ch: int        // bitmask of ready channels (0..15)
  var ch4_sel_rxf_busy: bool   // whether another select occupies sel-rxf

  // --- Subsystem B: Broadcast Dekker + 4-Slot Timed Entry (unbounded seq/lag) ---
  // fbc_est: 0=ARMING, 1=PARKED, 2=WOKEN, 3=EARLY_WOKEN, 4=TIMED_OUT
  var bc_cap: int
  var bc_seq: int              // unbounded monotonically increasing publish cursor
  var bc_closed: bool
  var bc_scnt: int             // Dekker waiter count
  var sub_next: int            // unbounded subscriber read cursor
  var sub_lag: int             // unbounded accumulated lag count
  var fbc_active: bool         // whether timed park round is active
  var fbc_enqueued: bool       // whether entry is linked on bc.wait-q
  var fbc_est: int
  var fbc_entry_fk: int        // slot 1: 0=#f, 1=live fk
  var fbc_entry_tnode: int     // slot 3: 0=#f, 1=live timer node
  var fbc_wakes: int           // wakes in current round (must be <= 1)
  var fbc_prod_saw_scnt: bool  // producer saw scnt > 0 and will drain wait-q
  var fbc_bad_wake: bool       // latched if any waker/timer reads fk == 0 or double-wakes

  action init = all {
    ch4_round' = 1,
    ch4_phase' = 0,
    ch4_dmask' = 15,
    ch4_flags' = 4,
    ch4_meta' = meta_pack(15, 0, 4),
    ch4_fentry_fk' = 0,
    ch4_fentry_state' = 0,
    ch4_wakes' = 0,
    ch4_stale_round' = 0,
    ch4_used_fast' = false,
    ch4_ready_ch' = 0,
    ch4_sel_rxf_busy' = false,

    bc_cap' = 8,
    bc_seq' = 0,
    bc_closed' = false,
    bc_scnt' = 0,
    sub_next' = 0,
    sub_lag' = 0,
    fbc_active' = false,
    fbc_enqueued' = false,
    fbc_est' = 0,
    fbc_entry_fk' = 0,
    fbc_entry_tnode' = 0,
    fbc_wakes' = 0,
    fbc_prod_saw_scnt' = false,
    fbc_bad_wake' = false,
  }

  // Keep Subsystem B unchanged helper
  action keep_fbc = all {
    bc_cap' = bc_cap,
    bc_seq' = bc_seq,
    bc_closed' = bc_closed,
    bc_scnt' = bc_scnt,
    sub_next' = sub_next,
    sub_lag' = sub_lag,
    fbc_active' = fbc_active,
    fbc_enqueued' = fbc_enqueued,
    fbc_est' = fbc_est,
    fbc_entry_fk' = fbc_entry_fk,
    fbc_entry_tnode' = fbc_entry_tnode,
    fbc_wakes' = fbc_wakes,
    fbc_prod_saw_scnt' = fbc_prod_saw_scnt,
    fbc_bad_wake' = fbc_bad_wake,
  }

  // Keep Subsystem A unchanged helper
  action keep_ch4 = all {
    ch4_round' = ch4_round,
    ch4_phase' = ch4_phase,
    ch4_dmask' = ch4_dmask,
    ch4_flags' = ch4_flags,
    ch4_meta' = ch4_meta,
    ch4_fentry_fk' = ch4_fentry_fk,
    ch4_fentry_state' = ch4_fentry_state,
    ch4_wakes' = ch4_wakes,
    ch4_stale_round' = ch4_stale_round,
    ch4_used_fast' = ch4_used_fast,
    ch4_ready_ch' = ch4_ready_ch,
    ch4_sel_rxf_busy' = ch4_sel_rxf_busy,
  }

  // === Subsystem A Actions ===

  // Start fast sel-rxf arming: pre-publish fk and base meta
  action ch4_start_fast_arm = all {
    ch4_phase == 0,
    not(ch4_sel_rxf_busy),
    ch4_phase' = 1,
    ch4_used_fast' = true,
    ch4_fentry_fk' = 1,
    ch4_fentry_state' = 0,
    ch4_meta' = meta_clear_armed(ch4_meta),
    ch4_wakes' = 0,
    ch4_round' = ch4_round,
    ch4_dmask' = ch4_dmask,
    ch4_flags' = ch4_flags,
    ch4_stale_round' = ch4_stale_round,
    ch4_ready_ch' = ch4_ready_ch,
    ch4_sel_rxf_busy' = ch4_sel_rxf_busy,
    keep_fbc,
  }

  // Commit fast park: publish armed mask in meta[4..7] strictly before CAS(0 -> 1)
  action ch4_commit_fast_park = all {
    ch4_phase == 1,
    ch4_ready_ch == 0,
    ch4_fentry_state == 0,
    ch4_phase' = 2,
    ch4_meta' = meta_set_armed(ch4_meta, ch4_dmask),
    ch4_fentry_state' = 1,
    ch4_round' = ch4_round,
    ch4_dmask' = ch4_dmask,
    ch4_flags' = ch4_flags,
    ch4_fentry_fk' = ch4_fentry_fk,
    ch4_wakes' = ch4_wakes,
    ch4_stale_round' = ch4_stale_round,
    ch4_used_fast' = ch4_used_fast,
    ch4_ready_ch' = ch4_ready_ch,
    ch4_sel_rxf_busy' = ch4_sel_rxf_busy,
    keep_fbc,
  }

  // Rollback fast park (channel became ready or early signal 0->3): clear armed & fk
  action ch4_abort_fast_park = all {
    ch4_phase == 1,
    (ch4_ready_ch != 0 or ch4_fentry_state == 3),
    ch4_phase' = 4,
    ch4_fentry_state' = 3,
    ch4_fentry_fk' = 0,
    ch4_meta' = meta_clear_armed(ch4_meta),
    ch4_stale_round' = ch4_round,
    ch4_round' = ch4_round,
    ch4_dmask' = ch4_dmask,
    ch4_flags' = ch4_flags,
    ch4_wakes' = ch4_wakes,
    ch4_used_fast' = ch4_used_fast,
    ch4_ready_ch' = ch4_ready_ch,
    ch4_sel_rxf_busy' = ch4_sel_rxf_busy,
    keep_fbc,
  }

  // Concurrent sender pushes to a channel & attempts atomic wake on current fentry
  action ch4_sender_wake = all {
    (ch4_phase == 1 or ch4_phase == 2),
    ch4_ready_ch' = 1,
    ch4_fentry_state' = if (ch4_fentry_state == 1) 2 else if (ch4_fentry_state == 0) 3 else ch4_fentry_state,
    ch4_phase' = if (ch4_fentry_state == 1) 3 else ch4_phase,
    ch4_wakes' = if (ch4_fentry_state == 1) (ch4_wakes + 1) else ch4_wakes,
    ch4_stale_round' = ch4_round,
    ch4_round' = ch4_round,
    ch4_dmask' = ch4_dmask,
    ch4_flags' = ch4_flags,
    ch4_meta' = ch4_meta,
    ch4_fentry_fk' = ch4_fentry_fk,
    ch4_used_fast' = ch4_used_fast,
    ch4_sel_rxf_busy' = ch4_sel_rxf_busy,
    keep_fbc,
  }

  // Stale sender from an earlier round arrives: anti-ABA round check makes it a strict no-op
  action ch4_stale_sender_arrives = all {
    ch4_stale_round > 0,
    ch4_stale_round < ch4_round,
    keep_ch4,
    keep_fbc,
  }

  // Woken fiber runs %select-ch4-unreg-c! and clones fresh fentry for next round (anti-ABA)
  action ch4_unreg_and_next_round = all {
    (ch4_phase == 3 or ch4_phase == 4),
    ch4_round' = if (ch4_used_fast) (ch4_round + 1) else ch4_round,
    ch4_phase' = 0,
    ch4_meta' = meta_clear_armed(ch4_meta),
    ch4_fentry_fk' = 0,
    ch4_fentry_state' = 0,
    ch4_wakes' = 0,
    ch4_used_fast' = false,
    ch4_ready_ch' = 0,
    ch4_dmask' = ch4_dmask,
    ch4_flags' = ch4_flags,
    ch4_stale_round' = ch4_stale_round,
    ch4_sel_rxf_busy' = ch4_sel_rxf_busy,
    keep_fbc,
  }

  // Toggle sel-rxf busy (models concurrent select contention forcing locked fallback)
  action ch4_toggle_busy = all {
    ch4_phase == 0,
    ch4_sel_rxf_busy' = not(ch4_sel_rxf_busy),
    ch4_round' = ch4_round,
    ch4_phase' = ch4_phase,
    ch4_dmask' = ch4_dmask,
    ch4_flags' = ch4_flags,
    ch4_meta' = ch4_meta,
    ch4_fentry_fk' = ch4_fentry_fk,
    ch4_fentry_state' = ch4_fentry_state,
    ch4_wakes' = ch4_wakes,
    ch4_stale_round' = ch4_stale_round,
    ch4_used_fast' = ch4_used_fast,
    ch4_ready_ch' = ch4_ready_ch,
    keep_fbc,
  }

  // Locked fallback park (reuses read-only fentry metadata without publishing fentry to sel-rxf)
  action ch4_locked_fallback_round = all {
    ch4_phase == 0,
    ch4_sel_rxf_busy,
    ch4_phase' = 5,
    ch4_used_fast' = false,
    ch4_fentry_fk' = 0,
    ch4_wakes' = 0,
    ch4_round' = ch4_round,
    ch4_dmask' = ch4_dmask,
    ch4_flags' = ch4_flags,
    ch4_meta' = ch4_meta,
    ch4_fentry_state' = 0,
    ch4_stale_round' = ch4_stale_round,
    ch4_ready_ch' = ch4_ready_ch,
    ch4_sel_rxf_busy' = ch4_sel_rxf_busy,
    keep_fbc,
  }

  action ch4_locked_fallback_complete = all {
    ch4_phase == 5,
    ch4_phase' = 0,
    ch4_wakes' = 0,
    ch4_round' = ch4_round,
    ch4_dmask' = ch4_dmask,
    ch4_flags' = ch4_flags,
    ch4_meta' = ch4_meta,
    ch4_fentry_fk' = 0,
    ch4_fentry_state' = 0,
    ch4_stale_round' = ch4_stale_round,
    ch4_used_fast' = false,
    ch4_ready_ch' = 0,
    ch4_sel_rxf_busy' = ch4_sel_rxf_busy,
    keep_fbc,
  }

  // === Subsystem B Actions (Broadcast Dekker + 4-Slot Timed Entry) ===

  // Producer publishes one message and checks scnt after seq-cst fence
  action fbc_producer_send = all {
    not(bc_closed),
    bc_seq' = bc_seq + 1,
    fbc_prod_saw_scnt' = (fbc_prod_saw_scnt or (bc_scnt > 0)),
    bc_cap' = bc_cap,
    bc_closed' = bc_closed,
    bc_scnt' = bc_scnt,
    sub_next' = sub_next,
    sub_lag' = sub_lag,
    fbc_active' = fbc_active,
    fbc_enqueued' = fbc_enqueued,
    fbc_est' = fbc_est,
    fbc_entry_fk' = fbc_entry_fk,
    fbc_entry_tnode' = fbc_entry_tnode,
    fbc_wakes' = fbc_wakes,
    fbc_bad_wake' = fbc_bad_wake,
    keep_ch4,
  }

  // Producer closes broadcast and checks scnt after seq-cst fence
  action fbc_producer_close = all {
    not(bc_closed),
    bc_closed' = true,
    fbc_prod_saw_scnt' = (fbc_prod_saw_scnt or (bc_scnt > 0)),
    bc_cap' = bc_cap,
    bc_seq' = bc_seq,
    bc_scnt' = bc_scnt,
    sub_next' = sub_next,
    sub_lag' = sub_lag,
    fbc_active' = fbc_active,
    fbc_enqueued' = fbc_enqueued,
    fbc_est' = fbc_est,
    fbc_entry_fk' = fbc_entry_fk,
    fbc_entry_tnode' = fbc_entry_tnode,
    fbc_wakes' = fbc_wakes,
    fbc_bad_wake' = fbc_bad_wake,
    keep_ch4,
  }

  // Subscriber performs fast/locked read with lag clamping
  action fbc_sub_read_and_clamp = all {
    not(fbc_active),
    bc_seq > sub_next,
    val oldest = if (bc_seq > bc_cap) (bc_seq - bc_cap) else 0
    val clamped = if (sub_next < oldest) oldest else sub_next
    val lag_inc = if (sub_next < oldest) (oldest - sub_next) else 0
    all {
      sub_next' = clamped + 1,
      sub_lag' = sub_lag + lag_inc,
      bc_cap' = bc_cap,
      bc_seq' = bc_seq,
      bc_closed' = bc_closed,
      bc_scnt' = bc_scnt,
      fbc_active' = fbc_active,
      fbc_enqueued' = fbc_enqueued,
      fbc_est' = fbc_est,
      fbc_entry_fk' = fbc_entry_fk,
      fbc_entry_tnode' = fbc_entry_tnode,
      fbc_wakes' = fbc_wakes,
      fbc_prod_saw_scnt' = fbc_prod_saw_scnt,
      fbc_bad_wake' = fbc_bad_wake,
      keep_ch4,
    }
  }

  // Subscriber executes %fbc-try-enqueue-waiter! + pre-publish fk & tnode
  action fbc_timed_enqueue = all {
    not(fbc_active),
    not(bc_closed),
    bc_seq == sub_next,
    bc_scnt' = bc_scnt + 1,
    fbc_active' = true,
    fbc_enqueued' = true,
    fbc_est' = 0,
    fbc_entry_fk' = 1,
    fbc_entry_tnode' = 1,
    fbc_wakes' = 0,
    bc_cap' = bc_cap,
    bc_seq' = bc_seq,
    bc_closed' = bc_closed,
    sub_next' = sub_next,
    sub_lag' = sub_lag,
    fbc_prod_saw_scnt' = fbc_prod_saw_scnt,
    fbc_bad_wake' = fbc_bad_wake,
    keep_ch4,
  }

  // Subscriber commits CAS(est: 0 -> 1)
  action fbc_timed_commit_park = all {
    fbc_active,
    fbc_est == 0,
    fbc_est' = 1,
    bc_cap' = bc_cap,
    bc_seq' = bc_seq,
    bc_closed' = bc_closed,
    bc_scnt' = bc_scnt,
    sub_next' = sub_next,
    sub_lag' = sub_lag,
    fbc_active' = fbc_active,
    fbc_enqueued' = fbc_enqueued,
    fbc_entry_fk' = fbc_entry_fk,
    fbc_entry_tnode' = fbc_entry_tnode,
    fbc_wakes' = fbc_wakes,
    fbc_prod_saw_scnt' = fbc_prod_saw_scnt,
    fbc_bad_wake' = fbc_bad_wake,
    keep_ch4,
  }

  // Producer runs %fbc-wake-selects!: drains wait-q, resets scnt=0, claims timed entry
  action fbc_producer_wake_selects = all {
    fbc_prod_saw_scnt,
    bc_scnt' = 0,
    fbc_prod_saw_scnt' = false,
    fbc_enqueued' = false,
    fbc_est' = if (fbc_enqueued and fbc_est == 1) 2
               else if (fbc_enqueued and fbc_est == 0) 3
               else fbc_est,
    fbc_wakes' = if (fbc_enqueued and fbc_est == 1) (fbc_wakes + 1) else fbc_wakes,
    fbc_bad_wake' = (fbc_bad_wake or (fbc_enqueued and fbc_est == 1 and fbc_entry_fk == 0)),
    bc_cap' = bc_cap,
    bc_seq' = bc_seq,
    bc_closed' = bc_closed,
    sub_next' = sub_next,
    sub_lag' = sub_lag,
    fbc_active' = fbc_active,
    fbc_entry_fk' = fbc_entry_fk,
    fbc_entry_tnode' = fbc_entry_tnode,
    keep_ch4,
  }

  // Timer expires on 4-slot entry: 1->4 (wakes fk) or 0->4 (silent early timeout)
  action fbc_timer_fire = all {
    fbc_active,
    fbc_entry_tnode == 1,
    (fbc_est == 0 or fbc_est == 1),
    fbc_est' = 4,
    fbc_wakes' = if (fbc_est == 1) (fbc_wakes + 1) else fbc_wakes,
    fbc_bad_wake' = (fbc_bad_wake or (fbc_est == 1 and fbc_entry_fk == 0)),
    bc_cap' = bc_cap,
    bc_seq' = bc_seq,
    bc_closed' = bc_closed,
    bc_scnt' = bc_scnt,
    sub_next' = sub_next,
    sub_lag' = sub_lag,
    fbc_active' = fbc_active,
    fbc_enqueued' = fbc_enqueued,
    fbc_entry_fk' = fbc_entry_fk,
    fbc_entry_tnode' = fbc_entry_tnode,
    fbc_prod_saw_scnt' = fbc_prod_saw_scnt,
    keep_ch4,
  }

  // Woken or aborted subscriber cleans up tnode (slot 3), unlinks if needed, clears fk (slot 1)
  action fbc_timed_finish = all {
    fbc_active,
    (fbc_est == 2 or fbc_est == 3 or fbc_est == 4),
    bc_scnt' = if (fbc_enqueued and bc_scnt > 0) (bc_scnt - 1) else bc_scnt,
    fbc_enqueued' = false,
    fbc_active' = false,
    fbc_entry_fk' = 0,
    fbc_entry_tnode' = 0,
    fbc_est' = 0,
    fbc_wakes' = 0,
    bc_cap' = bc_cap,
    bc_seq' = bc_seq,
    bc_closed' = bc_closed,
    sub_next' = sub_next,
    sub_lag' = sub_lag,
    fbc_prod_saw_scnt' = fbc_prod_saw_scnt,
    fbc_bad_wake' = fbc_bad_wake,
    keep_ch4,
  }

  action step = any {
    ch4_start_fast_arm,
    ch4_commit_fast_park,
    ch4_abort_fast_park,
    ch4_sender_wake,
    ch4_stale_sender_arrives,
    ch4_unreg_and_next_round,
    ch4_toggle_busy,
    ch4_locked_fallback_round,
    ch4_locked_fallback_complete,
    fbc_producer_send,
    fbc_producer_close,
    fbc_sub_read_and_clamp,
    fbc_timed_enqueue,
    fbc_timed_commit_park,
    fbc_producer_wake_selects,
    fbc_timer_fire,
    fbc_timed_finish,
  }

  // --- Invariants ---
  val inv_meta_field_isolation =
    meta_dmask(ch4_meta) == ch4_dmask and
    meta_flags(ch4_meta) == ch4_flags and
    (if (ch4_phase == 2 or ch4_phase == 3) (meta_armed(ch4_meta) == ch4_dmask)
     else (meta_armed(ch4_meta) == 0))

  val inv_ch4_single_wake_and_prepublish =
    ch4_wakes <= 1 and
    ((ch4_phase == 2) implies (ch4_fentry_fk == 1 and ch4_fentry_state == 1)) and
    ((ch4_phase == 0) implies (ch4_fentry_fk == 0))

  val inv_fbc_dekker_no_lost_wakeup =
    not(fbc_active and fbc_est == 1 and fbc_enqueued and
        (bc_seq > sub_next or bc_closed) and
        bc_scnt == 0 and not(fbc_prod_saw_scnt))

  val inv_fbc_timed_single_wake_and_clean =
    not(fbc_bad_wake) and
    fbc_wakes <= 1 and
    ((fbc_active and fbc_est == 1) implies (fbc_entry_fk == 1 and fbc_entry_tnode == 1)) and
    (not(fbc_active) implies (fbc_entry_fk == 0 and fbc_entry_tnode == 0))

  val inv_fbc_lag_soundness =
    bc_seq >= 0 and sub_next >= 0 and sub_lag >= 0 and sub_next <= bc_seq

  val inv =
    inv_meta_field_isolation and
    inv_ch4_single_wake_and_prepublish and
    inv_fbc_dekker_no_lost_wakeup and
    inv_fbc_timed_single_wake_and_clean and
    inv_fbc_lag_soundness

  // --- 4 Blue Tests + 4 Red Bug-Injection Tests (8/8) ---

  run blue1_ch4_fast_park_wake_anti_aba_test =
    init
      .then(ch4_start_fast_arm)
      .then(ch4_commit_fast_park)
      .then(ch4_sender_wake)
      .then(ch4_unreg_and_next_round)
      .then(ch4_start_fast_arm)
      .then(ch4_stale_sender_arrives)
      .then(ch4_commit_fast_park)
      .then(all { assert(inv and ch4_round == 2 and ch4_fentry_state == 1), keep_ch4, keep_fbc })

  run blue2_ch4_contention_locked_fallback_test =
    init
      .then(ch4_toggle_busy)
      .then(ch4_locked_fallback_round)
      .then(ch4_locked_fallback_complete)
      .then(all { assert(inv and ch4_round == 1 and ch4_fentry_fk == 0), keep_ch4, keep_fbc })

  run blue3_fbc_timed_dekker_wake_and_timer_race_test =
    init
      .then(fbc_timed_enqueue)
      .then(fbc_timed_commit_park)
      .then(fbc_producer_send)
      .then(fbc_producer_wake_selects)
      .then(fbc_timed_finish)
      .then(fbc_sub_read_and_clamp)
      .then(all { assert(inv and sub_next == 1 and fbc_entry_tnode == 0), keep_ch4, keep_fbc })

  run blue4_fbc_timeout_and_lag_clamp_test =
    init
      .then(fbc_timed_enqueue)
      .then(fbc_timed_commit_park)
      .then(fbc_timer_fire)
      .then(fbc_timed_finish)
      .then(fbc_producer_send)
      .then(fbc_producer_send)
      .then(fbc_producer_send)
      .then(fbc_producer_send)
      .then(fbc_producer_send)
      .then(fbc_producer_send)
      .then(fbc_producer_send)
      .then(fbc_producer_send)
      .then(fbc_producer_send)
      .then(fbc_producer_send)
      .then(fbc_sub_read_and_clamp)
      .then(all { assert(inv and sub_lag == 2 and sub_next == 3), keep_ch4, keep_fbc })

  // Red 1: Corrupted armed shift overlaps flags -> breaks inv_meta_field_isolation
  run red1_meta_overlap_fails_test =
    init
      .then(all {
        ch4_meta' = ch4_dmask + ch4_dmask * 32 + ch4_flags * 256,
        ch4_round' = ch4_round, ch4_phase' = 2, ch4_dmask' = ch4_dmask, ch4_flags' = ch4_flags,
        ch4_fentry_fk' = 1, ch4_fentry_state' = 1, ch4_wakes' = 0, ch4_stale_round' = 0,
        ch4_used_fast' = true, ch4_ready_ch' = 0, ch4_sel_rxf_busy' = false,
        keep_fbc,
      })
      .then(all { assert(not(inv_meta_field_isolation)), keep_ch4, keep_fbc })

  // Red 2: Missing fk clear on idle -> breaks inv_ch4_single_wake_and_prepublish
  run red2_ch4_zombie_fk_fails_test =
    init
      .then(all {
        ch4_fentry_fk' = 1,
        ch4_round' = ch4_round, ch4_phase' = 0, ch4_dmask' = ch4_dmask, ch4_flags' = ch4_flags,
        ch4_meta' = ch4_meta, ch4_fentry_state' = 0, ch4_wakes' = 0, ch4_stale_round' = 0,
        ch4_used_fast' = false, ch4_ready_ch' = 0, ch4_sel_rxf_busy' = false,
        keep_fbc,
      })
      .then(all { assert(not(inv_ch4_single_wake_and_prepublish)), keep_ch4, keep_fbc })

  // Red 3: Missing Dekker fence leaves parked waiter with bc_seq > sub_next & scnt == 0
  run red3_fbc_lost_wakeup_fails_test =
    init
      .then(fbc_timed_enqueue)
      .then(fbc_timed_commit_park)
      .then(all {
        bc_seq' = bc_seq + 1,
        bc_scnt' = 0,
        fbc_prod_saw_scnt' = false,
        bc_cap' = bc_cap, bc_closed' = bc_closed, sub_next' = sub_next, sub_lag' = sub_lag,
        fbc_active' = fbc_active, fbc_enqueued' = fbc_enqueued, fbc_est' = fbc_est,
        fbc_entry_fk' = fbc_entry_fk, fbc_entry_tnode' = fbc_entry_tnode,
        fbc_wakes' = fbc_wakes, fbc_bad_wake' = fbc_bad_wake,
        keep_ch4,
      })
      .then(all { assert(not(inv_fbc_dekker_no_lost_wakeup)), keep_ch4, keep_fbc })

  // Red 4: Leaked tnode after timed finish -> breaks inv_fbc_timed_single_wake_and_clean
  run red4_fbc_leaked_tnode_fails_test =
    init
      .then(fbc_timed_enqueue)
      .then(fbc_timed_commit_park)
      .then(fbc_timer_fire)
      .then(all {
        fbc_active' = false,
        fbc_enqueued' = false,
        fbc_est' = 0,
        fbc_entry_fk' = 0,
        fbc_entry_tnode' = 1,
        fbc_wakes' = 0,
        bc_cap' = bc_cap, bc_seq' = bc_seq, bc_closed' = bc_closed, bc_scnt' = 0,
        sub_next' = sub_next, sub_lag' = sub_lag,
        fbc_prod_saw_scnt' = false, fbc_bad_wake' = false,
        keep_ch4,
      })
      .then(all { assert(not(inv_fbc_timed_single_wake_and_clean)), keep_ch4, keep_fbc })
}
