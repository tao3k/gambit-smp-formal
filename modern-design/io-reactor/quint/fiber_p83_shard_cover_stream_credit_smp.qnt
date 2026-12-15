// Program P83 (Stage M131 / Phase C184):
// Dedicated Per-Shard Driver-Coverage Token Protocol & Full-Chunk Streaming
// Read-Credit Preservation — Quint TLA+/SMP State-Space Model.
//
// Models:
//  1. 2-shard kqueue/epoll reactor (shards 0, 1) with per-shard driver_locked,
//     cover_waking (0=idle, 1=claiming, wid+2=assigned), armed_count, and
//     sibling-shard handover prior to blocking wait_owned.
//  2. OS parker (pm = parked, km = waking) with unrelated inbox-routed wakes
//     that populate km without covering any shard, proving immunity of
//     dedicated cover_waking claims + Dekker non-leakage on concurrent leave.
//  3. Byte-stream read-credit consumption (avail, r_gen, r_ready) proving
//     full-chunk bulk preservation (req_len >= 4096 && n >= req_len => UNKNOWN,
//     r_ready preserved) vs small/short exact credit clearing & stale-gen safety.

module fiber_p83_shard_cover_stream_credit_smp {
  // Shards: 0, 1; Workers: 0, 1, 2
  // cover_waking encoding: 0=idle, 1=claiming, 2=wid0, 3=wid1, 4=wid2
  var armed0: bool
  var armed1: bool
  var dl0: bool
  var dl1: bool
  var cw0: int
  var cw1: int

  // Per-worker parker state: 0=awake, 1=parked(pm), 2=waking_inbox(km), 3=waking_cover(km)
  var w0: int
  var w1: int
  var w2: int
  var w0_cov: bool
  var w1_cov: bool
  var w2_cov: bool

  // Producer mid-claim state for Dekker interleaving (0=none, 1=claimed_pm_before_cw_store)
  var prod_active: bool
  var prod_shard: int
  var prod_wid: int

  // Ghost counters for bounded-wake & liveness properties
  var cover_wakes_sh0: int
  var cover_wakes_sh1: int

  // Streaming read-credit state (avail: -1 = UNKNOWN, >=0 = byte credit)
  var r_gen: int
  var r_ready: bool
  var r_avail: int
  var kernel_bytes: int
  var spurious_clear_on_full_bulk: bool
  var stale_gen_corrupted: bool

  pure def w_state(wid: int, s0: int, s1: int, s2: int): int =
    if (wid == 0) s0 else if (wid == 1) s1 else s2

  pure def has_parked(s0: int, s1: int, s2: int): bool =
    s0 == 1 or s1 == 1 or s2 == 1

  action init = all {
    armed0' = true,
    armed1' = true,
    dl0' = false,
    dl1' = false,
    cw0' = 0,
    cw1' = 0,
    w0' = 1,
    w1' = 1,
    w2' = 1,
    w0_cov' = false,
    w1_cov' = false,
    w2_cov' = false,
    prod_active' = false,
    prod_shard' = 0,
    prod_wid' = -1,
    cover_wakes_sh0' = 0,
    cover_wakes_sh1' = 0,
    r_gen' = 1,
    r_ready' = true,
    r_avail' = 16384,
    kernel_bytes' = 65536,
    spurious_clear_on_full_bulk' = false,
    stale_gen_corrupted' = false,
  }

  // Unrelated inbox-routed wakeup moves a parked worker into km (waking_inbox = 2)
  action inbox_route_wake(wid: int): bool = all {
    w_state(wid, w0, w1, w2) == 1,
    w0' = if (wid == 0) 2 else w0,
    w1' = if (wid == 1) 2 else w1,
    w2' = if (wid == 2) 2 else w2,
    w0_cov' = w0_cov, w1_cov' = w1_cov, w2_cov' = w2_cov,
    armed0' = armed0, armed1' = armed1, dl0' = dl0, dl1' = dl1, cw0' = cw0, cw1' = cw1,
    prod_active' = prod_active, prod_shard' = prod_shard, prod_wid' = prod_wid,
    cover_wakes_sh0' = cover_wakes_sh0, cover_wakes_sh1' = cover_wakes_sh1,
    r_gen' = r_gen, r_ready' = r_ready, r_avail' = r_avail, kernel_bytes' = kernel_bytes,
    spurious_clear_on_full_bulk' = spurious_clear_on_full_bulk,
    stale_gen_corrupted' = stale_gen_corrupted,
  }

  // Phase 1 of fiber_io_ensure_shard_covered: CAS cw 0->1 & claim one parked worker pm->km
  // Ignores unrelated inbox km workers (w == 2)!
  action cover_claim_begin(si: int, wid: int): bool = all {
    not(prod_active),
    (si == 0 and armed0 and not(dl0) and cw0 == 0) or
    (si == 1 and armed1 and not(dl1) and cw1 == 0),
    w_state(wid, w0, w1, w2) == 1,
    prod_active' = true,
    prod_shard' = si,
    prod_wid' = wid,
    cw0' = if (si == 0) 1 else cw0,
    cw1' = if (si == 1) 1 else cw1,
    w0' = if (wid == 0) 3 else w0,
    w1' = if (wid == 1) 3 else w1,
    w2' = if (wid == 2) 3 else w2,
    w0_cov' = w0_cov, w1_cov' = w1_cov, w2_cov' = w2_cov,
    armed0' = armed0, armed1' = armed1, dl0' = dl0, dl1' = dl1,
    cover_wakes_sh0' = if (si == 0) cover_wakes_sh0 + 1 else cover_wakes_sh0,
    cover_wakes_sh1' = if (si == 1) cover_wakes_sh1 + 1 else cover_wakes_sh1,
    r_gen' = r_gen, r_ready' = r_ready, r_avail' = r_avail, kernel_bytes' = kernel_bytes,
    spurious_clear_on_full_bulk' = spurious_clear_on_full_bulk,
    stale_gen_corrupted' = stale_gen_corrupted,
  }

  // Phase 2 of fiber_io_ensure_shard_covered: publish cw = wid + 2 (SEQ_CST),
  // then Dekker re-check whether wid is still in km (state == 3). If worker
  // already timed out / left parker (state != 3), CAS cw (wid+2) -> 0!
  action cover_claim_publish = all {
    prod_active,
    val still_km = w_state(prod_wid, w0, w1, w2) == 3
    val tag = prod_wid + 2
    val next_cw = if (still_km) tag else 0
    all {
      prod_active' = false,
      prod_shard' = prod_shard,
      prod_wid' = -1,
      cw0' = if (prod_shard == 0 and cw0 == 1) next_cw else cw0,
      cw1' = if (prod_shard == 1 and cw1 == 1) next_cw else cw1,
      w0' = w0, w1' = w1, w2' = w2,
      w0_cov' = w0_cov, w1_cov' = w1_cov, w2_cov' = w2_cov,
      armed0' = armed0, armed1' = armed1, dl0' = dl0, dl1' = dl1,
      cover_wakes_sh0' = cover_wakes_sh0, cover_wakes_sh1' = cover_wakes_sh1,
      r_gen' = r_gen, r_ready' = r_ready, r_avail' = r_avail, kernel_bytes' = kernel_bytes,
      spurious_clear_on_full_bulk' = spurious_clear_on_full_bulk,
      stale_gen_corrupted' = stale_gen_corrupted,
    }
  }

  // Worker exits parker (wakeup, timeout, or abort_wait): clears pm|km -> 0 (SEQ_CST),
  // then scans cw0/cw1 for wid+2 and atomically clears it, taking got_cover = true.
  action worker_leave_parker(wid: int): bool = all {
    w_state(wid, w0, w1, w2) != 0,
    val mine = wid + 2
    val hit0 = (cw0 == mine)
    val hit1 = (cw1 == mine)
    val got = hit0 or hit1
    all {
      w0' = if (wid == 0) 0 else w0,
      w1' = if (wid == 1) 0 else w1,
      w2' = if (wid == 2) 0 else w2,
      w0_cov' = if (wid == 0) got else w0_cov,
      w1_cov' = if (wid == 1) got else w1_cov,
      w2_cov' = if (wid == 2) got else w2_cov,
      cw0' = if (hit0) 0 else cw0,
      cw1' = if (hit1) 0 else cw1,
      armed0' = armed0, armed1' = armed1, dl0' = dl0, dl1' = dl1,
      prod_active' = prod_active, prod_shard' = prod_shard, prod_wid' = prod_wid,
      cover_wakes_sh0' = cover_wakes_sh0, cover_wakes_sh1' = cover_wakes_sh1,
      r_gen' = r_gen, r_ready' = r_ready, r_avail' = r_avail, kernel_bytes' = kernel_bytes,
      spurious_clear_on_full_bulk' = spurious_clear_on_full_bulk,
      stale_gen_corrupted' = stale_gen_corrupted,
    }
  }

  // Awake worker acquires shard driver lease (dl: false -> true) and clears cw -> 0.
  // If sibling shard is armed & uncovered and a parked worker exists, hands over coverage.
  action worker_acquire_shard(wid: int, si: int): bool = all {
    w_state(wid, w0, w1, w2) == 0,
    (si == 0 and armed0 and not(dl0)) or (si == 1 and armed1 and not(dl1)),
    // Never overwrite a mid-claim producer slot 1 without synchronizing in cover_claim_publish
    not(prod_active and prod_shard == si),
    dl0' = if (si == 0) true else dl0,
    dl1' = if (si == 1) true else dl1,
    cw0' = if (si == 0) 0 else cw0,
    cw1' = if (si == 1) 0 else cw1,
    w0_cov' = if (wid == 0) false else w0_cov,
    w1_cov' = if (wid == 1) false else w1_cov,
    w2_cov' = if (wid == 2) false else w2_cov,
    w0' = w0, w1' = w1, w2' = w2,
    armed0' = armed0, armed1' = armed1,
    prod_active' = prod_active, prod_shard' = prod_shard, prod_wid' = prod_wid,
    cover_wakes_sh0' = if (si == 0) 0 else cover_wakes_sh0,
    cover_wakes_sh1' = if (si == 1) 0 else cover_wakes_sh1,
    r_gen' = r_gen, r_ready' = r_ready, r_avail' = r_avail, kernel_bytes' = kernel_bytes,
    spurious_clear_on_full_bulk' = spurious_clear_on_full_bulk,
    stale_gen_corrupted' = stale_gen_corrupted,
  }

  // Driver releases shard after harvest (dl: true -> false)
  action driver_release_shard(si: int): bool = all {
    (si == 0 and dl0) or (si == 1 and dl1),
    dl0' = if (si == 0) false else dl0,
    dl1' = if (si == 1) false else dl1,
    cw0' = cw0, cw1' = cw1,
    w0' = w0, w1' = w1, w2' = w2,
    w0_cov' = w0_cov, w1_cov' = w1_cov, w2_cov' = w2_cov,
    armed0' = armed0, armed1' = armed1,
    prod_active' = prod_active, prod_shard' = prod_shard, prod_wid' = prod_wid,
    cover_wakes_sh0' = cover_wakes_sh0, cover_wakes_sh1' = cover_wakes_sh1,
    r_gen' = r_gen, r_ready' = r_ready, r_avail' = r_avail, kernel_bytes' = kernel_bytes,
    spurious_clear_on_full_bulk' = spurious_clear_on_full_bulk,
    stale_gen_corrupted' = stale_gen_corrupted,
  }

  // Awake worker parks only when all armed shards are covered (Dekker io_status != 2)
  action worker_park(wid: int): bool = all {
    w_state(wid, w0, w1, w2) == 0,
    (not(armed0) or dl0) and (not(armed1) or dl1),
    w0' = if (wid == 0) 1 else w0,
    w1' = if (wid == 1) 1 else w1,
    w2' = if (wid == 2) 1 else w2,
    w0_cov' = if (wid == 0) false else w0_cov,
    w1_cov' = if (wid == 1) false else w1_cov,
    w2_cov' = if (wid == 2) false else w2_cov,
    armed0' = armed0, armed1' = armed1, dl0' = dl0, dl1' = dl1, cw0' = cw0, cw1' = cw1,
    prod_active' = prod_active, prod_shard' = prod_shard, prod_wid' = prod_wid,
    cover_wakes_sh0' = cover_wakes_sh0, cover_wakes_sh1' = cover_wakes_sh1,
    r_gen' = r_gen, r_ready' = r_ready, r_avail' = r_avail, kernel_bytes' = kernel_bytes,
    spurious_clear_on_full_bulk' = spurious_clear_on_full_bulk,
    stale_gen_corrupted' = stale_gen_corrupted,
  }

  // kevent EVFILT_READ harvest bumps r_gen, sets r_ready = true, records avail snapshot
  action kq_harvest_read(new_av: int): bool = all {
    r_gen < 100,
    r_gen' = r_gen + 1,
    r_ready' = true,
    r_avail' = new_av,
    kernel_bytes' = if (kernel_bytes < new_av) new_av else kernel_bytes,
    spurious_clear_on_full_bulk' = spurious_clear_on_full_bulk,
    stale_gen_corrupted' = stale_gen_corrupted,
    armed0' = armed0, armed1' = armed1, dl0' = dl0, dl1' = dl1, cw0' = cw0, cw1' = cw1,
    w0' = w0, w1' = w1, w2' = w2, w0_cov' = w0_cov, w1_cov' = w1_cov, w2_cov' = w2_cov,
    prod_active' = prod_active, prod_shard' = prod_shard, prod_wid' = prod_wid,
    cover_wakes_sh0' = cover_wakes_sh0, cover_wakes_sh1' = cover_wakes_sh1,
  }

  // Full-chunk streaming read (req_len = 16384 >= 4096, n = 16384 == req_len)
  action consume_full_bulk_read(seen: int): bool = all {
    r_ready,
    kernel_bytes >= 16384,
    val match_gen = (seen == r_gen)
    val next_avail = if (not(match_gen) or r_avail < 0) r_avail
                     else if (16384 >= r_avail) -1
                     else r_avail - 16384
    all {
      r_gen' = r_gen,
      r_ready' = r_ready,
      r_avail' = next_avail,
      kernel_bytes' = kernel_bytes - 16384,
      spurious_clear_on_full_bulk' = (spurious_clear_on_full_bulk or not(r_ready)),
      stale_gen_corrupted' = (stale_gen_corrupted or (not(match_gen) and next_avail != r_avail)),
      armed0' = armed0, armed1' = armed1, dl0' = dl0, dl1' = dl1, cw0' = cw0, cw1' = cw1,
      w0' = w0, w1' = w1, w2' = w2, w0_cov' = w0_cov, w1_cov' = w1_cov, w2_cov' = w2_cov,
      prod_active' = prod_active, prod_shard' = prod_shard, prod_wid' = prod_wid,
      cover_wakes_sh0' = cover_wakes_sh0, cover_wakes_sh1' = cover_wakes_sh1,
    }
  }

  // Small RPC or short read (req_len = 64 < 4096, or n < req_len): clears r_ready when n >= avail
  action consume_small_or_short_read(seen: int, n: int): bool = all {
    r_ready,
    n > 0,
    val match_gen = (seen == r_gen)
    val exhaust = (match_gen and r_avail >= 0 and n >= r_avail)
    val next_avail = if (not(match_gen) or r_avail < 0) r_avail
                     else if (n >= r_avail) 0
                     else r_avail - n
    all {
      r_gen' = r_gen,
      r_ready' = if (exhaust) false else r_ready,
      r_avail' = next_avail,
      kernel_bytes' = if (kernel_bytes >= n) kernel_bytes - n else 0,
      spurious_clear_on_full_bulk' = spurious_clear_on_full_bulk,
      stale_gen_corrupted' = (stale_gen_corrupted or (not(match_gen) and (next_avail != r_avail or exhaust))),
      armed0' = armed0, armed1' = armed1, dl0' = dl0, dl1' = dl1, cw0' = cw0, cw1' = cw1,
      w0' = w0, w1' = w1, w2' = w2, w0_cov' = w0_cov, w1_cov' = w1_cov, w2_cov' = w2_cov,
      prod_active' = prod_active, prod_shard' = prod_shard, prod_wid' = prod_wid,
      cover_wakes_sh0' = cover_wakes_sh0, cover_wakes_sh1' = cover_wakes_sh1,
    }
  }

  action step = any {
    nondet wid = oneOf(Set(0, 1, 2))
    inbox_route_wake(wid),

    nondet si = oneOf(Set(0, 1))
    nondet wid = oneOf(Set(0, 1, 2))
    cover_claim_begin(si, wid),

    cover_claim_publish,

    nondet wid = oneOf(Set(0, 1, 2))
    worker_leave_parker(wid),

    nondet wid = oneOf(Set(0, 1, 2))
    nondet si = oneOf(Set(0, 1))
    worker_acquire_shard(wid, si),

    nondet si = oneOf(Set(0, 1))
    driver_release_shard(si),

    nondet wid = oneOf(Set(0, 1, 2))
    worker_park(wid),

    nondet av = oneOf(Set(64, 16384, 32768))
    kq_harvest_read(av),

    nondet seen = oneOf(Set(r_gen, r_gen - 1))
    consume_full_bulk_read(seen),

    nondet seen = oneOf(Set(r_gen, r_gen - 1))
    nondet n = oneOf(Set(64, 4096))
    consume_small_or_short_read(seen, n),
  }

  // I1: Token Conservation (no stuck cover_waking token when target worker is not waking_cover)
  val inv_no_stuck_cover_token =
    (cw0 >= 2 implies w_state(cw0 - 2, w0, w1, w2) == 3) and
    (cw1 >= 2 implies w_state(cw1 - 2, w0, w1, w2) == 3) and
    ((cw0 == 1) implies (prod_active and prod_shard == 0)) and
    ((cw1 == 1) implies (prod_active and prod_shard == 1))

  // I2: Covered shard never retains a stale cover_waking tag
  val inv_covered_shard_clears_token =
    (dl0 implies cw0 == 0) and (dl1 implies cw1 == 0)

  // I3: Distinct cover_waking assignments (a worker cannot be assigned to both shards while waking)
  val inv_distinct_cover_workers =
    (cw0 >= 2 and cw1 >= 2) implies (cw0 != cw1)

  // I4: Streaming bulk-read credit soundness & stale-generation immutability
  val inv_stream_credit_sound =
    not(spurious_clear_on_full_bulk) and not(stale_gen_corrupted)

  val inv_all =
    inv_no_stuck_cover_token and
    inv_covered_shard_clears_token and
    inv_distinct_cover_workers and
    inv_stream_credit_sound
}
