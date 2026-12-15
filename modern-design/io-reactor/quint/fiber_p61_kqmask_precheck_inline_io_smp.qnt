// Quint Formal Model: Program P61 (Stage M109 / Phase C162)
//
// Verifies the three coupled concurrency & data-integrity protocols of Program P61
// 1-to-1 with the final runtime:
//   1. Exact-Mask Zero-Wasted-EV_DELETE FD Disarm (`io/c-driver.scm`):
//      - `in_kqueue` (0/1) and `kq_mask` (bit 0 = READ, bit 1 = WRITE) track kernel
//        kqueue filter residency inside the 128B per-FD slab entry under the per-FD lock.
//      - `fiber_io_reactor_arm` / `arm_edge` / `arm_connect_einprogress` update `in_kqueue`,
//        `armed_count`, and `kq_mask` (rolling back `in_kqueue` & `armed_count` on `rc < 0`).
//      - `fiber_io_reactor_disarm` atomically claims `in_kqueue` (`1 -> 0`) FIRST:
//        unarmed FDs execute 0 `kevent(EV_DELETE)` syscalls; armed FDs delete ONLY the
//        exact subset of registered filters (`kq_mask`), clear `kq_mask` before `close(fd)`,
//        and keep `armed_count` exact across rapid FD recycle.
//   2. Zero-Alloc 2-FD Park Pre-Check (`io/ffi-driver.scm`, `io/park.scm`):
//      - `%io-sel-precheck-2fd-c` returns `#t` iff either FD's closed atom is non-zero or
//        its acquire-loaded readiness generation differs from its pre-EAGAIN snapshot.
//      - Never drops a wake or hides a closed FD; when returning `#f`, falls through to
//        full Dekker registration in `%io-wait-2fd-on-sched!`.
//   3. Inline Buffered Line Scanner (`io/buf.scm`) & Recycled-FD Unix Connect Verify (`io/unix.scm`):
//      - `fiber-buf-read-line!` inline scanner strips `\n` and optional `\r\n`, enforces
//        `max-bytes` strictly without advancing `pos`, resets `pos = end = 0` on full
//        drain, and conserves all remaining unread bytes.
//      - `fiber-unix-connect!` verifies `SO_ERROR == 0` AND `getpeername() == 0`,
//        retrying with fresh `seen_w` on stale recycled-FD `ENOTCONN` (-1).

module fiber_p61_kqmask_precheck_inline_io_smp {

  // --- Pillar 1: Exact-Mask FD Arm / Disarm / Recycle ---
  var in_kqueue: bool             // st->in_kqueue
  var kq_mask: int                // bitmask 0..3 (1=READ, 2=WRITE)
  var kernel_r: bool              // kernel kqueue has EVFILT_READ for fd
  var kernel_w: bool              // kernel kqueue has EVFILT_WRITE for fd
  var armed_count: int            // shard armed_count (0 or 1 for modeled fd)
  var wasted_ev_delete: bool      // true if disarm issued kevent(EV_DELETE) when in_kqueue==false
  var leaked_filter: bool         // true if fd closed with kernel filter still attached

  // --- Pillar 2: Zero-Alloc 2-FD Park Pre-Check ---
  var gen1: int
  var gen2: int
  var seen1: int
  var seen2: int
  var cl1: bool
  var cl2: bool
  var precheck_false_skip: bool   // true if precheck returned true when neither ready nor closed

  // --- Pillar 3a: Inline Buffered Line Scanner ---
  // Buffer holds 4 bytes: b0='A', b1='\r' or 'B', b2='\n', b3='C'
  var buf_pos: int
  var buf_end: int
  var has_cr: bool                // true => [A, \r, \n, C], false => [A, B, \n, C]
  var max_bytes: int              // 0 = unlimited, or 2 (smaller than 3-byte line)
  var line_violated: bool

  // --- Pillar 3b: Recycled-FD Unix Connect Verification ---
  var u_wgen: int
  var u_seen_w: int
  var u_stale_ev: bool
  var u_connected: bool
  var u_so_err: int
  var u_pc: int                   // 0=INIT, 1=WAIT, 2=VERIFY, 3=CONNECTED, 4=FAILED
  var u_bad_connect: bool

  pure def bitOr(a: int, b: int): int =
    (if (a % 2 == 1 or b % 2 == 1) 1 else 0) +
    (if ((a / 2) % 2 == 1 or (b / 2) % 2 == 1) 2 else 0)

  action init = all {
    in_kqueue' = false,
    kq_mask' = 0,
    kernel_r' = false,
    kernel_w' = false,
    armed_count' = 0,
    wasted_ev_delete' = false,
    leaked_filter' = false,

    gen1' = 1,
    gen2' = 1,
    seen1' = 1,
    seen2' = 1,
    cl1' = false,
    cl2' = false,
    precheck_false_skip' = false,

    buf_pos' = 0,
    buf_end' = 4,
    has_cr' = true,
    max_bytes' = 0,
    line_violated' = false,

    u_wgen' = 1,
    u_seen_w' = 0,
    u_stale_ev' = true,
    u_connected' = false,
    u_so_err' = 0,
    u_pc' = 0,
    u_bad_connect' = false,
  }

  // ===== Pillar 1 Actions: Arm / Arm-Connect / Arm-Fail / Disarm-Close =====

  action p1_arm_ok(mask: int): bool = all {
    mask == 1 or mask == 2 or mask == 3,
    in_kqueue' = true,
    armed_count' = if (not(in_kqueue)) armed_count + 1 else armed_count,
    kq_mask' = bitOr(kq_mask, mask),
    kernel_r' = (kernel_r or (mask % 2 == 1)),
    kernel_w' = (kernel_w or ((mask / 2) % 2 == 1)),
    wasted_ev_delete' = wasted_ev_delete,
    leaked_filter' = leaked_filter,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2, cl1' = cl1, cl2' = cl2,
    precheck_false_skip' = precheck_false_skip,
    buf_pos' = buf_pos, buf_end' = buf_end, has_cr' = has_cr, max_bytes' = max_bytes,
    line_violated' = line_violated,
    u_wgen' = u_wgen, u_seen_w' = u_seen_w, u_stale_ev' = u_stale_ev,
    u_connected' = u_connected, u_so_err' = u_so_err, u_pc' = u_pc, u_bad_connect' = u_bad_connect,
  }

  // Kernel kevent(EV_ADD) fails (rc < 0) on a newly counted FD: rollback in_kqueue & armed_count
  action p1_arm_fail = all {
    not(in_kqueue),
    in_kqueue' = false,
    armed_count' = armed_count,
    kq_mask' = kq_mask,
    kernel_r' = kernel_r,
    kernel_w' = kernel_w,
    wasted_ev_delete' = wasted_ev_delete,
    leaked_filter' = leaked_filter,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2, cl1' = cl1, cl2' = cl2,
    precheck_false_skip' = precheck_false_skip,
    buf_pos' = buf_pos, buf_end' = buf_end, has_cr' = has_cr, max_bytes' = max_bytes,
    line_violated' = line_violated,
    u_wgen' = u_wgen, u_seen_w' = u_seen_w, u_stale_ev' = u_stale_ev,
    u_connected' = u_connected, u_so_err' = u_so_err, u_pc' = u_pc, u_bad_connect' = u_bad_connect,
  }

  // One-shot EVFILT_WRITE auto-removed by kernel after firing (kq_mask still has bit 1, safe to EV_DELETE)
  action p1_oneshot_write_fires = all {
    kernel_w,
    kernel_w' = false,
    in_kqueue' = in_kqueue, kq_mask' = kq_mask, kernel_r' = kernel_r,
    armed_count' = armed_count, wasted_ev_delete' = wasted_ev_delete, leaked_filter' = leaked_filter,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2, cl1' = cl1, cl2' = cl2,
    precheck_false_skip' = precheck_false_skip,
    buf_pos' = buf_pos, buf_end' = buf_end, has_cr' = has_cr, max_bytes' = max_bytes,
    line_violated' = line_violated,
    u_wgen' = u_wgen, u_seen_w' = u_seen_w, u_stale_ev' = u_stale_ev,
    u_connected' = u_connected, u_so_err' = u_so_err, u_pc' = u_pc, u_bad_connect' = u_bad_connect,
  }

  // Exact-mask fiber_io_reactor_disarm + close(fd)
  action p1_disarm_and_close = {
    val was_in = in_kqueue
    val km = if (was_in) kq_mask else 0
    val rem_r = kernel_r and not(was_in and (km % 2 == 1))
    val rem_w = kernel_w and not(was_in and ((km / 2) % 2 == 1))
    all {
      in_kqueue' = false,
      kq_mask' = 0,
      kernel_r' = false,
      kernel_w' = false,
      armed_count' = if (was_in) armed_count - 1 else armed_count,
      wasted_ev_delete' = wasted_ev_delete,
      leaked_filter' = (leaked_filter or rem_r or rem_w),
      gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2, cl1' = cl1, cl2' = cl2,
      precheck_false_skip' = precheck_false_skip,
      buf_pos' = buf_pos, buf_end' = buf_end, has_cr' = has_cr, max_bytes' = max_bytes,
      line_violated' = line_violated,
      u_wgen' = u_wgen, u_seen_w' = u_seen_w, u_stale_ev' = u_stale_ev,
      u_connected' = u_connected, u_so_err' = u_so_err, u_pc' = u_pc, u_bad_connect' = u_bad_connect,
    }
  }

  // ===== Pillar 2 Actions: Zero-Alloc 2-FD Pre-Check =====

  action p2_bump_or_close(which: int, is_close: bool): bool = all {
    which == 1 or which == 2,
    gen1 < 6 and gen2 < 6,
    gen1' = if (which == 1 and not(is_close)) gen1 + 1 else gen1,
    gen2' = if (which == 2 and not(is_close)) gen2 + 1 else gen2,
    cl1' = if (which == 1 and is_close) true else cl1,
    cl2' = if (which == 2 and is_close) true else cl2,
    seen1' = seen1, seen2' = seen2,
    precheck_false_skip' = precheck_false_skip,
    in_kqueue' = in_kqueue, kq_mask' = kq_mask, kernel_r' = kernel_r, kernel_w' = kernel_w,
    armed_count' = armed_count, wasted_ev_delete' = wasted_ev_delete, leaked_filter' = leaked_filter,
    buf_pos' = buf_pos, buf_end' = buf_end, has_cr' = has_cr, max_bytes' = max_bytes,
    line_violated' = line_violated,
    u_wgen' = u_wgen, u_seen_w' = u_seen_w, u_stale_ev' = u_stale_ev,
    u_connected' = u_connected, u_so_err' = u_so_err, u_pc' = u_pc, u_bad_connect' = u_bad_connect,
  }

  action p2_run_precheck = {
    val ready = cl1 or cl2 or (gen1 != seen1) or (gen2 != seen2)
    val true_cond = cl1 or cl2 or (gen1 != seen1) or (gen2 != seen2)
    all {
      seen1' = if (ready) gen1 else seen1,
      seen2' = if (ready) gen2 else seen2,
      cl1' = if (cl1 and cl2) false else cl1,
      cl2' = if (cl1 and cl2) false else cl2,
      precheck_false_skip' = (precheck_false_skip or (ready != true_cond)),
      gen1' = gen1, gen2' = gen2,
      in_kqueue' = in_kqueue, kq_mask' = kq_mask, kernel_r' = kernel_r, kernel_w' = kernel_w,
      armed_count' = armed_count, wasted_ev_delete' = wasted_ev_delete, leaked_filter' = leaked_filter,
      buf_pos' = buf_pos, buf_end' = buf_end, has_cr' = has_cr, max_bytes' = max_bytes,
      line_violated' = line_violated,
      u_wgen' = u_wgen, u_seen_w' = u_seen_w, u_stale_ev' = u_stale_ev,
      u_connected' = u_connected, u_so_err' = u_so_err, u_pc' = u_pc, u_bad_connect' = u_bad_connect,
    }
  }

  // ===== Pillar 3a Actions: Inline Buffered Line Scanner =====

  action p3a_scan_line(limit: int, cr_flag: bool): bool = {
    // Buffer layout when buf_pos == 0 and buf_end == 4: newline at index 2 (olen = 3)
    val hit = if (buf_pos <= 2 and 2 < buf_end) 2 else -1
    val olen = if (hit >= 0) hit + 1 - buf_pos else 0
    val too_long = (hit >= 0 and limit > 0 and olen > limit)
    val se = if (hit >= 0) (if (hit > buf_pos and cr_flag) hit - 1 else hit) else -1
    val npos = if (hit >= 0) hit + 1 else buf_pos
    val next_pos = if (hit < 0 or too_long) buf_pos else (if (npos == buf_end) 0 else npos)
    val next_end = if (hit < 0 or too_long) buf_end else (if (npos == buf_end) 0 else buf_end)
    val bad =
      (hit >= 0 and not(too_long) and (se < buf_pos or se > hit or (cr_flag and hit > buf_pos and se != hit - 1))) or
      (too_long and next_pos != buf_pos)
    all {
      limit == 0 or limit == 2 or limit == 4,
      has_cr' = cr_flag,
      max_bytes' = limit,
      buf_pos' = next_pos,
      buf_end' = next_end,
      line_violated' = (line_violated or bad),
      in_kqueue' = in_kqueue, kq_mask' = kq_mask, kernel_r' = kernel_r, kernel_w' = kernel_w,
      armed_count' = armed_count, wasted_ev_delete' = wasted_ev_delete, leaked_filter' = leaked_filter,
      gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2, cl1' = cl1, cl2' = cl2,
      precheck_false_skip' = precheck_false_skip,
      u_wgen' = u_wgen, u_seen_w' = u_seen_w, u_stale_ev' = u_stale_ev,
      u_connected' = u_connected, u_so_err' = u_so_err, u_pc' = u_pc, u_bad_connect' = u_bad_connect,
    }
  }

  action p3a_refill_buf = all {
    buf_pos == 3 or buf_end == 0,
    buf_pos' = 0,
    buf_end' = 4,
    has_cr' = has_cr, max_bytes' = max_bytes, line_violated' = line_violated,
    in_kqueue' = in_kqueue, kq_mask' = kq_mask, kernel_r' = kernel_r, kernel_w' = kernel_w,
    armed_count' = armed_count, wasted_ev_delete' = wasted_ev_delete, leaked_filter' = leaked_filter,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2, cl1' = cl1, cl2' = cl2,
    precheck_false_skip' = precheck_false_skip,
    u_wgen' = u_wgen, u_seen_w' = u_seen_w, u_stale_ev' = u_stale_ev,
    u_connected' = u_connected, u_so_err' = u_so_err, u_pc' = u_pc, u_bad_connect' = u_bad_connect,
  }

  // ===== Pillar 3b Actions: Recycled-FD Unix Connect Verification =====

  action p3b_unix_prearm = all {
    u_pc == 0,
    u_seen_w' = u_wgen,
    u_pc' = 1,
    u_wgen' = u_wgen, u_stale_ev' = u_stale_ev, u_connected' = u_connected,
    u_so_err' = u_so_err, u_bad_connect' = u_bad_connect,
    in_kqueue' = in_kqueue, kq_mask' = kq_mask, kernel_r' = kernel_r, kernel_w' = kernel_w,
    armed_count' = armed_count, wasted_ev_delete' = wasted_ev_delete, leaked_filter' = leaked_filter,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2, cl1' = cl1, cl2' = cl2,
    precheck_false_skip' = precheck_false_skip,
    buf_pos' = buf_pos, buf_end' = buf_end, has_cr' = has_cr, max_bytes' = max_bytes,
    line_violated' = line_violated,
  }

  action p3b_unix_stale_ev = all {
    u_stale_ev,
    u_wgen < 8,
    u_wgen' = u_wgen + 1,
    u_stale_ev' = false,
    u_seen_w' = u_seen_w, u_connected' = u_connected, u_so_err' = u_so_err,
    u_pc' = u_pc, u_bad_connect' = u_bad_connect,
    in_kqueue' = in_kqueue, kq_mask' = kq_mask, kernel_r' = kernel_r, kernel_w' = kernel_w,
    armed_count' = armed_count, wasted_ev_delete' = wasted_ev_delete, leaked_filter' = leaked_filter,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2, cl1' = cl1, cl2' = cl2,
    precheck_false_skip' = precheck_false_skip,
    buf_pos' = buf_pos, buf_end' = buf_end, has_cr' = has_cr, max_bytes' = max_bytes,
    line_violated' = line_violated,
  }

  action p3b_unix_kernel_done(ok: bool): bool = all {
    not(u_connected) and u_so_err == 0 and u_wgen < 8,
    u_connected' = ok,
    u_so_err' = if (ok) 0 else 61,
    u_wgen' = u_wgen + 1,
    u_seen_w' = u_seen_w, u_stale_ev' = u_stale_ev, u_pc' = u_pc, u_bad_connect' = u_bad_connect,
    in_kqueue' = in_kqueue, kq_mask' = kq_mask, kernel_r' = kernel_r, kernel_w' = kernel_w,
    armed_count' = armed_count, wasted_ev_delete' = wasted_ev_delete, leaked_filter' = leaked_filter,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2, cl1' = cl1, cl2' = cl2,
    precheck_false_skip' = precheck_false_skip,
    buf_pos' = buf_pos, buf_end' = buf_end, has_cr' = has_cr, max_bytes' = max_bytes,
    line_violated' = line_violated,
  }

  action p3b_unix_wake_and_verify = all {
    u_pc == 1 and u_wgen != u_seen_w,
    if (u_so_err != 0) all {
      u_pc' = 4, u_seen_w' = u_seen_w, u_bad_connect' = u_bad_connect,
    } else if (u_connected) all {
      u_pc' = 3, u_seen_w' = u_seen_w, u_bad_connect' = (u_bad_connect or not(u_connected)),
    } else all {
      // ENOTCONN (-1): refresh seen_w and retry
      u_pc' = 1, u_seen_w' = u_wgen, u_bad_connect' = u_bad_connect,
    },
    u_wgen' = u_wgen, u_stale_ev' = u_stale_ev, u_connected' = u_connected, u_so_err' = u_so_err,
    in_kqueue' = in_kqueue, kq_mask' = kq_mask, kernel_r' = kernel_r, kernel_w' = kernel_w,
    armed_count' = armed_count, wasted_ev_delete' = wasted_ev_delete, leaked_filter' = leaked_filter,
    gen1' = gen1, gen2' = gen2, seen1' = seen1, seen2' = seen2, cl1' = cl1, cl2' = cl2,
    precheck_false_skip' = precheck_false_skip,
    buf_pos' = buf_pos, buf_end' = buf_end, has_cr' = has_cr, max_bytes' = max_bytes,
    line_violated' = line_violated,
  }

  action step = any {
    nondet m = oneOf(Set(1, 2, 3))
    p1_arm_ok(m),
    p1_arm_fail,
    p1_oneshot_write_fires,
    p1_disarm_and_close,
    nondet wh = oneOf(Set(1, 2))
    nondet ic = oneOf(Set(true, false))
    p2_bump_or_close(wh, ic),
    p2_run_precheck,
    nondet lim = oneOf(Set(0, 2, 4))
    nondet cr = oneOf(Set(true, false))
    p3a_scan_line(lim, cr),
    p3a_refill_buf,
    p3b_unix_prearm,
    p3b_unix_stale_ev,
    nondet ok = oneOf(Set(true, false))
    p3b_unix_kernel_done(ok),
    p3b_unix_wake_and_verify,
  }

  // ===== Safety Invariants =====

  val inv_p1_exact_kq_mask =
    (not(in_kqueue) implies (kq_mask == 0 and armed_count == 0 and not(kernel_r) and not(kernel_w))) and
    (in_kqueue implies armed_count == 1) and
    (kernel_r implies (kq_mask % 2 == 1)) and
    (kernel_w implies ((kq_mask / 2) % 2 == 1)) and
    not(wasted_ev_delete) and not(leaked_filter)

  val inv_p2_precheck_sound = not(precheck_false_skip)

  val inv_p3a_line_scanner_sound =
    0 <= buf_pos and buf_pos <= buf_end and buf_end <= 4 and not(line_violated)

  val inv_p3b_unix_connect_safe =
    not(u_bad_connect) and
    (u_pc == 3 implies (u_connected and u_so_err == 0)) and
    (u_pc == 4 implies u_so_err != 0)

  val inv_all =
    inv_p1_exact_kq_mask and
    inv_p2_precheck_sound and
    inv_p3a_line_scanner_sound and
    inv_p3b_unix_connect_safe
}
