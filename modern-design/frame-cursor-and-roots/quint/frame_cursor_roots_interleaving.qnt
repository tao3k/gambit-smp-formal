// Finite-state interleaving model for frame cursor native bounds and sealed root scan.
module frame_cursor_roots_interleaving {
  val check_native_bounds = true
  val block_push_after_seal = true
  val require_seal_before_finish_scan = true

  val FRAME_WORDS = 3

  var cursor_pos: int
  var scanned_roots: int
  var frame_sealed: bool
  var scan_complete: bool

  action init = all {
    cursor_pos' = 0,
    scanned_roots' = 0,
    frame_sealed' = false,
    scan_complete' = false,
  }

  action push_word = all {
    not(block_push_after_seal) or not(frame_sealed),
    not(check_native_bounds) or cursor_pos < FRAME_WORDS,
    cursor_pos <= FRAME_WORDS,
    cursor_pos' = cursor_pos + 1,
    scanned_roots' = scanned_roots,
    frame_sealed' = frame_sealed,
    scan_complete' = scan_complete,
  }

  action seal_frame = all {
    not(frame_sealed),
    frame_sealed' = true,
    cursor_pos' = cursor_pos,
    scanned_roots' = scanned_roots,
    scan_complete' = scan_complete,
  }

  action scan_one_root = all {
    frame_sealed,
    scanned_roots < cursor_pos,
    scanned_roots' = scanned_roots + 1,
    cursor_pos' = cursor_pos,
    frame_sealed' = frame_sealed,
    scan_complete' = scan_complete,
  }

  action finish_scan = all {
    not(scan_complete),
    not(require_seal_before_finish_scan) or (frame_sealed and scanned_roots == cursor_pos),
    scan_complete' = true,
    cursor_pos' = cursor_pos,
    scanned_roots' = scanned_roots,
    frame_sealed' = frame_sealed,
  }

  action stutter = all {
    cursor_pos' = cursor_pos,
    scanned_roots' = scanned_roots,
    frame_sealed' = frame_sealed,
    scan_complete' = scan_complete,
  }

  action step = any {
    push_word, seal_frame, scan_one_root, finish_scan, stutter,
  }

  val inv_all = and {
    scanned_roots <= cursor_pos,
    cursor_pos <= FRAME_WORDS,
    scan_complete implies (frame_sealed and scanned_roots == cursor_pos),
  }
}
