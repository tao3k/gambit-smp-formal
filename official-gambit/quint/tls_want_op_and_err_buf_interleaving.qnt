// Quint Multi-Actor Interleaving Model:
// OpenSSL TCP select want_op Atomic CAS Reset (`lib/os_io.c`) and
// Reentrant Stack-Buffer OS/TLS Error Formatting (`lib/os_base.c`).

module tls_want_op_and_err_buf_interleaving {
  val select_uses_atomic_want_op = true
  val err_fmt_uses_stack_buf = true

  var tls_alive: bool
  var want_op_inited: bool
  var want_op_val: int         // 0 = FOR_READING, 1 = FOR_WRITING
  var select_phase: str        // "idle" | "loaded"
  var select_obs_op: int
  var tls_race_bug: bool
  var want_op_clobber_bug: bool

  var static_err_buf: int
  var t1_phase: str            // "idle" | "formatted" | "done"
  var t1_buf: int
  var t2_phase: str            // "idle" | "formatted" | "done"
  var t2_buf: int
  var err_buf_corrupted: bool

  action init = all {
    tls_alive' = true,
    want_op_inited' = select_uses_atomic_want_op,
    want_op_val' = 0,
    select_phase' = "idle",
    select_obs_op' = 0,
    tls_race_bug' = false,
    want_op_clobber_bug' = false,
    static_err_buf' = 0,
    t1_phase' = "idle",
    t1_buf' = 0,
    t2_phase' = "idle",
    t2_buf' = 0,
    err_buf_corrupted' = false,
  }

  action close_frees_tls = all {
    tls_alive,
    tls_alive' = false,
    want_op_inited' = want_op_inited,
    want_op_val' = want_op_val,
    select_phase' = select_phase,
    select_obs_op' = select_obs_op,
    tls_race_bug' = tls_race_bug,
    want_op_clobber_bug' = want_op_clobber_bug,
    static_err_buf' = static_err_buf,
    t1_phase' = t1_phase,
    t1_buf' = t1_buf,
    t2_phase' = t2_phase,
    t2_buf' = t2_buf,
    err_buf_corrupted' = err_buf_corrupted,
  }

  action ssl_read_sets_want_write = all {
    tls_alive,
    want_op_inited' = true,
    want_op_val' = 1,
    tls_alive' = tls_alive,
    select_phase' = select_phase,
    select_obs_op' = select_obs_op,
    tls_race_bug' = tls_race_bug,
    want_op_clobber_bug' = want_op_clobber_bug,
    static_err_buf' = static_err_buf,
    t1_phase' = t1_phase,
    t1_buf' = t1_buf,
    t2_phase' = t2_phase,
    t2_buf' = t2_buf,
    err_buf_corrupted' = err_buf_corrupted,
  }

  action selector_load_want_op = all {
    select_phase == "idle",
    select_phase' = "loaded",
    select_obs_op' = want_op_val,
    tls_race_bug' = (tls_race_bug or (not(want_op_inited)) or (not(select_uses_atomic_want_op) and not(tls_alive))),
    tls_alive' = tls_alive,
    want_op_inited' = want_op_inited,
    want_op_val' = want_op_val,
    want_op_clobber_bug' = want_op_clobber_bug,
    static_err_buf' = static_err_buf,
    t1_phase' = t1_phase,
    t1_buf' = t1_buf,
    t2_phase' = t2_phase,
    t2_buf' = t2_buf,
    err_buf_corrupted' = err_buf_corrupted,
  }

  action selector_reset_want_op = all {
    select_phase == "loaded",
    select_phase' = "idle",
    if (select_uses_atomic_want_op) all {
      want_op_val' = if (want_op_val == select_obs_op) 0 else want_op_val,
      want_op_clobber_bug' = want_op_clobber_bug,
    } else all {
      want_op_clobber_bug' = (want_op_clobber_bug or (want_op_val != select_obs_op)),
      want_op_val' = 0,
    },
    tls_alive' = tls_alive,
    want_op_inited' = want_op_inited,
    select_obs_op' = select_obs_op,
    tls_race_bug' = tls_race_bug,
    static_err_buf' = static_err_buf,
    t1_phase' = t1_phase,
    t1_buf' = t1_buf,
    t2_phase' = t2_phase,
    t2_buf' = t2_buf,
    err_buf_corrupted' = err_buf_corrupted,
  }

  action t1_format_err = all {
    t1_phase == "idle",
    t1_phase' = "formatted",
    t1_buf' = 11,
    static_err_buf' = if (err_fmt_uses_stack_buf) static_err_buf else 11,
    tls_alive' = tls_alive,
    want_op_inited' = want_op_inited,
    want_op_val' = want_op_val,
    select_phase' = select_phase,
    select_obs_op' = select_obs_op,
    tls_race_bug' = tls_race_bug,
    want_op_clobber_bug' = want_op_clobber_bug,
    t2_phase' = t2_phase,
    t2_buf' = t2_buf,
    err_buf_corrupted' = err_buf_corrupted,
  }

  action t2_format_err = all {
    t2_phase == "idle",
    t2_phase' = "formatted",
    t2_buf' = 22,
    static_err_buf' = if (err_fmt_uses_stack_buf) static_err_buf else 22,
    tls_alive' = tls_alive,
    want_op_inited' = want_op_inited,
    want_op_val' = want_op_val,
    select_phase' = select_phase,
    select_obs_op' = select_obs_op,
    tls_race_bug' = tls_race_bug,
    want_op_clobber_bug' = want_op_clobber_bug,
    t1_phase' = t1_phase,
    t1_buf' = t1_buf,
    err_buf_corrupted' = err_buf_corrupted,
  }

  action t1_copy_err_to_scm = all {
    t1_phase == "formatted",
    t1_phase' = "done",
    val observed = if (err_fmt_uses_stack_buf) t1_buf else static_err_buf
    err_buf_corrupted' = (err_buf_corrupted or (observed != 11)),
    tls_alive' = tls_alive,
    want_op_inited' = want_op_inited,
    want_op_val' = want_op_val,
    select_phase' = select_phase,
    select_obs_op' = select_obs_op,
    tls_race_bug' = tls_race_bug,
    want_op_clobber_bug' = want_op_clobber_bug,
    static_err_buf' = static_err_buf,
    t1_buf' = t1_buf,
    t2_phase' = t2_phase,
    t2_buf' = t2_buf,
  }

  action stutter = all {
    tls_alive' = tls_alive,
    want_op_inited' = want_op_inited,
    want_op_val' = want_op_val,
    select_phase' = select_phase,
    select_obs_op' = select_obs_op,
    tls_race_bug' = tls_race_bug,
    want_op_clobber_bug' = want_op_clobber_bug,
    static_err_buf' = static_err_buf,
    t1_phase' = t1_phase,
    t1_buf' = t1_buf,
    t2_phase' = t2_phase,
    t2_buf' = t2_buf,
    err_buf_corrupted' = err_buf_corrupted,
  }

  action step = any {
    close_frees_tls,
    ssl_read_sets_want_write,
    selector_load_want_op,
    selector_reset_want_op,
    t1_format_err,
    t2_format_err,
    t1_copy_err_to_scm,
    stutter,
  }

  val inv_no_tls_select_race = not(tls_race_bug) and not(want_op_clobber_bug)
  val inv_no_err_buf_corruption = not(err_buf_corrupted)
  val inv_all = inv_no_tls_select_race and inv_no_err_buf_corruption
}
