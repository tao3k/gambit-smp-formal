// Quint Multi-Actor Interleaving Model:
// Device Port Byte-Position Serialization & Close-Device Waiter Wakeup (`lib/_io.scm`).

module device_port_seek_and_close_interleaving {
  val seek_uses_port_mutex_and_recheck = true
  val close_signals_device_condvar = true

  var port_mutex_owner: str    // "none" | "reader" | "writer" | "seeker" | "closer"
  var file_offset: int         // 0 | 1
  var rbuf_has_byte: bool
  var rbuf_offset: int
  var wbuf_has_byte: bool
  var wbuf_offset: int
  var port_open: bool
  var reader_waiting_io: bool
  var closer_done: bool
  var seeker_phase: str        // "idle" | "flushed" | "done"
  var stale_read_bug: bool
  var misplaced_write_bug: bool
  var deadlock_bug: bool

  action init = all {
    port_mutex_owner' = "none",
    file_offset' = 0,
    rbuf_has_byte' = false,
    rbuf_offset' = 0,
    wbuf_has_byte' = false,
    wbuf_offset' = 0,
    port_open' = true,
    reader_waiting_io' = false,
    closer_done' = false,
    seeker_phase' = "idle",
    stale_read_bug' = false,
    misplaced_write_bug' = false,
    deadlock_bug' = false,
  }

  action reader_fill_or_wait = all {
    port_open,
    port_mutex_owner == "none",
    not(reader_waiting_io),
    any {
      all {
        rbuf_has_byte' = true,
        rbuf_offset' = file_offset,
        reader_waiting_io' = reader_waiting_io,
      },
      all {
        rbuf_has_byte' = rbuf_has_byte,
        rbuf_offset' = rbuf_offset,
        reader_waiting_io' = true,
      },
    },
    port_mutex_owner' = port_mutex_owner,
    file_offset' = file_offset,
    wbuf_has_byte' = wbuf_has_byte,
    wbuf_offset' = wbuf_offset,
    port_open' = port_open,
    closer_done' = closer_done,
    seeker_phase' = seeker_phase,
    stale_read_bug' = stale_read_bug,
    misplaced_write_bug' = misplaced_write_bug,
    deadlock_bug' = deadlock_bug,
  }

  action writer_buffer_byte = all {
    port_open,
    port_mutex_owner == "none",
    not(wbuf_has_byte),
    wbuf_has_byte' = true,
    wbuf_offset' = file_offset,
    port_mutex_owner' = port_mutex_owner,
    file_offset' = file_offset,
    rbuf_has_byte' = rbuf_has_byte,
    rbuf_offset' = rbuf_offset,
    port_open' = port_open,
    reader_waiting_io' = reader_waiting_io,
    closer_done' = closer_done,
    seeker_phase' = seeker_phase,
    stale_read_bug' = stale_read_bug,
    misplaced_write_bug' = misplaced_write_bug,
    deadlock_bug' = deadlock_bug,
  }

  action writer_flush = all {
    port_mutex_owner == "none",
    wbuf_has_byte,
    misplaced_write_bug' = (misplaced_write_bug or (wbuf_offset != file_offset)),
    wbuf_has_byte' = false,
    wbuf_offset' = wbuf_offset,
    port_mutex_owner' = port_mutex_owner,
    file_offset' = file_offset,
    rbuf_has_byte' = rbuf_has_byte,
    rbuf_offset' = rbuf_offset,
    port_open' = port_open,
    reader_waiting_io' = reader_waiting_io,
    closer_done' = closer_done,
    seeker_phase' = seeker_phase,
    stale_read_bug' = stale_read_bug,
    deadlock_bug' = deadlock_bug,
  }

  action seeker_force_output = all {
    port_open,
    port_mutex_owner == "none",
    seeker_phase == "idle",
    misplaced_write_bug' = (misplaced_write_bug or (wbuf_has_byte and wbuf_offset != file_offset)),
    wbuf_has_byte' = false,
    seeker_phase' = "flushed",
    port_mutex_owner' = port_mutex_owner,
    file_offset' = file_offset,
    rbuf_has_byte' = rbuf_has_byte,
    rbuf_offset' = rbuf_offset,
    wbuf_offset' = wbuf_offset,
    port_open' = port_open,
    reader_waiting_io' = reader_waiting_io,
    closer_done' = closer_done,
    stale_read_bug' = stale_read_bug,
    deadlock_bug' = deadlock_bug,
  }

  action seeker_commit_seek = all {
    port_open,
    port_mutex_owner == "none",
    seeker_phase == "flushed",
    if (seek_uses_port_mutex_and_recheck and wbuf_has_byte) all {
      seeker_phase' = "idle",
      file_offset' = file_offset,
      rbuf_has_byte' = rbuf_has_byte,
      stale_read_bug' = stale_read_bug,
    } else all {
      seeker_phase' = "done",
      file_offset' = 1,
      rbuf_has_byte' = if (seek_uses_port_mutex_and_recheck) false else rbuf_has_byte,
      stale_read_bug' = (stale_read_bug or (not(seek_uses_port_mutex_and_recheck) and rbuf_has_byte and rbuf_offset != 1)),
    },
    port_mutex_owner' = port_mutex_owner,
    rbuf_offset' = rbuf_offset,
    wbuf_has_byte' = wbuf_has_byte,
    wbuf_offset' = wbuf_offset,
    port_open' = port_open,
    reader_waiting_io' = reader_waiting_io,
    closer_done' = closer_done,
    misplaced_write_bug' = misplaced_write_bug,
    deadlock_bug' = deadlock_bug,
  }

  action closer_close_device = all {
    port_open,
    port_mutex_owner == "none",
    port_open' = false,
    closer_done' = true,
    reader_waiting_io' = if (close_signals_device_condvar) false else reader_waiting_io,
    port_mutex_owner' = port_mutex_owner,
    file_offset' = file_offset,
    rbuf_has_byte' = rbuf_has_byte,
    rbuf_offset' = rbuf_offset,
    wbuf_has_byte' = wbuf_has_byte,
    wbuf_offset' = wbuf_offset,
    seeker_phase' = seeker_phase,
    stale_read_bug' = stale_read_bug,
    misplaced_write_bug' = misplaced_write_bug,
    deadlock_bug' = deadlock_bug,
  }

  action stutter = all {
    port_mutex_owner' = port_mutex_owner,
    file_offset' = file_offset,
    rbuf_has_byte' = rbuf_has_byte,
    rbuf_offset' = rbuf_offset,
    wbuf_has_byte' = wbuf_has_byte,
    wbuf_offset' = wbuf_offset,
    port_open' = port_open,
    reader_waiting_io' = reader_waiting_io,
    closer_done' = closer_done,
    seeker_phase' = seeker_phase,
    stale_read_bug' = stale_read_bug,
    misplaced_write_bug' = misplaced_write_bug,
    deadlock_bug' = deadlock_bug,
  }

  action step = any {
    reader_fill_or_wait,
    writer_buffer_byte,
    writer_flush,
    seeker_force_output,
    seeker_commit_seek,
    closer_close_device,
    stutter,
  }

  val inv_no_stale_rbuf = not(stale_read_bug)
  val inv_no_misplaced_wbuf = not(misplaced_write_bug)
  val inv_no_stranded_waiter_after_close = closer_done implies not(reader_waiting_io)
  val inv_no_deadlock = not(deadlock_bug)

  val inv_all = and {
    inv_no_stale_rbuf,
    inv_no_misplaced_wbuf,
    inv_no_stranded_waiter_after_close,
    inv_no_deadlock,
  }
}
