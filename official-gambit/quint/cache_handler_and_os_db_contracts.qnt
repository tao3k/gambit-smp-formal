// -*- mode: Bluespec; -*-
// Official Gambit SMP Formal Contract:
//   1. ##reciprocal-cache non-blocking CAS exclusive ownership, dynwind-armed abort
//      safety, and monotonic precision preservation (lib/_num.scm)
//   2. ##structure-display-exception-handler-table & foreign-write-handler-table
//      CAS spinlock serialization + outside-lock callback invocation (lib/_repl.scm, lib/_io.scm)
//   3. Per-family OS database leaf mutexes (host/service/protocol/user/group) protecting
//      non-reentrant libc static buffers across ___os_user_info and ___os_user_name (lib/os_setup.c)

module cache_handler_and_os_db_contracts {
  import architecture_traits.* from "../../common/quint/architecture_traits"

  // --- 1. ##reciprocal-cache non-blocking CAS exclusive ownership ---
  var rcache_box_present: bool
  var rcache_owner: str          // "none", "t1", "t2"
  var rcache_t1_armed: bool      // dynwind after-thunk armed before CAS
  var rcache_t2_armed: bool
  var rcache_bits: int           // current cached precision (0, 10, 20)
  var rcache_max_bits: int       // ghost max precision ever stored
  var rcache_leaked: bool        // true if box lost permanently across abort
  var rcache_downgraded: bool    // true if stale writer overwrote higher precision

  // --- 2. Runtime handler-table CAS spinlock ---
  var htbl_lock: str             // "none", "t1", "t2"
  var htbl_t1_in_table: bool
  var htbl_t2_in_table: bool
  var htbl_race: bool            // concurrent table access/rehash

  // --- 3. OS database leaf mutex (user_info + user_name sharing struct passwd) ---
  var user_db_lock: str          // "none", "uinfo", "uname"
  var uinfo_reading_buf: bool
  var uname_reading_buf: bool
  var passwd_buf_race: bool

  action init = all {
    rcache_box_present' = true,
    rcache_owner' = "none",
    rcache_t1_armed' = false,
    rcache_t2_armed' = false,
    rcache_bits' = 0,
    rcache_max_bits' = 0,
    rcache_leaked' = false,
    rcache_downgraded' = false,

    htbl_lock' = "none",
    htbl_t1_in_table' = false,
    htbl_t2_in_table' = false,
    htbl_race' = false,

    user_db_lock' = "none",
    uinfo_reading_buf' = false,
    uname_reading_buf' = false,
    passwd_buf_race' = false,
  }

  // ---- Reciprocal cache actions ----
  action rcache_t1_acquire = {
    val arm_before_cas = true
    all {
      rcache_box_present == true,
      rcache_owner == "none",
      rcache_box_present' = false,
      rcache_owner' = "t1",
      rcache_t1_armed' = arm_before_cas,
      rcache_t2_armed' = rcache_t2_armed,
      rcache_bits' = rcache_bits,
      rcache_max_bits' = rcache_max_bits,
      rcache_leaked' = rcache_leaked,
      rcache_downgraded' = rcache_downgraded,
      htbl_lock' = htbl_lock, htbl_t1_in_table' = htbl_t1_in_table,
      htbl_t2_in_table' = htbl_t2_in_table, htbl_race' = htbl_race,
      user_db_lock' = user_db_lock, uinfo_reading_buf' = uinfo_reading_buf,
      uname_reading_buf' = uname_reading_buf, passwd_buf_race' = passwd_buf_race,
    }
  }

  action rcache_t2_acquire = all {
    rcache_box_present == true,
    rcache_owner == "none",
    rcache_box_present' = false,
    rcache_owner' = "t2",
    rcache_t1_armed' = rcache_t1_armed,
    rcache_t2_armed' = true,
    rcache_bits' = rcache_bits,
    rcache_max_bits' = rcache_max_bits,
    rcache_leaked' = rcache_leaked,
    rcache_downgraded' = rcache_downgraded,
    htbl_lock' = htbl_lock, htbl_t1_in_table' = htbl_t1_in_table,
    htbl_t2_in_table' = htbl_t2_in_table, htbl_race' = htbl_race,
    user_db_lock' = user_db_lock, uinfo_reading_buf' = uinfo_reading_buf,
    uname_reading_buf' = uname_reading_buf, passwd_buf_race' = passwd_buf_race,
  }

  action rcache_t1_store(bits: int): bool = {
    val check_monotonic = true
    val write_bits = if (check_monotonic and (bits <= rcache_bits)) rcache_bits else bits
    val next_max = if (bits > rcache_max_bits) bits else rcache_max_bits
    all {
      rcache_owner == "t1",
      rcache_box_present' = rcache_box_present,
      rcache_owner' = rcache_owner,
      rcache_t1_armed' = rcache_t1_armed,
      rcache_t2_armed' = rcache_t2_armed,
      rcache_bits' = write_bits,
      rcache_max_bits' = next_max,
      rcache_leaked' = rcache_leaked,
      rcache_downgraded' = (rcache_downgraded or (write_bits < next_max)),
      htbl_lock' = htbl_lock, htbl_t1_in_table' = htbl_t1_in_table,
      htbl_t2_in_table' = htbl_t2_in_table, htbl_race' = htbl_race,
      user_db_lock' = user_db_lock, uinfo_reading_buf' = uinfo_reading_buf,
      uname_reading_buf' = uname_reading_buf, passwd_buf_race' = passwd_buf_race,
    }
  }

  action rcache_t1_abort_or_release = all {
    rcache_owner == "t1",
    // If dynwind was armed before CAS, cleanup restores box; otherwise table leaks permanently!
    rcache_box_present' = rcache_t1_armed,
    rcache_owner' = "none",
    rcache_t1_armed' = false,
    rcache_t2_armed' = rcache_t2_armed,
    rcache_bits' = rcache_bits,
    rcache_max_bits' = rcache_max_bits,
    rcache_leaked' = (rcache_leaked or (not(rcache_t1_armed))),
    rcache_downgraded' = rcache_downgraded,
    htbl_lock' = htbl_lock, htbl_t1_in_table' = htbl_t1_in_table,
    htbl_t2_in_table' = htbl_t2_in_table, htbl_race' = htbl_race,
    user_db_lock' = user_db_lock, uinfo_reading_buf' = uinfo_reading_buf,
    uname_reading_buf' = uname_reading_buf, passwd_buf_race' = passwd_buf_race,
  }

  action rcache_t2_release = all {
    rcache_owner == "t2",
    rcache_box_present' = true,
    rcache_owner' = "none",
    rcache_t1_armed' = rcache_t1_armed,
    rcache_t2_armed' = false,
    rcache_bits' = rcache_bits,
    rcache_max_bits' = rcache_max_bits,
    rcache_leaked' = rcache_leaked,
    rcache_downgraded' = rcache_downgraded,
    htbl_lock' = htbl_lock, htbl_t1_in_table' = htbl_t1_in_table,
    htbl_t2_in_table' = htbl_t2_in_table, htbl_race' = htbl_race,
    user_db_lock' = user_db_lock, uinfo_reading_buf' = uinfo_reading_buf,
    uname_reading_buf' = uname_reading_buf, passwd_buf_race' = passwd_buf_race,
  }

  // ---- Handler-table CAS spinlock actions ----
  action htbl_t1_enter = {
    val use_handler_lock = true
    all {
      not(htbl_t1_in_table),
      if (use_handler_lock) (htbl_lock == "none") else true,
      htbl_lock' = if (use_handler_lock) "t1" else htbl_lock,
      htbl_t1_in_table' = true,
      htbl_t2_in_table' = htbl_t2_in_table,
      htbl_race' = (htbl_race or htbl_t2_in_table),
      rcache_box_present' = rcache_box_present, rcache_owner' = rcache_owner,
      rcache_t1_armed' = rcache_t1_armed, rcache_t2_armed' = rcache_t2_armed,
      rcache_bits' = rcache_bits, rcache_max_bits' = rcache_max_bits,
      rcache_leaked' = rcache_leaked, rcache_downgraded' = rcache_downgraded,
      user_db_lock' = user_db_lock, uinfo_reading_buf' = uinfo_reading_buf,
      uname_reading_buf' = uname_reading_buf, passwd_buf_race' = passwd_buf_race,
    }
  }

  action htbl_t2_enter = {
    val use_handler_lock = true
    all {
      not(htbl_t2_in_table),
      if (use_handler_lock) (htbl_lock == "none") else true,
      htbl_lock' = if (use_handler_lock) "t2" else htbl_lock,
      htbl_t1_in_table' = htbl_t1_in_table,
      htbl_t2_in_table' = true,
      htbl_race' = (htbl_race or htbl_t1_in_table),
      rcache_box_present' = rcache_box_present, rcache_owner' = rcache_owner,
      rcache_t1_armed' = rcache_t1_armed, rcache_t2_armed' = rcache_t2_armed,
      rcache_bits' = rcache_bits, rcache_max_bits' = rcache_max_bits,
      rcache_leaked' = rcache_leaked, rcache_downgraded' = rcache_downgraded,
      user_db_lock' = user_db_lock, uinfo_reading_buf' = uinfo_reading_buf,
      uname_reading_buf' = uname_reading_buf, passwd_buf_race' = passwd_buf_race,
    }
  }

  action htbl_t1_exit = all {
    htbl_t1_in_table,
    htbl_lock' = if (htbl_lock == "t1") "none" else htbl_lock,
    htbl_t1_in_table' = false,
    htbl_t2_in_table' = htbl_t2_in_table,
    htbl_race' = htbl_race,
    rcache_box_present' = rcache_box_present, rcache_owner' = rcache_owner,
    rcache_t1_armed' = rcache_t1_armed, rcache_t2_armed' = rcache_t2_armed,
    rcache_bits' = rcache_bits, rcache_max_bits' = rcache_max_bits,
    rcache_leaked' = rcache_leaked, rcache_downgraded' = rcache_downgraded,
    user_db_lock' = user_db_lock, uinfo_reading_buf' = uinfo_reading_buf,
    uname_reading_buf' = uname_reading_buf, passwd_buf_race' = passwd_buf_race,
  }

  action htbl_t2_exit = all {
    htbl_t2_in_table,
    htbl_lock' = if (htbl_lock == "t2") "none" else htbl_lock,
    htbl_t1_in_table' = htbl_t1_in_table,
    htbl_t2_in_table' = false,
    htbl_race' = htbl_race,
    rcache_box_present' = rcache_box_present, rcache_owner' = rcache_owner,
    rcache_t1_armed' = rcache_t1_armed, rcache_t2_armed' = rcache_t2_armed,
    rcache_bits' = rcache_bits, rcache_max_bits' = rcache_max_bits,
    rcache_leaked' = rcache_leaked, rcache_downgraded' = rcache_downgraded,
    user_db_lock' = user_db_lock, uinfo_reading_buf' = uinfo_reading_buf,
    uname_reading_buf' = uname_reading_buf, passwd_buf_race' = passwd_buf_race,
  }

  // ---- OS database leaf mutex actions (___os_user_info + ___os_user_name) ----
  action os_uinfo_enter = all {
    not(uinfo_reading_buf),
    user_db_lock == "none",
    user_db_lock' = "uinfo",
    uinfo_reading_buf' = true,
    uname_reading_buf' = uname_reading_buf,
    passwd_buf_race' = (passwd_buf_race or uname_reading_buf),
    rcache_box_present' = rcache_box_present, rcache_owner' = rcache_owner,
    rcache_t1_armed' = rcache_t1_armed, rcache_t2_armed' = rcache_t2_armed,
    rcache_bits' = rcache_bits, rcache_max_bits' = rcache_max_bits,
    rcache_leaked' = rcache_leaked, rcache_downgraded' = rcache_downgraded,
    htbl_lock' = htbl_lock, htbl_t1_in_table' = htbl_t1_in_table,
    htbl_t2_in_table' = htbl_t2_in_table, htbl_race' = htbl_race,
  }

  action os_uinfo_done_unlock = all {
    uinfo_reading_buf,
    user_db_lock' = if (user_db_lock == "uinfo") "none" else user_db_lock,
    uinfo_reading_buf' = false,
    uname_reading_buf' = uname_reading_buf,
    passwd_buf_race' = passwd_buf_race,
    rcache_box_present' = rcache_box_present, rcache_owner' = rcache_owner,
    rcache_t1_armed' = rcache_t1_armed, rcache_t2_armed' = rcache_t2_armed,
    rcache_bits' = rcache_bits, rcache_max_bits' = rcache_max_bits,
    rcache_leaked' = rcache_leaked, rcache_downgraded' = rcache_downgraded,
    htbl_lock' = htbl_lock, htbl_t1_in_table' = htbl_t1_in_table,
    htbl_t2_in_table' = htbl_t2_in_table, htbl_race' = htbl_race,
  }

  action os_uname_enter = {
    val uname_uses_user_lock = true
    all {
      not(uname_reading_buf),
      if (uname_uses_user_lock) (user_db_lock == "none") else true,
      user_db_lock' = if (uname_uses_user_lock) "uname" else user_db_lock,
      uinfo_reading_buf' = uinfo_reading_buf,
      uname_reading_buf' = true,
      passwd_buf_race' = (passwd_buf_race or uinfo_reading_buf),
      rcache_box_present' = rcache_box_present, rcache_owner' = rcache_owner,
      rcache_t1_armed' = rcache_t1_armed, rcache_t2_armed' = rcache_t2_armed,
      rcache_bits' = rcache_bits, rcache_max_bits' = rcache_max_bits,
      rcache_leaked' = rcache_leaked, rcache_downgraded' = rcache_downgraded,
      htbl_lock' = htbl_lock, htbl_t1_in_table' = htbl_t1_in_table,
      htbl_t2_in_table' = htbl_t2_in_table, htbl_race' = htbl_race,
    }
  }

  action os_uname_done_unlock = all {
    uname_reading_buf,
    user_db_lock' = if (user_db_lock == "uname") "none" else user_db_lock,
    uinfo_reading_buf' = uinfo_reading_buf,
    uname_reading_buf' = false,
    passwd_buf_race' = passwd_buf_race,
    rcache_box_present' = rcache_box_present, rcache_owner' = rcache_owner,
    rcache_t1_armed' = rcache_t1_armed, rcache_t2_armed' = rcache_t2_armed,
    rcache_bits' = rcache_bits, rcache_max_bits' = rcache_max_bits,
    rcache_leaked' = rcache_leaked, rcache_downgraded' = rcache_downgraded,
    htbl_lock' = htbl_lock, htbl_t1_in_table' = htbl_t1_in_table,
    htbl_t2_in_table' = htbl_t2_in_table, htbl_race' = htbl_race,
  }

  action step = any {
    rcache_t1_acquire,
    rcache_t2_acquire,
    rcache_t1_store(20),
    rcache_t1_store(10),
    rcache_t1_abort_or_release,
    rcache_t2_release,
    htbl_t1_enter,
    htbl_t2_enter,
    htbl_t1_exit,
    htbl_t2_exit,
    os_uinfo_enter,
    os_uinfo_done_unlock,
    os_uname_enter,
    os_uname_done_unlock,
  }

  val inv_rcache =
    not(rcache_leaked) and
    not(rcache_downgraded) and
    owner_partition_inv(
      rcache_bits,
      if (rcache_box_present) 1 else 0,
      rcache_max_bits,
      if (rcache_owner == "none") 1 else 0
    )

  val inv_htbl =
    safepoint_lock_inv(
      if (htbl_t1_in_table) 1 else 0,
      htbl_t2_in_table,
      htbl_race
    )

  val inv_os_db =
    safepoint_lock_inv(
      if (uinfo_reading_buf) 1 else 0,
      uname_reading_buf,
      passwd_buf_race
    )

  val inv_all = inv_rcache and inv_htbl and inv_os_db
}
