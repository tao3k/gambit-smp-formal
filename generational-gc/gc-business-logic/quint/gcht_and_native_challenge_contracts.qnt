// AUTO-GENERATED from generational-gc/gc-business-logic/lean/GcBusinessQuintSpecs.lean
// Single-source LeanPoo.Quint POO prototype + 5 oracle-preserving GC hash-table & native real-bug mutants.

module gcht_and_native_challenge_contracts {
  var gcht_key_moved: bool
  var gcht_enclave_trapped: bool
  var gcht_rehashing_leaked: bool
  var gcht_rehashing: bool
  var gcht_tags_flipped: bool
  var gcht_cursor_count: int
  var gcht_copy_reader_active: bool
  var gcht_copy_saw_flipped_tag: bool
  var stmt_int_peak: int
  var stmt_f64_peak: int
  var stmt_admitted_int_peak: int
  var stmt_admitted_f64_peak: int
  var cmp_imm_val: int
  var cmp_imm_encoded: int
  var cmp_imm_truncated: bool

  action init = all {
    gcht_key_moved' = true,
    gcht_enclave_trapped' = false,
    gcht_rehashing_leaked' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_cursor_count' = 0,
    gcht_copy_reader_active' = false,
    gcht_copy_saw_flipped_tag' = false,
    stmt_int_peak' = 10,
    stmt_f64_peak' = 6,
    stmt_admitted_int_peak' = 4,
    stmt_admitted_f64_peak' = 4,
    cmp_imm_val' = 4096,
    cmp_imm_encoded' = 4096,
    cmp_imm_truncated' = false,
  }

  action enclave_ref_external_gcht_with_key_moved: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    gcht_enclave_trapped' = true,
    gcht_rehashing_leaked' = false,
    gcht_key_moved' = gcht_key_moved, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action pin_gcht_reader_cursor: bool = all {
    (gcht_rehashing == false),
    (gcht_cursor_count < 4),
    gcht_cursor_count' = (gcht_cursor_count + 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action unpin_gcht_reader_cursor: bool = all {
    (gcht_cursor_count > (if (gcht_copy_reader_active) 1 else 0)),
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_exclusive_gcht_rehash: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    (gcht_cursor_count == 0),
    gcht_rehashing' = true,
    gcht_tags_flipped' = true,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_exclusive_gcht_rehash: bool = all {
    (gcht_rehashing == true),
    gcht_key_moved' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak,
    stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_gcht_copy_rehash_reader: bool = all {
    (gcht_rehashing == false),
    (gcht_copy_reader_active == false),
    gcht_copy_reader_active' = true,
    gcht_cursor_count' = (gcht_cursor_count + 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_gcht_copy_rehash_reader: bool = all {
    (gcht_copy_reader_active == true),
    (gcht_cursor_count > 0),
    gcht_copy_reader_active' = false,
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action admit_arm64_stmt_within_ceiling: bool = all {
    (stmt_int_peak <= 12),
    (stmt_f64_peak <= 7),
    stmt_admitted_int_peak' = stmt_int_peak,
    stmt_admitted_f64_peak' = stmt_f64_peak,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action emit_arm64_cmp_4096_faithful: bool = all {
    (cmp_imm_val == 4096),
    cmp_imm_encoded' = cmp_imm_val,
    cmp_imm_truncated' = false,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak,
    cmp_imm_val' = cmp_imm_val,
  }

  action step = any {
    enclave_ref_external_gcht_with_key_moved,
    pin_gcht_reader_cursor,
    unpin_gcht_reader_cursor,
    start_exclusive_gcht_rehash,
    finish_exclusive_gcht_rehash,
    start_gcht_copy_rehash_reader,
    finish_gcht_copy_rehash_reader,
    admit_arm64_stmt_within_ceiling,
    emit_arm64_cmp_4096_faithful,
  }

  val no_noEnclaveRehashingLockLeak = not((gcht_rehashing_leaked == true))
  val no_noRehashWhileCursorPinned = not(((gcht_rehashing == true) and (gcht_cursor_count > 0)))
  val no_noCopyReaderSeeingFlippedTags = not(((gcht_copy_saw_flipped_tag == true) or ((gcht_copy_reader_active == true) and (gcht_tags_flipped == true))))
  val no_noArm64StmtScratchOrD8Clobber = not(((stmt_admitted_int_peak > 12) or (stmt_admitted_f64_peak > 7)))
  val no_noArm64CmpImm12BitWrap = not(((cmp_imm_truncated == true) or not((cmp_imm_encoded == cmp_imm_val))))

  val invAll = all {
    no_noEnclaveRehashingLockLeak,
    no_noRehashWhileCursorPinned,
    no_noCopyReaderSeeingFlippedTags,
    no_noArm64StmtScratchOrD8Clobber,
    no_noArm64CmpImm12BitWrap,
  }

  run safeGchtAndNativeChallengeLifecycleTest =
    init
      .then(enclave_ref_external_gcht_with_key_moved)
      .then(pin_gcht_reader_cursor)
      .then(unpin_gcht_reader_cursor)
      .then(start_exclusive_gcht_rehash)
      .then(finish_exclusive_gcht_rehash)
      .then(start_gcht_copy_rehash_reader)
      .then(finish_gcht_copy_rehash_reader)
      .then(admit_arm64_stmt_within_ceiling)
      .then(emit_arm64_cmp_4096_faithful)
      .expect(invAll)
}

module neg_enclave_gcht_rehashing_lock_leak {
  var gcht_key_moved: bool
  var gcht_enclave_trapped: bool
  var gcht_rehashing_leaked: bool
  var gcht_rehashing: bool
  var gcht_tags_flipped: bool
  var gcht_cursor_count: int
  var gcht_copy_reader_active: bool
  var gcht_copy_saw_flipped_tag: bool
  var stmt_int_peak: int
  var stmt_f64_peak: int
  var stmt_admitted_int_peak: int
  var stmt_admitted_f64_peak: int
  var cmp_imm_val: int
  var cmp_imm_encoded: int
  var cmp_imm_truncated: bool

  action init = all {
    gcht_key_moved' = true,
    gcht_enclave_trapped' = false,
    gcht_rehashing_leaked' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_cursor_count' = 0,
    gcht_copy_reader_active' = false,
    gcht_copy_saw_flipped_tag' = false,
    stmt_int_peak' = 10,
    stmt_f64_peak' = 6,
    stmt_admitted_int_peak' = 4,
    stmt_admitted_f64_peak' = 4,
    cmp_imm_val' = 4096,
    cmp_imm_encoded' = 4096,
    cmp_imm_truncated' = false,
  }

  action enclave_ref_external_gcht_with_key_moved: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    gcht_enclave_trapped' = true,
    gcht_rehashing' = true,
    gcht_rehashing_leaked' = true,
    gcht_key_moved' = gcht_key_moved, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak,
    stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action pin_gcht_reader_cursor: bool = all {
    (gcht_rehashing == false),
    (gcht_cursor_count < 4),
    gcht_cursor_count' = (gcht_cursor_count + 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action unpin_gcht_reader_cursor: bool = all {
    (gcht_cursor_count > (if (gcht_copy_reader_active) 1 else 0)),
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_exclusive_gcht_rehash: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    (gcht_cursor_count == 0),
    gcht_rehashing' = true,
    gcht_tags_flipped' = true,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_exclusive_gcht_rehash: bool = all {
    (gcht_rehashing == true),
    gcht_key_moved' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak,
    stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_gcht_copy_rehash_reader: bool = all {
    (gcht_rehashing == false),
    (gcht_copy_reader_active == false),
    gcht_copy_reader_active' = true,
    gcht_cursor_count' = (gcht_cursor_count + 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_gcht_copy_rehash_reader: bool = all {
    (gcht_copy_reader_active == true),
    (gcht_cursor_count > 0),
    gcht_copy_reader_active' = false,
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action admit_arm64_stmt_within_ceiling: bool = all {
    (stmt_int_peak <= 12),
    (stmt_f64_peak <= 7),
    stmt_admitted_int_peak' = stmt_int_peak,
    stmt_admitted_f64_peak' = stmt_f64_peak,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action emit_arm64_cmp_4096_faithful: bool = all {
    (cmp_imm_val == 4096),
    cmp_imm_encoded' = cmp_imm_val,
    cmp_imm_truncated' = false,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak,
    cmp_imm_val' = cmp_imm_val,
  }

  action step = any {
    enclave_ref_external_gcht_with_key_moved,
    pin_gcht_reader_cursor,
    unpin_gcht_reader_cursor,
    start_exclusive_gcht_rehash,
    finish_exclusive_gcht_rehash,
    start_gcht_copy_rehash_reader,
    finish_gcht_copy_rehash_reader,
    admit_arm64_stmt_within_ceiling,
    emit_arm64_cmp_4096_faithful,
  }

  val no_noEnclaveRehashingLockLeak = not((gcht_rehashing_leaked == true))
  val no_noRehashWhileCursorPinned = not(((gcht_rehashing == true) and (gcht_cursor_count > 0)))
  val no_noCopyReaderSeeingFlippedTags = not(((gcht_copy_saw_flipped_tag == true) or ((gcht_copy_reader_active == true) and (gcht_tags_flipped == true))))
  val no_noArm64StmtScratchOrD8Clobber = not(((stmt_admitted_int_peak > 12) or (stmt_admitted_f64_peak > 7)))
  val no_noArm64CmpImm12BitWrap = not(((cmp_imm_truncated == true) or not((cmp_imm_encoded == cmp_imm_val))))

  val invAll = all {
    no_noEnclaveRehashingLockLeak,
    no_noRehashWhileCursorPinned,
    no_noCopyReaderSeeingFlippedTags,
    no_noArm64StmtScratchOrD8Clobber,
    no_noArm64CmpImm12BitWrap,
  }

  run safeGchtAndNativeChallengeLifecycleTest =
    init
      .then(enclave_ref_external_gcht_with_key_moved)
      .then(pin_gcht_reader_cursor)
      .then(unpin_gcht_reader_cursor)
      .then(start_exclusive_gcht_rehash)
      .then(finish_exclusive_gcht_rehash)
      .then(start_gcht_copy_rehash_reader)
      .then(finish_gcht_copy_rehash_reader)
      .then(admit_arm64_stmt_within_ceiling)
      .then(emit_arm64_cmp_4096_faithful)
      .expect(invAll)
}

module neg_gcht_rehash_ignores_pinned_cursor {
  var gcht_key_moved: bool
  var gcht_enclave_trapped: bool
  var gcht_rehashing_leaked: bool
  var gcht_rehashing: bool
  var gcht_tags_flipped: bool
  var gcht_cursor_count: int
  var gcht_copy_reader_active: bool
  var gcht_copy_saw_flipped_tag: bool
  var stmt_int_peak: int
  var stmt_f64_peak: int
  var stmt_admitted_int_peak: int
  var stmt_admitted_f64_peak: int
  var cmp_imm_val: int
  var cmp_imm_encoded: int
  var cmp_imm_truncated: bool

  action init = all {
    gcht_key_moved' = true,
    gcht_enclave_trapped' = false,
    gcht_rehashing_leaked' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_cursor_count' = 0,
    gcht_copy_reader_active' = false,
    gcht_copy_saw_flipped_tag' = false,
    stmt_int_peak' = 10,
    stmt_f64_peak' = 6,
    stmt_admitted_int_peak' = 4,
    stmt_admitted_f64_peak' = 4,
    cmp_imm_val' = 4096,
    cmp_imm_encoded' = 4096,
    cmp_imm_truncated' = false,
  }

  action enclave_ref_external_gcht_with_key_moved: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    gcht_enclave_trapped' = true,
    gcht_rehashing_leaked' = false,
    gcht_key_moved' = gcht_key_moved, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action pin_gcht_reader_cursor: bool = all {
    (gcht_rehashing == false),
    (gcht_cursor_count < 4),
    gcht_cursor_count' = (gcht_cursor_count + 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action unpin_gcht_reader_cursor: bool = all {
    (gcht_cursor_count > (if (gcht_copy_reader_active) 1 else 0)),
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_exclusive_gcht_rehash: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    gcht_rehashing' = true,
    gcht_tags_flipped' = true,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_exclusive_gcht_rehash: bool = all {
    (gcht_rehashing == true),
    gcht_key_moved' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak,
    stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_gcht_copy_rehash_reader: bool = all {
    (gcht_rehashing == false),
    (gcht_copy_reader_active == false),
    gcht_copy_reader_active' = true,
    gcht_cursor_count' = (gcht_cursor_count + 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_gcht_copy_rehash_reader: bool = all {
    (gcht_copy_reader_active == true),
    (gcht_cursor_count > 0),
    gcht_copy_reader_active' = false,
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action admit_arm64_stmt_within_ceiling: bool = all {
    (stmt_int_peak <= 12),
    (stmt_f64_peak <= 7),
    stmt_admitted_int_peak' = stmt_int_peak,
    stmt_admitted_f64_peak' = stmt_f64_peak,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action emit_arm64_cmp_4096_faithful: bool = all {
    (cmp_imm_val == 4096),
    cmp_imm_encoded' = cmp_imm_val,
    cmp_imm_truncated' = false,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak,
    cmp_imm_val' = cmp_imm_val,
  }

  action step = any {
    enclave_ref_external_gcht_with_key_moved,
    pin_gcht_reader_cursor,
    unpin_gcht_reader_cursor,
    start_exclusive_gcht_rehash,
    finish_exclusive_gcht_rehash,
    start_gcht_copy_rehash_reader,
    finish_gcht_copy_rehash_reader,
    admit_arm64_stmt_within_ceiling,
    emit_arm64_cmp_4096_faithful,
  }

  val no_noEnclaveRehashingLockLeak = not((gcht_rehashing_leaked == true))
  val no_noRehashWhileCursorPinned = not(((gcht_rehashing == true) and (gcht_cursor_count > 0)))
  val no_noCopyReaderSeeingFlippedTags = not(((gcht_copy_saw_flipped_tag == true) or ((gcht_copy_reader_active == true) and (gcht_tags_flipped == true))))
  val no_noArm64StmtScratchOrD8Clobber = not(((stmt_admitted_int_peak > 12) or (stmt_admitted_f64_peak > 7)))
  val no_noArm64CmpImm12BitWrap = not(((cmp_imm_truncated == true) or not((cmp_imm_encoded == cmp_imm_val))))

  val invAll = all {
    no_noEnclaveRehashingLockLeak,
    no_noRehashWhileCursorPinned,
    no_noCopyReaderSeeingFlippedTags,
    no_noArm64StmtScratchOrD8Clobber,
    no_noArm64CmpImm12BitWrap,
  }

  run safeGchtAndNativeChallengeLifecycleTest =
    init
      .then(enclave_ref_external_gcht_with_key_moved)
      .then(pin_gcht_reader_cursor)
      .then(unpin_gcht_reader_cursor)
      .then(start_exclusive_gcht_rehash)
      .then(finish_exclusive_gcht_rehash)
      .then(start_gcht_copy_rehash_reader)
      .then(finish_gcht_copy_rehash_reader)
      .then(admit_arm64_stmt_within_ceiling)
      .then(emit_arm64_cmp_4096_faithful)
      .expect(invAll)
}

module neg_gcht_copy_reads_tag_flipped_rehash {
  var gcht_key_moved: bool
  var gcht_enclave_trapped: bool
  var gcht_rehashing_leaked: bool
  var gcht_rehashing: bool
  var gcht_tags_flipped: bool
  var gcht_cursor_count: int
  var gcht_copy_reader_active: bool
  var gcht_copy_saw_flipped_tag: bool
  var stmt_int_peak: int
  var stmt_f64_peak: int
  var stmt_admitted_int_peak: int
  var stmt_admitted_f64_peak: int
  var cmp_imm_val: int
  var cmp_imm_encoded: int
  var cmp_imm_truncated: bool

  action init = all {
    gcht_key_moved' = true,
    gcht_enclave_trapped' = false,
    gcht_rehashing_leaked' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_cursor_count' = 0,
    gcht_copy_reader_active' = false,
    gcht_copy_saw_flipped_tag' = false,
    stmt_int_peak' = 10,
    stmt_f64_peak' = 6,
    stmt_admitted_int_peak' = 4,
    stmt_admitted_f64_peak' = 4,
    cmp_imm_val' = 4096,
    cmp_imm_encoded' = 4096,
    cmp_imm_truncated' = false,
  }

  action enclave_ref_external_gcht_with_key_moved: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    gcht_enclave_trapped' = true,
    gcht_rehashing_leaked' = false,
    gcht_key_moved' = gcht_key_moved, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action pin_gcht_reader_cursor: bool = all {
    (gcht_rehashing == false),
    (gcht_cursor_count < 4),
    gcht_cursor_count' = (gcht_cursor_count + 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action unpin_gcht_reader_cursor: bool = all {
    (gcht_cursor_count > (if (gcht_copy_reader_active) 1 else 0)),
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_exclusive_gcht_rehash: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    (gcht_cursor_count == 0),
    gcht_rehashing' = true,
    gcht_tags_flipped' = true,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_exclusive_gcht_rehash: bool = all {
    (gcht_rehashing == true),
    gcht_key_moved' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak,
    stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_gcht_copy_rehash_reader: bool = all {
    (gcht_copy_reader_active == false),
    gcht_copy_reader_active' = true,
    gcht_copy_saw_flipped_tag' = gcht_tags_flipped,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_gcht_copy_rehash_reader: bool = all {
    (gcht_copy_reader_active == true),
    (gcht_cursor_count > 0),
    gcht_copy_reader_active' = false,
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action admit_arm64_stmt_within_ceiling: bool = all {
    (stmt_int_peak <= 12),
    (stmt_f64_peak <= 7),
    stmt_admitted_int_peak' = stmt_int_peak,
    stmt_admitted_f64_peak' = stmt_f64_peak,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action emit_arm64_cmp_4096_faithful: bool = all {
    (cmp_imm_val == 4096),
    cmp_imm_encoded' = cmp_imm_val,
    cmp_imm_truncated' = false,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak,
    cmp_imm_val' = cmp_imm_val,
  }

  action step = any {
    enclave_ref_external_gcht_with_key_moved,
    pin_gcht_reader_cursor,
    unpin_gcht_reader_cursor,
    start_exclusive_gcht_rehash,
    finish_exclusive_gcht_rehash,
    start_gcht_copy_rehash_reader,
    finish_gcht_copy_rehash_reader,
    admit_arm64_stmt_within_ceiling,
    emit_arm64_cmp_4096_faithful,
  }

  val no_noEnclaveRehashingLockLeak = not((gcht_rehashing_leaked == true))
  val no_noRehashWhileCursorPinned = not(((gcht_rehashing == true) and (gcht_cursor_count > 0)))
  val no_noCopyReaderSeeingFlippedTags = not(((gcht_copy_saw_flipped_tag == true) or ((gcht_copy_reader_active == true) and (gcht_tags_flipped == true))))
  val no_noArm64StmtScratchOrD8Clobber = not(((stmt_admitted_int_peak > 12) or (stmt_admitted_f64_peak > 7)))
  val no_noArm64CmpImm12BitWrap = not(((cmp_imm_truncated == true) or not((cmp_imm_encoded == cmp_imm_val))))

  val invAll = all {
    no_noEnclaveRehashingLockLeak,
    no_noRehashWhileCursorPinned,
    no_noCopyReaderSeeingFlippedTags,
    no_noArm64StmtScratchOrD8Clobber,
    no_noArm64CmpImm12BitWrap,
  }

  run safeGchtAndNativeChallengeLifecycleTest =
    init
      .then(enclave_ref_external_gcht_with_key_moved)
      .then(pin_gcht_reader_cursor)
      .then(unpin_gcht_reader_cursor)
      .then(start_exclusive_gcht_rehash)
      .then(finish_exclusive_gcht_rehash)
      .then(start_gcht_copy_rehash_reader)
      .then(finish_gcht_copy_rehash_reader)
      .then(admit_arm64_stmt_within_ceiling)
      .then(emit_arm64_cmp_4096_faithful)
      .expect(invAll)
}

module neg_elig_wrong_arg_and_f64oddp_d8_clobber {
  var gcht_key_moved: bool
  var gcht_enclave_trapped: bool
  var gcht_rehashing_leaked: bool
  var gcht_rehashing: bool
  var gcht_tags_flipped: bool
  var gcht_cursor_count: int
  var gcht_copy_reader_active: bool
  var gcht_copy_saw_flipped_tag: bool
  var stmt_int_peak: int
  var stmt_f64_peak: int
  var stmt_admitted_int_peak: int
  var stmt_admitted_f64_peak: int
  var cmp_imm_val: int
  var cmp_imm_encoded: int
  var cmp_imm_truncated: bool

  action init = all {
    gcht_key_moved' = true,
    gcht_enclave_trapped' = false,
    gcht_rehashing_leaked' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_cursor_count' = 0,
    gcht_copy_reader_active' = false,
    gcht_copy_saw_flipped_tag' = false,
    stmt_int_peak' = 10,
    stmt_f64_peak' = 6,
    stmt_admitted_int_peak' = 4,
    stmt_admitted_f64_peak' = 4,
    cmp_imm_val' = 4096,
    cmp_imm_encoded' = 4096,
    cmp_imm_truncated' = false,
  }

  action enclave_ref_external_gcht_with_key_moved: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    gcht_enclave_trapped' = true,
    gcht_rehashing_leaked' = false,
    gcht_key_moved' = gcht_key_moved, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action pin_gcht_reader_cursor: bool = all {
    (gcht_rehashing == false),
    (gcht_cursor_count < 4),
    gcht_cursor_count' = (gcht_cursor_count + 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action unpin_gcht_reader_cursor: bool = all {
    (gcht_cursor_count > (if (gcht_copy_reader_active) 1 else 0)),
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_exclusive_gcht_rehash: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    (gcht_cursor_count == 0),
    gcht_rehashing' = true,
    gcht_tags_flipped' = true,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_exclusive_gcht_rehash: bool = all {
    (gcht_rehashing == true),
    gcht_key_moved' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak,
    stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_gcht_copy_rehash_reader: bool = all {
    (gcht_rehashing == false),
    (gcht_copy_reader_active == false),
    gcht_copy_reader_active' = true,
    gcht_cursor_count' = (gcht_cursor_count + 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_gcht_copy_rehash_reader: bool = all {
    (gcht_copy_reader_active == true),
    (gcht_cursor_count > 0),
    gcht_copy_reader_active' = false,
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action admit_arm64_stmt_within_ceiling: bool = all {
    stmt_admitted_int_peak' = 15,
    stmt_admitted_f64_peak' = 8,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action emit_arm64_cmp_4096_faithful: bool = all {
    (cmp_imm_val == 4096),
    cmp_imm_encoded' = cmp_imm_val,
    cmp_imm_truncated' = false,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak,
    cmp_imm_val' = cmp_imm_val,
  }

  action step = any {
    enclave_ref_external_gcht_with_key_moved,
    pin_gcht_reader_cursor,
    unpin_gcht_reader_cursor,
    start_exclusive_gcht_rehash,
    finish_exclusive_gcht_rehash,
    start_gcht_copy_rehash_reader,
    finish_gcht_copy_rehash_reader,
    admit_arm64_stmt_within_ceiling,
    emit_arm64_cmp_4096_faithful,
  }

  val no_noEnclaveRehashingLockLeak = not((gcht_rehashing_leaked == true))
  val no_noRehashWhileCursorPinned = not(((gcht_rehashing == true) and (gcht_cursor_count > 0)))
  val no_noCopyReaderSeeingFlippedTags = not(((gcht_copy_saw_flipped_tag == true) or ((gcht_copy_reader_active == true) and (gcht_tags_flipped == true))))
  val no_noArm64StmtScratchOrD8Clobber = not(((stmt_admitted_int_peak > 12) or (stmt_admitted_f64_peak > 7)))
  val no_noArm64CmpImm12BitWrap = not(((cmp_imm_truncated == true) or not((cmp_imm_encoded == cmp_imm_val))))

  val invAll = all {
    no_noEnclaveRehashingLockLeak,
    no_noRehashWhileCursorPinned,
    no_noCopyReaderSeeingFlippedTags,
    no_noArm64StmtScratchOrD8Clobber,
    no_noArm64CmpImm12BitWrap,
  }

  run safeGchtAndNativeChallengeLifecycleTest =
    init
      .then(enclave_ref_external_gcht_with_key_moved)
      .then(pin_gcht_reader_cursor)
      .then(unpin_gcht_reader_cursor)
      .then(start_exclusive_gcht_rehash)
      .then(finish_exclusive_gcht_rehash)
      .then(start_gcht_copy_rehash_reader)
      .then(finish_gcht_copy_rehash_reader)
      .then(admit_arm64_stmt_within_ceiling)
      .then(emit_arm64_cmp_4096_faithful)
      .expect(invAll)
}

module neg_arm64_cmp_imm_12bit_wrap {
  var gcht_key_moved: bool
  var gcht_enclave_trapped: bool
  var gcht_rehashing_leaked: bool
  var gcht_rehashing: bool
  var gcht_tags_flipped: bool
  var gcht_cursor_count: int
  var gcht_copy_reader_active: bool
  var gcht_copy_saw_flipped_tag: bool
  var stmt_int_peak: int
  var stmt_f64_peak: int
  var stmt_admitted_int_peak: int
  var stmt_admitted_f64_peak: int
  var cmp_imm_val: int
  var cmp_imm_encoded: int
  var cmp_imm_truncated: bool

  action init = all {
    gcht_key_moved' = true,
    gcht_enclave_trapped' = false,
    gcht_rehashing_leaked' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_cursor_count' = 0,
    gcht_copy_reader_active' = false,
    gcht_copy_saw_flipped_tag' = false,
    stmt_int_peak' = 10,
    stmt_f64_peak' = 6,
    stmt_admitted_int_peak' = 4,
    stmt_admitted_f64_peak' = 4,
    cmp_imm_val' = 4096,
    cmp_imm_encoded' = 4096,
    cmp_imm_truncated' = false,
  }

  action enclave_ref_external_gcht_with_key_moved: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    gcht_enclave_trapped' = true,
    gcht_rehashing_leaked' = false,
    gcht_key_moved' = gcht_key_moved, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action pin_gcht_reader_cursor: bool = all {
    (gcht_rehashing == false),
    (gcht_cursor_count < 4),
    gcht_cursor_count' = (gcht_cursor_count + 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action unpin_gcht_reader_cursor: bool = all {
    (gcht_cursor_count > (if (gcht_copy_reader_active) 1 else 0)),
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_reader_active' = gcht_copy_reader_active,
    gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val,
    cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_exclusive_gcht_rehash: bool = all {
    (gcht_key_moved == true),
    (gcht_rehashing == false),
    (gcht_cursor_count == 0),
    gcht_rehashing' = true,
    gcht_tags_flipped' = true,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_exclusive_gcht_rehash: bool = all {
    (gcht_rehashing == true),
    gcht_key_moved' = false,
    gcht_rehashing' = false,
    gcht_tags_flipped' = false,
    gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_cursor_count' = gcht_cursor_count, gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak,
    stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded, cmp_imm_truncated' = cmp_imm_truncated,
  }

  action start_gcht_copy_rehash_reader: bool = all {
    (gcht_rehashing == false),
    (gcht_copy_reader_active == false),
    gcht_copy_reader_active' = true,
    gcht_cursor_count' = (gcht_cursor_count + 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action finish_gcht_copy_rehash_reader: bool = all {
    (gcht_copy_reader_active == true),
    (gcht_cursor_count > 0),
    gcht_copy_reader_active' = false,
    gcht_cursor_count' = (gcht_cursor_count - 1),
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag,
    stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action admit_arm64_stmt_within_ceiling: bool = all {
    (stmt_int_peak <= 12),
    (stmt_f64_peak <= 7),
    stmt_admitted_int_peak' = stmt_int_peak,
    stmt_admitted_f64_peak' = stmt_f64_peak,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, cmp_imm_val' = cmp_imm_val, cmp_imm_encoded' = cmp_imm_encoded,
    cmp_imm_truncated' = cmp_imm_truncated,
  }

  action emit_arm64_cmp_4096_faithful: bool = all {
    (cmp_imm_val == 4096),
    cmp_imm_encoded' = 0,
    cmp_imm_truncated' = true,
    gcht_key_moved' = gcht_key_moved, gcht_enclave_trapped' = gcht_enclave_trapped, gcht_rehashing_leaked' = gcht_rehashing_leaked, gcht_rehashing' = gcht_rehashing, gcht_tags_flipped' = gcht_tags_flipped, gcht_cursor_count' = gcht_cursor_count,
    gcht_copy_reader_active' = gcht_copy_reader_active, gcht_copy_saw_flipped_tag' = gcht_copy_saw_flipped_tag, stmt_int_peak' = stmt_int_peak, stmt_f64_peak' = stmt_f64_peak, stmt_admitted_int_peak' = stmt_admitted_int_peak, stmt_admitted_f64_peak' = stmt_admitted_f64_peak,
    cmp_imm_val' = cmp_imm_val,
  }

  action step = any {
    enclave_ref_external_gcht_with_key_moved,
    pin_gcht_reader_cursor,
    unpin_gcht_reader_cursor,
    start_exclusive_gcht_rehash,
    finish_exclusive_gcht_rehash,
    start_gcht_copy_rehash_reader,
    finish_gcht_copy_rehash_reader,
    admit_arm64_stmt_within_ceiling,
    emit_arm64_cmp_4096_faithful,
  }

  val no_noEnclaveRehashingLockLeak = not((gcht_rehashing_leaked == true))
  val no_noRehashWhileCursorPinned = not(((gcht_rehashing == true) and (gcht_cursor_count > 0)))
  val no_noCopyReaderSeeingFlippedTags = not(((gcht_copy_saw_flipped_tag == true) or ((gcht_copy_reader_active == true) and (gcht_tags_flipped == true))))
  val no_noArm64StmtScratchOrD8Clobber = not(((stmt_admitted_int_peak > 12) or (stmt_admitted_f64_peak > 7)))
  val no_noArm64CmpImm12BitWrap = not(((cmp_imm_truncated == true) or not((cmp_imm_encoded == cmp_imm_val))))

  val invAll = all {
    no_noEnclaveRehashingLockLeak,
    no_noRehashWhileCursorPinned,
    no_noCopyReaderSeeingFlippedTags,
    no_noArm64StmtScratchOrD8Clobber,
    no_noArm64CmpImm12BitWrap,
  }

  run safeGchtAndNativeChallengeLifecycleTest =
    init
      .then(enclave_ref_external_gcht_with_key_moved)
      .then(pin_gcht_reader_cursor)
      .then(unpin_gcht_reader_cursor)
      .then(start_exclusive_gcht_rehash)
      .then(finish_exclusive_gcht_rehash)
      .then(start_gcht_copy_rehash_reader)
      .then(finish_gcht_copy_rehash_reader)
      .then(admit_arm64_stmt_within_ceiling)
      .then(emit_arm64_cmp_4096_faithful)
      .expect(invAll)
}
