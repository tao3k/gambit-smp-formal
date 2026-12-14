// Converter-Owner Bridge & Escape Settlement Interleaving (Zero-Mirror Quint)
//
// Models concurrent converter active users, input borrowers, final-use signing,
// parent owner local closure, and late escape observers with 3 red-team mutants.

module converter_owner_bridge_interleaving {
  import architecture_traits.* from "../../../common/quint/architecture_traits"
  val require_zero_borrowers_for_sign = true
  val require_final_sign_for_owner_close = true
  val invalidate_on_owner_close = true

  var active: int
  var borrowers: int
  var valid: bool
  var final_signed: bool
  var owner_closed: bool
  var signed_with_borrower: bool
  var closed_before_sign: bool
  var reused_after_close: bool

  action init = all {
    active' = 0,
    borrowers' = 0,
    valid' = true,
    final_signed' = false,
    owner_closed' = false,
    signed_with_borrower' = false,
    closed_before_sign' = false,
    reused_after_close' = false,
  }

  action enter_active = all {
    valid,
    not(final_signed),
    active < 2,
    active' = active + 1,
    reused_after_close' = (reused_after_close or owner_closed),
    borrowers' = borrowers,
    valid' = valid,
    final_signed' = final_signed,
    owner_closed' = owner_closed,
    signed_with_borrower' = signed_with_borrower,
    closed_before_sign' = closed_before_sign,
  }

  action exit_active = all {
    active > 0,
    active' = active - 1,
    borrowers' = borrowers,
    valid' = valid,
    final_signed' = final_signed,
    owner_closed' = owner_closed,
    signed_with_borrower' = signed_with_borrower,
    closed_before_sign' = closed_before_sign,
    reused_after_close' = reused_after_close,
  }

  action add_borrower = all {
    valid,
    not(final_signed),
    borrowers < 2,
    borrowers' = borrowers + 1,
    reused_after_close' = (reused_after_close or owner_closed),
    active' = active,
    valid' = valid,
    final_signed' = final_signed,
    owner_closed' = owner_closed,
    signed_with_borrower' = signed_with_borrower,
    closed_before_sign' = closed_before_sign,
  }

  action release_borrower = all {
    borrowers > 0,
    borrowers' = borrowers - 1,
    active' = active,
    valid' = valid,
    final_signed' = final_signed,
    owner_closed' = owner_closed,
    signed_with_borrower' = signed_with_borrower,
    closed_before_sign' = closed_before_sign,
    reused_after_close' = reused_after_close,
  }

  action sign_final_use = all {
    valid,
    not(final_signed),
    active == 0,
    if (require_zero_borrowers_for_sign) (borrowers == 0) else true,
    final_signed' = true,
    signed_with_borrower' = (signed_with_borrower or (borrowers > 0)),
    active' = active,
    borrowers' = borrowers,
    valid' = valid,
    owner_closed' = owner_closed,
    closed_before_sign' = closed_before_sign,
    reused_after_close' = reused_after_close,
  }

  action owner_close_local = all {
    not(owner_closed),
    if (require_final_sign_for_owner_close) final_signed else true,
    owner_closed' = true,
    valid' = if (invalidate_on_owner_close) false else valid,
    closed_before_sign' = (closed_before_sign or not(final_signed)),
    active' = active,
    borrowers' = borrowers,
    final_signed' = final_signed,
    signed_with_borrower' = signed_with_borrower,
    reused_after_close' = reused_after_close,
  }

  // Late escape attempt after owner closure (tests invalidation)
  action late_escape_use = all {
    owner_closed,
    valid,
    reused_after_close' = true,
    active' = active,
    borrowers' = borrowers,
    valid' = valid,
    final_signed' = final_signed,
    owner_closed' = owner_closed,
    signed_with_borrower' = signed_with_borrower,
    closed_before_sign' = closed_before_sign,
  }

  action stutter = all {
    active' = active,
    borrowers' = borrowers,
    valid' = valid,
    final_signed' = final_signed,
    owner_closed' = owner_closed,
    signed_with_borrower' = signed_with_borrower,
    closed_before_sign' = closed_before_sign,
    reused_after_close' = reused_after_close,
  }

  action step = any {
    enter_active,
    exit_active,
    add_borrower,
    release_borrower,
    sign_final_use,
    owner_close_local,
    late_escape_use,
    stutter,
  }

  val inv_all = and {
    safepoint_lock_inv(
      active + borrowers,
      final_signed,
      signed_with_borrower or closed_before_sign or reused_after_close
    ),
    ownership_transfer_inv(
      not(owner_closed),
      valid,
      if (owner_closed) 1 else 0,
      reused_after_close
    ),
    not(owner_closed) or not(valid),
  }
}
