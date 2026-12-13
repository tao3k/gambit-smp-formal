// Multi-actor interleaving specification for Exit-Domain Drain & TSD Retirement
// (concurrent lookup pins, unknown callback custody, slot detach, TSD free, key retire).

module exit_domain_drain_interleaving {
  val require_zero_pins_for_key_retire = true
  val require_slot_detach_before_free = true
  val require_unknown_resolved_before_drain = true

  var phase: int          // 0=active, 1=draining, 2=callbacks_done, 3=detached, 4=freed, 6=retired
  var lookup_pins: int
  var unknown_active: bool
  var slot_attached: bool
  var tsd_data_live: bool
  var key_live: bool

  var key_retired_with_pin: bool
  var freed_while_attached: bool
  var drained_while_unknown: bool

  action init = all {
    phase' = 0,
    lookup_pins' = 0,
    unknown_active' = true,
    slot_attached' = true,
    tsd_data_live' = true,
    key_live' = true,
    key_retired_with_pin' = false,
    freed_while_attached' = false,
    drained_while_unknown' = false,
  }

  action acquire_lookup_pin = all {
    phase <= 2,
    key_live,
    lookup_pins < 2,
    lookup_pins' = lookup_pins + 1,
    phase' = phase,
    unknown_active' = unknown_active,
    slot_attached' = slot_attached,
    tsd_data_live' = tsd_data_live,
    key_live' = key_live,
    key_retired_with_pin' = key_retired_with_pin,
    freed_while_attached' = freed_while_attached,
    drained_while_unknown' = drained_while_unknown,
  }

  action release_lookup_pin = all {
    lookup_pins > 0,
    lookup_pins' = lookup_pins - 1,
    phase' = phase,
    unknown_active' = unknown_active,
    slot_attached' = slot_attached,
    tsd_data_live' = tsd_data_live,
    key_live' = key_live,
    key_retired_with_pin' = key_retired_with_pin,
    freed_while_attached' = freed_while_attached,
    drained_while_unknown' = drained_while_unknown,
  }

  action resolve_unknown_callback = all {
    unknown_active,
    unknown_active' = false,
    phase' = phase,
    lookup_pins' = lookup_pins,
    slot_attached' = slot_attached,
    tsd_data_live' = tsd_data_live,
    key_live' = key_live,
    key_retired_with_pin' = key_retired_with_pin,
    freed_while_attached' = freed_while_attached,
    drained_while_unknown' = drained_while_unknown,
  }

  action finish_callback_drain = all {
    phase < 2,
    if (require_unknown_resolved_before_drain) not(unknown_active) else true,
    drained_while_unknown' = (drained_while_unknown or unknown_active),
    phase' = 2,
    lookup_pins' = lookup_pins,
    unknown_active' = unknown_active,
    slot_attached' = slot_attached,
    tsd_data_live' = tsd_data_live,
    key_live' = key_live,
    key_retired_with_pin' = key_retired_with_pin,
    freed_while_attached' = freed_while_attached,
  }

  action detach_slot = all {
    phase == 2,
    lookup_pins == 0,
    slot_attached,
    slot_attached' = false,
    phase' = 3,
    lookup_pins' = lookup_pins,
    unknown_active' = unknown_active,
    tsd_data_live' = tsd_data_live,
    key_live' = key_live,
    key_retired_with_pin' = key_retired_with_pin,
    freed_while_attached' = freed_while_attached,
    drained_while_unknown' = drained_while_unknown,
  }

  action free_tsd_data = all {
    tsd_data_live,
    phase >= 2,
    if (require_slot_detach_before_free) not(slot_attached) else true,
    freed_while_attached' = (freed_while_attached or slot_attached),
    tsd_data_live' = false,
    phase' = 4,
    lookup_pins' = lookup_pins,
    unknown_active' = unknown_active,
    slot_attached' = slot_attached,
    key_live' = key_live,
    key_retired_with_pin' = key_retired_with_pin,
    drained_while_unknown' = drained_while_unknown,
  }

  action retire_key = all {
    key_live,
    phase >= 2,
    if (require_zero_pins_for_key_retire) (lookup_pins == 0 and not(tsd_data_live) and phase == 4) else true,
    key_retired_with_pin' = (key_retired_with_pin or (lookup_pins > 0)),
    key_live' = false,
    phase' = 6,
    lookup_pins' = lookup_pins,
    unknown_active' = unknown_active,
    slot_attached' = slot_attached,
    tsd_data_live' = tsd_data_live,
    freed_while_attached' = freed_while_attached,
    drained_while_unknown' = drained_while_unknown,
  }

  action stutter = all {
    phase' = phase,
    lookup_pins' = lookup_pins,
    unknown_active' = unknown_active,
    slot_attached' = slot_attached,
    tsd_data_live' = tsd_data_live,
    key_live' = key_live,
    key_retired_with_pin' = key_retired_with_pin,
    freed_while_attached' = freed_while_attached,
    drained_while_unknown' = drained_while_unknown,
  }

  action step = any {
    acquire_lookup_pin,
    release_lookup_pin,
    resolve_unknown_callback,
    finish_callback_drain,
    detach_slot,
    free_tsd_data,
    retire_key,
    stutter,
  }

  val inv_all =
    not(key_retired_with_pin) and
    not(freed_while_attached) and
    not(drained_while_unknown) and
    (not(key_live) implies (lookup_pins == 0 and not(tsd_data_live) and not(slot_attached)))
}
