// Auto-generated via LeanPoo.Business.LockFreeSlot (Scheme-MOP LockFreeSlotConfig -> Quint AST)

module gc_giant_slot_pool_contracts {
  var slotState: str
  var slotEpoch: int
  var slotTotal: int
  var slotNext: int
  var slotRem: int
  var pinCount: int
  var pendingItems: int
  var quiescence: int
  var w1Pc: str
  var w1Epoch: int
  var w1Total: int
  var abaOrTearDetected: bool
  var prematureZeroDetected: bool
  var dupInitDetected: bool

  action init = all {
    slotState' = "FREE",
    slotEpoch' = 0,
    slotTotal' = 0,
    slotNext' = 0,
    slotRem' = 0,
    pinCount' = 0,
    pendingItems' = 0,
    quiescence' = 0,
    w1Pc' = "IDLE",
    w1Epoch' = 0,
    w1Total' = 0,
    abaOrTearDetected' = false,
    prematureZeroDetected' = false,
    dupInitDetected' = false,
  }

  action producer_begin_init: bool = all {
    (slotState == "FREE"),
    slotState' = "INIT",
    dupInitDetected' = (dupInitDetected or (slotState == "INIT")),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pinCount' = pinCount, pendingItems' = pendingItems,
    quiescence' = quiescence, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected,
  }

  action producer_publish(nChunks: int): bool = all {
    (slotState == "INIT"),
    slotState' = "ACTIVE",
    slotEpoch' = (slotEpoch + 1),
    slotTotal' = nChunks,
    slotNext' = 0,
    slotRem' = nChunks,
    quiescence' = (quiescence + nChunks),
    pinCount' = pinCount, pendingItems' = pendingItems, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected,
    prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_observe_and_pin: bool = all {
    (w1Pc == "IDLE"),
    (slotState == "ACTIVE"),
    w1Pc' = "PINNED",
    w1Epoch' = slotEpoch,
    w1Total' = slotTotal,
    pinCount' = (pinCount + 1),
    slotState' = slotState, slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pendingItems' = pendingItems,
    quiescence' = quiescence, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_claim_pinned: bool = all {
    (w1Pc == "PINNED"),
    slotNext' = (if ((slotNext < w1Total)) (slotNext + 1) else slotNext),
    pinCount' = (pinCount - 1),
    slotState' = (if (((slotState == "CLOSING") and (pinCount == 1))) "FREE" else slotState),
    w1Pc' = (if ((slotNext < w1Total)) "SCANNING" else "IDLE"),
    abaOrTearDetected' = (abaOrTearDetected or ((slotState == "INIT") or (w1Epoch != slotEpoch))),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotRem' = slotRem, pendingItems' = pendingItems, quiescence' = quiescence, w1Epoch' = w1Epoch,
    w1Total' = w1Total, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_finish_chunk(discovered: int): bool = all {
    (w1Pc == "SCANNING"),
    (slotRem > 0),
    w1Pc' = "IDLE",
    slotRem' = (slotRem - 1),
    slotState' = (if ((slotRem == 1)) (if ((pinCount == 0)) "FREE" else "CLOSING") else slotState),
    pendingItems' = (pendingItems + discovered),
    quiescence' = ((quiescence + discovered) - 1),
    prematureZeroDetected' = (prematureZeroDetected or false),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, pinCount' = pinCount, w1Epoch' = w1Epoch, w1Total' = w1Total,
    abaOrTearDetected' = abaOrTearDetected, dupInitDetected' = dupInitDetected,
  }

  action w2_claim_and_finish_chunk(discovered: int): bool = all {
    (slotState == "ACTIVE"),
    (slotNext < slotTotal),
    (slotRem > 0),
    slotNext' = (slotNext + 1),
    slotRem' = (slotRem - 1),
    slotState' = (if ((slotRem == 1)) (if ((pinCount == 0)) "FREE" else "CLOSING") else slotState),
    pendingItems' = (pendingItems + discovered),
    quiescence' = ((quiescence + discovered) - 1),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, pinCount' = pinCount, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total,
    abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action drain_pending_item: bool = all {
    (pendingItems > 0),
    pendingItems' = (pendingItems - 1),
    quiescence' = (quiescence - 1),
    slotState' = slotState, slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pinCount' = pinCount,
    w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action step = any {
    producer_begin_init,
    {
      nondet nChunks = oneOf(1.to(3))
      producer_publish(nChunks)
    },
    w1_observe_and_pin,
    w1_claim_pinned,
    {
      nondet discovered = oneOf(0.to(2))
      w1_finish_chunk(discovered)
    },
    {
      nondet discovered = oneOf(0.to(1))
      w2_claim_and_finish_chunk(discovered)
    },
    drain_pending_item,
  }

  val no_aba_or_mid_init_tear = not(abaOrTearDetected)
  val no_premature_quiescence_zero = not(prematureZeroDetected)
  val no_dup_init_claim = not(dupInitDetected)
  val pin_excludes_free_or_init = (((slotState == "FREE") or (slotState == "INIT")) implies (pinCount == 0))
  val quiescence_exact_conservation = (quiescence == (slotRem + pendingItems))
  val slot_metadata_well_formed = and {
    (slotEpoch >= 0),
    (slotTotal >= 0),
    (slotNext >= 0),
    (w1Epoch >= 0),
    (w1Total >= 0),
    or {
    (w1Pc == "IDLE"),
    (w1Pc == "OBSERVED"),
    (w1Pc == "PINNED"),
    (w1Pc == "SCANNING")
  }
  }

  val invAll = all {
    no_aba_or_mid_init_tear,
    no_premature_quiescence_zero,
    no_dup_init_claim,
    pin_excludes_free_or_init,
    quiescence_exact_conservation,
    slot_metadata_well_formed,
  }
}

module gc_giant_slot_pool_contracts_mutant_drop_reader_pin {
  var slotState: str
  var slotEpoch: int
  var slotTotal: int
  var slotNext: int
  var slotRem: int
  var pinCount: int
  var pendingItems: int
  var quiescence: int
  var w1Pc: str
  var w1Epoch: int
  var w1Total: int
  var abaOrTearDetected: bool
  var prematureZeroDetected: bool
  var dupInitDetected: bool

  action init = all {
    slotState' = "FREE",
    slotEpoch' = 0,
    slotTotal' = 0,
    slotNext' = 0,
    slotRem' = 0,
    pinCount' = 0,
    pendingItems' = 0,
    quiescence' = 0,
    w1Pc' = "IDLE",
    w1Epoch' = 0,
    w1Total' = 0,
    abaOrTearDetected' = false,
    prematureZeroDetected' = false,
    dupInitDetected' = false,
  }

  action producer_begin_init: bool = all {
    (slotState == "FREE"),
    slotState' = "INIT",
    dupInitDetected' = (dupInitDetected or (slotState == "INIT")),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pinCount' = pinCount, pendingItems' = pendingItems,
    quiescence' = quiescence, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected,
  }

  action producer_publish(nChunks: int): bool = all {
    (slotState == "INIT"),
    slotState' = "ACTIVE",
    slotEpoch' = (slotEpoch + 1),
    slotTotal' = nChunks,
    slotNext' = 0,
    slotRem' = nChunks,
    quiescence' = (quiescence + nChunks),
    pinCount' = pinCount, pendingItems' = pendingItems, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected,
    prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_observe_unpinned: bool = all {
    (w1Pc == "IDLE"),
    (slotState == "ACTIVE"),
    w1Pc' = "OBSERVED",
    w1Epoch' = slotEpoch,
    w1Total' = slotTotal,
    slotState' = slotState, slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pinCount' = pinCount,
    pendingItems' = pendingItems, quiescence' = quiescence, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_claim_unpinned: bool = all {
    (w1Pc == "OBSERVED"),
    abaOrTearDetected' = (abaOrTearDetected or ((slotState != "ACTIVE") or (w1Epoch != slotEpoch))),
    slotNext' = (if ((not(((slotState != "ACTIVE") or (w1Epoch != slotEpoch))) and (slotNext < w1Total))) (slotNext + 1) else slotNext),
    w1Pc' = (if ((not(((slotState != "ACTIVE") or (w1Epoch != slotEpoch))) and (slotNext < w1Total))) "SCANNING" else "IDLE"),
    slotState' = slotState, slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotRem' = slotRem, pinCount' = pinCount, pendingItems' = pendingItems,
    quiescence' = quiescence, w1Epoch' = w1Epoch, w1Total' = w1Total, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_finish_chunk(discovered: int): bool = all {
    (w1Pc == "SCANNING"),
    (slotRem > 0),
    w1Pc' = "IDLE",
    slotRem' = (slotRem - 1),
    slotState' = (if ((slotRem == 1)) (if ((pinCount == 0)) "FREE" else "CLOSING") else slotState),
    pendingItems' = (pendingItems + discovered),
    quiescence' = ((quiescence + discovered) - 1),
    prematureZeroDetected' = (prematureZeroDetected or false),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, pinCount' = pinCount, w1Epoch' = w1Epoch, w1Total' = w1Total,
    abaOrTearDetected' = abaOrTearDetected, dupInitDetected' = dupInitDetected,
  }

  action w2_claim_and_finish_chunk(discovered: int): bool = all {
    (slotState == "ACTIVE"),
    (slotNext < slotTotal),
    (slotRem > 0),
    slotNext' = (slotNext + 1),
    slotRem' = (slotRem - 1),
    slotState' = (if ((slotRem == 1)) (if ((pinCount == 0)) "FREE" else "CLOSING") else slotState),
    pendingItems' = (pendingItems + discovered),
    quiescence' = ((quiescence + discovered) - 1),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, pinCount' = pinCount, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total,
    abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action drain_pending_item: bool = all {
    (pendingItems > 0),
    pendingItems' = (pendingItems - 1),
    quiescence' = (quiescence - 1),
    slotState' = slotState, slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pinCount' = pinCount,
    w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action step = any {
    producer_begin_init,
    {
      nondet nChunks = oneOf(1.to(3))
      producer_publish(nChunks)
    },
    w1_observe_unpinned,
    w1_claim_unpinned,
    {
      nondet discovered = oneOf(0.to(2))
      w1_finish_chunk(discovered)
    },
    {
      nondet discovered = oneOf(0.to(1))
      w2_claim_and_finish_chunk(discovered)
    },
    drain_pending_item,
  }

  val no_aba_or_mid_init_tear = not(abaOrTearDetected)
  val no_premature_quiescence_zero = not(prematureZeroDetected)
  val no_dup_init_claim = not(dupInitDetected)
  val pin_excludes_free_or_init = (((slotState == "FREE") or (slotState == "INIT")) implies (pinCount == 0))
  val quiescence_exact_conservation = (quiescence == (slotRem + pendingItems))
  val slot_metadata_well_formed = and {
    (slotEpoch >= 0),
    (slotTotal >= 0),
    (slotNext >= 0),
    (w1Epoch >= 0),
    (w1Total >= 0),
    or {
    (w1Pc == "IDLE"),
    (w1Pc == "OBSERVED"),
    (w1Pc == "PINNED"),
    (w1Pc == "SCANNING")
  }
  }

  val invAll = all {
    no_aba_or_mid_init_tear,
    no_premature_quiescence_zero,
    no_dup_init_claim,
    pin_excludes_free_or_init,
    quiescence_exact_conservation,
    slot_metadata_well_formed,
  }
}

module gc_giant_slot_pool_contracts_mutant_drop_atomic_init_claim {
  var slotState: str
  var slotEpoch: int
  var slotTotal: int
  var slotNext: int
  var slotRem: int
  var pinCount: int
  var pendingItems: int
  var quiescence: int
  var w1Pc: str
  var w1Epoch: int
  var w1Total: int
  var abaOrTearDetected: bool
  var prematureZeroDetected: bool
  var dupInitDetected: bool

  action init = all {
    slotState' = "FREE",
    slotEpoch' = 0,
    slotTotal' = 0,
    slotNext' = 0,
    slotRem' = 0,
    pinCount' = 0,
    pendingItems' = 0,
    quiescence' = 0,
    w1Pc' = "IDLE",
    w1Epoch' = 0,
    w1Total' = 0,
    abaOrTearDetected' = false,
    prematureZeroDetected' = false,
    dupInitDetected' = false,
  }

  action producer_begin_init: bool = all {
    ((slotState == "FREE") or (slotState == "INIT")),
    slotState' = "INIT",
    dupInitDetected' = (dupInitDetected or (slotState == "INIT")),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pinCount' = pinCount, pendingItems' = pendingItems,
    quiescence' = quiescence, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected,
  }

  action producer_publish(nChunks: int): bool = all {
    (slotState == "INIT"),
    slotState' = "ACTIVE",
    slotEpoch' = (slotEpoch + 1),
    slotTotal' = nChunks,
    slotNext' = 0,
    slotRem' = nChunks,
    quiescence' = (quiescence + nChunks),
    pinCount' = pinCount, pendingItems' = pendingItems, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected,
    prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_observe_and_pin: bool = all {
    (w1Pc == "IDLE"),
    (slotState == "ACTIVE"),
    w1Pc' = "PINNED",
    w1Epoch' = slotEpoch,
    w1Total' = slotTotal,
    pinCount' = (pinCount + 1),
    slotState' = slotState, slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pendingItems' = pendingItems,
    quiescence' = quiescence, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_claim_pinned: bool = all {
    (w1Pc == "PINNED"),
    slotNext' = (if ((slotNext < w1Total)) (slotNext + 1) else slotNext),
    pinCount' = (pinCount - 1),
    slotState' = (if (((slotState == "CLOSING") and (pinCount == 1))) "FREE" else slotState),
    w1Pc' = (if ((slotNext < w1Total)) "SCANNING" else "IDLE"),
    abaOrTearDetected' = (abaOrTearDetected or ((slotState == "INIT") or (w1Epoch != slotEpoch))),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotRem' = slotRem, pendingItems' = pendingItems, quiescence' = quiescence, w1Epoch' = w1Epoch,
    w1Total' = w1Total, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_finish_chunk(discovered: int): bool = all {
    (w1Pc == "SCANNING"),
    (slotRem > 0),
    w1Pc' = "IDLE",
    slotRem' = (slotRem - 1),
    slotState' = (if ((slotRem == 1)) (if ((pinCount == 0)) "FREE" else "CLOSING") else slotState),
    pendingItems' = (pendingItems + discovered),
    quiescence' = ((quiescence + discovered) - 1),
    prematureZeroDetected' = (prematureZeroDetected or false),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, pinCount' = pinCount, w1Epoch' = w1Epoch, w1Total' = w1Total,
    abaOrTearDetected' = abaOrTearDetected, dupInitDetected' = dupInitDetected,
  }

  action w2_claim_and_finish_chunk(discovered: int): bool = all {
    (slotState == "ACTIVE"),
    (slotNext < slotTotal),
    (slotRem > 0),
    slotNext' = (slotNext + 1),
    slotRem' = (slotRem - 1),
    slotState' = (if ((slotRem == 1)) (if ((pinCount == 0)) "FREE" else "CLOSING") else slotState),
    pendingItems' = (pendingItems + discovered),
    quiescence' = ((quiescence + discovered) - 1),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, pinCount' = pinCount, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total,
    abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action drain_pending_item: bool = all {
    (pendingItems > 0),
    pendingItems' = (pendingItems - 1),
    quiescence' = (quiescence - 1),
    slotState' = slotState, slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pinCount' = pinCount,
    w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action step = any {
    producer_begin_init,
    {
      nondet nChunks = oneOf(1.to(3))
      producer_publish(nChunks)
    },
    w1_observe_and_pin,
    w1_claim_pinned,
    {
      nondet discovered = oneOf(0.to(2))
      w1_finish_chunk(discovered)
    },
    {
      nondet discovered = oneOf(0.to(1))
      w2_claim_and_finish_chunk(discovered)
    },
    drain_pending_item,
  }

  val no_aba_or_mid_init_tear = not(abaOrTearDetected)
  val no_premature_quiescence_zero = not(prematureZeroDetected)
  val no_dup_init_claim = not(dupInitDetected)
  val pin_excludes_free_or_init = (((slotState == "FREE") or (slotState == "INIT")) implies (pinCount == 0))
  val quiescence_exact_conservation = (quiescence == (slotRem + pendingItems))
  val slot_metadata_well_formed = and {
    (slotEpoch >= 0),
    (slotTotal >= 0),
    (slotNext >= 0),
    (w1Epoch >= 0),
    (w1Total >= 0),
    or {
    (w1Pc == "IDLE"),
    (w1Pc == "OBSERVED"),
    (w1Pc == "PINNED"),
    (w1Pc == "SCANNING")
  }
  }

  val invAll = all {
    no_aba_or_mid_init_tear,
    no_premature_quiescence_zero,
    no_dup_init_claim,
    pin_excludes_free_or_init,
    quiescence_exact_conservation,
    slot_metadata_well_formed,
  }
}

module gc_giant_slot_pool_contracts_mutant_decrement_before_flush {
  var slotState: str
  var slotEpoch: int
  var slotTotal: int
  var slotNext: int
  var slotRem: int
  var pinCount: int
  var pendingItems: int
  var quiescence: int
  var w1Pc: str
  var w1Epoch: int
  var w1Total: int
  var abaOrTearDetected: bool
  var prematureZeroDetected: bool
  var dupInitDetected: bool

  action init = all {
    slotState' = "FREE",
    slotEpoch' = 0,
    slotTotal' = 0,
    slotNext' = 0,
    slotRem' = 0,
    pinCount' = 0,
    pendingItems' = 0,
    quiescence' = 0,
    w1Pc' = "IDLE",
    w1Epoch' = 0,
    w1Total' = 0,
    abaOrTearDetected' = false,
    prematureZeroDetected' = false,
    dupInitDetected' = false,
  }

  action producer_begin_init: bool = all {
    (slotState == "FREE"),
    slotState' = "INIT",
    dupInitDetected' = (dupInitDetected or (slotState == "INIT")),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pinCount' = pinCount, pendingItems' = pendingItems,
    quiescence' = quiescence, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected,
  }

  action producer_publish(nChunks: int): bool = all {
    (slotState == "INIT"),
    slotState' = "ACTIVE",
    slotEpoch' = (slotEpoch + 1),
    slotTotal' = nChunks,
    slotNext' = 0,
    slotRem' = nChunks,
    quiescence' = (quiescence + nChunks),
    pinCount' = pinCount, pendingItems' = pendingItems, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected,
    prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_observe_and_pin: bool = all {
    (w1Pc == "IDLE"),
    (slotState == "ACTIVE"),
    w1Pc' = "PINNED",
    w1Epoch' = slotEpoch,
    w1Total' = slotTotal,
    pinCount' = (pinCount + 1),
    slotState' = slotState, slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pendingItems' = pendingItems,
    quiescence' = quiescence, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_claim_pinned: bool = all {
    (w1Pc == "PINNED"),
    slotNext' = (if ((slotNext < w1Total)) (slotNext + 1) else slotNext),
    pinCount' = (pinCount - 1),
    slotState' = (if (((slotState == "CLOSING") and (pinCount == 1))) "FREE" else slotState),
    w1Pc' = (if ((slotNext < w1Total)) "SCANNING" else "IDLE"),
    abaOrTearDetected' = (abaOrTearDetected or ((slotState == "INIT") or (w1Epoch != slotEpoch))),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotRem' = slotRem, pendingItems' = pendingItems, quiescence' = quiescence, w1Epoch' = w1Epoch,
    w1Total' = w1Total, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action w1_finish_chunk(discovered: int): bool = all {
    (w1Pc == "SCANNING"),
    (slotRem > 0),
    w1Pc' = "IDLE",
    slotRem' = (slotRem - 1),
    slotState' = (if ((slotRem == 1)) (if ((pinCount == 0)) "FREE" else "CLOSING") else slotState),
    pendingItems' = (pendingItems + discovered),
    quiescence' = ((quiescence + discovered) - 1),
    prematureZeroDetected' = (prematureZeroDetected or (((quiescence - 1) == 0) and (discovered > 0))),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, pinCount' = pinCount, w1Epoch' = w1Epoch, w1Total' = w1Total,
    abaOrTearDetected' = abaOrTearDetected, dupInitDetected' = dupInitDetected,
  }

  action w2_claim_and_finish_chunk(discovered: int): bool = all {
    (slotState == "ACTIVE"),
    (slotNext < slotTotal),
    (slotRem > 0),
    slotNext' = (slotNext + 1),
    slotRem' = (slotRem - 1),
    slotState' = (if ((slotRem == 1)) (if ((pinCount == 0)) "FREE" else "CLOSING") else slotState),
    pendingItems' = (pendingItems + discovered),
    quiescence' = ((quiescence + discovered) - 1),
    slotEpoch' = slotEpoch, slotTotal' = slotTotal, pinCount' = pinCount, w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total,
    abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action drain_pending_item: bool = all {
    (pendingItems > 0),
    pendingItems' = (pendingItems - 1),
    quiescence' = (quiescence - 1),
    slotState' = slotState, slotEpoch' = slotEpoch, slotTotal' = slotTotal, slotNext' = slotNext, slotRem' = slotRem, pinCount' = pinCount,
    w1Pc' = w1Pc, w1Epoch' = w1Epoch, w1Total' = w1Total, abaOrTearDetected' = abaOrTearDetected, prematureZeroDetected' = prematureZeroDetected, dupInitDetected' = dupInitDetected,
  }

  action step = any {
    producer_begin_init,
    {
      nondet nChunks = oneOf(1.to(3))
      producer_publish(nChunks)
    },
    w1_observe_and_pin,
    w1_claim_pinned,
    {
      nondet discovered = oneOf(0.to(2))
      w1_finish_chunk(discovered)
    },
    {
      nondet discovered = oneOf(0.to(1))
      w2_claim_and_finish_chunk(discovered)
    },
    drain_pending_item,
  }

  val no_aba_or_mid_init_tear = not(abaOrTearDetected)
  val no_premature_quiescence_zero = not(prematureZeroDetected)
  val no_dup_init_claim = not(dupInitDetected)
  val pin_excludes_free_or_init = (((slotState == "FREE") or (slotState == "INIT")) implies (pinCount == 0))
  val quiescence_exact_conservation = (quiescence == (slotRem + pendingItems))
  val slot_metadata_well_formed = and {
    (slotEpoch >= 0),
    (slotTotal >= 0),
    (slotNext >= 0),
    (w1Epoch >= 0),
    (w1Total >= 0),
    or {
    (w1Pc == "IDLE"),
    (w1Pc == "OBSERVED"),
    (w1Pc == "PINNED"),
    (w1Pc == "SCANNING")
  }
  }

  val invAll = all {
    no_aba_or_mid_init_tear,
    no_premature_quiescence_zero,
    no_dup_init_claim,
    pin_excludes_free_or_init,
    quiescence_exact_conservation,
    slot_metadata_well_formed,
  }
}
