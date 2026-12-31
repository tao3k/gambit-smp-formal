// -*- mode: quint; -*-
// Adversarial Red-Team Model for SRFI-226 One-Shot Composable Continuation
// Underflow Reclamation and Poisoned-Break Chain Unwinding.
//
// Models:
//   - Prompt capture (`SB_prompt` / `escape-k`)
//   - One-shot composable capture (`SB_sub` / `sub-k`)
//   - Multi-shot promotion (`LIVE -> MULTISHOT_COW`)
//   - Exclusive one-shot composable replay (`LIVE -> CONSUMED`, `SB_caller` / `caller-k`,
//     with `SB_caller.NEXT` overwritten by `##continuation-return`)
//   - Nested live inner capture (`inner_live`)
//   - Concurrent Yuasa SATB major GC (`satb_active`)
//   - Private underflow reclaim (`___try_return_oneshot_underflow_cont`) + atomic `sub-k` poison
//   - Poisoned-break chain skip (`___try_return_oneshot_fiber_cont`) restoring O(1) `stack_break`
//
// Status encoding: 0 = NONE, 1 = LIVE, 2 = PROMOTED, 3 = POISONED.

module composable_oneshot_chain_reclaim_smp {
  pure val ST_NONE     = 0
  pure val ST_LIVE     = 1
  pure val ST_PROMOTED = 2
  pure val ST_POISONED = 3
  pure val SB0         = 128
  pure val DELTA       = 16

  var stack_break: int
  var prompt_st: int
  var prompt_sb: int
  var sub_st: int
  var sub_sb: int
  var sub_link: int
  var sub_consumed: bool
  var caller_st: int
  var caller_sb: int
  var caller_next_dirty: bool
  var inner_live: bool
  var satb_active: bool

  // Safety violation registers (concrete runtime hazards)
  var live_clobbered: bool
  var satb_dropped: bool
  var double_reclaimed: bool
  var stack_corrupted: bool

  action init = all {
    stack_break' = SB0,
    prompt_st' = ST_NONE,
    prompt_sb' = SB0,
    sub_st' = ST_NONE,
    sub_sb' = SB0,
    sub_link' = 0,
    sub_consumed' = false,
    caller_st' = ST_NONE,
    caller_sb' = SB0,
    caller_next_dirty' = false,
    inner_live' = false,
    satb_active' = false,
    live_clobbered' = false,
    satb_dropped' = false,
    double_reclaimed' = false,
    stack_corrupted' = false,
  }

  action enterPrompt = all {
    prompt_st == ST_NONE,
    sub_st == ST_NONE,
    caller_st == ST_NONE,
    not(inner_live),
    stack_break >= DELTA + 4,
    prompt_st' = ST_LIVE,
    prompt_sb' = stack_break - DELTA,
    stack_break' = stack_break - DELTA,
    sub_st' = sub_st,
    sub_sb' = sub_sb,
    sub_link' = sub_link,
    sub_consumed' = sub_consumed,
    caller_st' = caller_st,
    caller_sb' = caller_sb,
    caller_next_dirty' = caller_next_dirty,
    inner_live' = inner_live,
    satb_active' = satb_active,
    live_clobbered' = live_clobbered,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action captureSubOneshot = all {
    prompt_st == ST_LIVE,
    sub_st == ST_NONE,
    caller_st == ST_NONE,
    not(inner_live),
    stack_break == prompt_sb,
    stack_break >= DELTA + 4,
    sub_st' = ST_LIVE,
    sub_sb' = stack_break - DELTA,
    sub_link' = 0,
    sub_consumed' = false,
    stack_break' = stack_break - DELTA,
    prompt_st' = prompt_st,
    prompt_sb' = prompt_sb,
    caller_st' = caller_st,
    caller_sb' = caller_sb,
    caller_next_dirty' = caller_next_dirty,
    inner_live' = inner_live,
    satb_active' = satb_active,
    live_clobbered' = live_clobbered,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action promoteSub = all {
    sub_st == ST_LIVE,
    not(sub_consumed),
    sub_st' = ST_PROMOTED,
    stack_break' = stack_break,
    prompt_st' = prompt_st,
    prompt_sb' = prompt_sb,
    sub_sb' = sub_sb,
    sub_link' = sub_link,
    sub_consumed' = sub_consumed,
    caller_st' = caller_st,
    caller_sb' = caller_sb,
    caller_next_dirty' = caller_next_dirty,
    inner_live' = inner_live,
    satb_active' = satb_active,
    live_clobbered' = live_clobbered,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action invokeOneshotComposable = all {
    prompt_st == ST_LIVE,
    sub_st == ST_LIVE,
    not(sub_consumed),
    caller_st == ST_NONE,
    not(inner_live),
    stack_break == sub_sb,
    stack_break >= DELTA + 4,
    sub_consumed' = true,
    caller_st' = ST_LIVE,
    caller_sb' = stack_break - DELTA,
    caller_next_dirty' = true,
    stack_break' = stack_break - DELTA,
    prompt_st' = prompt_st,
    prompt_sb' = prompt_sb,
    sub_st' = sub_st,
    sub_sb' = sub_sb,
    sub_link' = sub_link,
    inner_live' = inner_live,
    satb_active' = satb_active,
    live_clobbered' = live_clobbered,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action captureInnerLive = all {
    caller_st == ST_LIVE or prompt_st == ST_LIVE,
    stack_break >= DELTA + 4,
    stack_break' = stack_break - DELTA,
    inner_live' = true,
    prompt_st' = prompt_st,
    prompt_sb' = prompt_sb,
    sub_st' = sub_st,
    sub_sb' = sub_sb,
    sub_link' = sub_link,
    sub_consumed' = sub_consumed,
    caller_st' = caller_st,
    caller_sb' = caller_sb,
    caller_next_dirty' = caller_next_dirty,
    satb_active' = satb_active,
    live_clobbered' = live_clobbered,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action toggleSatb = all {
    satb_active' = not(satb_active),
    stack_break' = stack_break,
    prompt_st' = prompt_st,
    prompt_sb' = prompt_sb,
    sub_st' = sub_st,
    sub_sb' = sub_sb,
    sub_link' = sub_link,
    sub_consumed' = sub_consumed,
    caller_st' = caller_st,
    caller_sb' = caller_sb,
    caller_next_dirty' = caller_next_dirty,
    inner_live' = inner_live,
    live_clobbered' = live_clobbered,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action returnUnderflowSafe = all {
    not(satb_active),
    caller_st == ST_LIVE,
    stack_break == caller_sb,
    caller_st' = ST_POISONED,
    caller_next_dirty' = false,
    stack_break' = sub_sb,
    sub_st' = if (sub_st == ST_LIVE and sub_consumed) ST_POISONED else sub_st,
    sub_link' = if (sub_st == ST_LIVE and sub_consumed) prompt_sb else sub_link,
    prompt_st' = prompt_st,
    prompt_sb' = prompt_sb,
    sub_sb' = sub_sb,
    sub_consumed' = sub_consumed,
    caller_sb' = caller_sb,
    inner_live' = inner_live,
    satb_active' = satb_active,
    live_clobbered' = live_clobbered,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action returnPromptChainSafe = all {
    not(satb_active),
    prompt_st == ST_LIVE,
    (stack_break == prompt_sb or
      (stack_break == sub_sb and sub_st == ST_POISONED and sub_sb < sub_link and sub_link == prompt_sb)),
    prompt_st' = ST_NONE,
    sub_st' = ST_NONE,
    caller_st' = ST_NONE,
    sub_link' = 0,
    sub_consumed' = false,
    stack_break' = SB0,
    prompt_sb' = SB0,
    sub_sb' = SB0,
    caller_sb' = SB0,
    caller_next_dirty' = false,
    inner_live' = inner_live,
    satb_active' = satb_active,
    live_clobbered' = live_clobbered,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action fallbackReset = all {
    (satb_active or inner_live or sub_st == ST_PROMOTED or (sub_st == ST_LIVE and not(sub_consumed))),
    prompt_st == ST_LIVE,
    // Safe fallback to ##continuation-return preserves live continuations without stack reclaim
    prompt_st' = ST_NONE,
    sub_st' = ST_NONE,
    caller_st' = ST_NONE,
    sub_link' = 0,
    sub_consumed' = false,
    inner_live' = false,
    stack_break' = SB0,
    prompt_sb' = SB0,
    sub_sb' = SB0,
    caller_sb' = SB0,
    caller_next_dirty' = false,
    satb_active' = satb_active,
    live_clobbered' = live_clobbered,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  // --- Red-Team Adversarial Mutant Actions ---

  action badUnderflowIgnoreInner = all {
    not(satb_active),
    caller_st == ST_LIVE,
    inner_live,
    caller_st' = ST_POISONED,
    stack_break' = sub_sb,
    live_clobbered' = true,
    prompt_st' = prompt_st,
    prompt_sb' = prompt_sb,
    sub_st' = sub_st,
    sub_sb' = sub_sb,
    sub_link' = sub_link,
    sub_consumed' = sub_consumed,
    caller_sb' = caller_sb,
    caller_next_dirty' = false,
    inner_live' = inner_live,
    satb_active' = satb_active,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action badSkipUnpoisonedSub = all {
    not(satb_active),
    prompt_st == ST_LIVE,
    stack_break == sub_sb,
    sub_st != ST_POISONED,
    prompt_st' = ST_NONE,
    stack_break' = SB0,
    live_clobbered' = true,
    prompt_sb' = prompt_sb,
    sub_st' = sub_st,
    sub_sb' = sub_sb,
    sub_link' = sub_link,
    sub_consumed' = sub_consumed,
    caller_st' = caller_st,
    caller_sb' = caller_sb,
    caller_next_dirty' = caller_next_dirty,
    inner_live' = inner_live,
    satb_active' = satb_active,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action badPoisonPromotedSub = all {
    sub_st == ST_PROMOTED,
    sub_st' = ST_POISONED,
    live_clobbered' = true,
    stack_break' = stack_break,
    prompt_st' = prompt_st,
    prompt_sb' = prompt_sb,
    sub_sb' = sub_sb,
    sub_link' = sub_link,
    sub_consumed' = sub_consumed,
    caller_st' = caller_st,
    caller_sb' = caller_sb,
    caller_next_dirty' = caller_next_dirty,
    inner_live' = inner_live,
    satb_active' = satb_active,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action badReclaimDuringSatb = all {
    satb_active,
    caller_st == ST_LIVE,
    stack_break == caller_sb,
    caller_st' = ST_POISONED,
    stack_break' = sub_sb,
    satb_dropped' = true,
    prompt_st' = prompt_st,
    prompt_sb' = prompt_sb,
    sub_st' = sub_st,
    sub_sb' = sub_sb,
    sub_link' = sub_link,
    sub_consumed' = sub_consumed,
    caller_sb' = caller_sb,
    caller_next_dirty' = false,
    inner_live' = inner_live,
    satb_active' = satb_active,
    live_clobbered' = live_clobbered,
    double_reclaimed' = double_reclaimed,
    stack_corrupted' = stack_corrupted,
  }

  action badNonMonotonicLink = all {
    not(satb_active),
    prompt_st == ST_LIVE,
    sub_st == ST_POISONED,
    stack_break' = sub_sb,
    stack_corrupted' = true,
    prompt_st' = prompt_st,
    prompt_sb' = prompt_sb,
    sub_st' = sub_st,
    sub_sb' = sub_sb,
    sub_link' = sub_sb,
    sub_consumed' = sub_consumed,
    caller_st' = caller_st,
    caller_sb' = caller_sb,
    caller_next_dirty' = caller_next_dirty,
    inner_live' = inner_live,
    satb_active' = satb_active,
    live_clobbered' = live_clobbered,
    satb_dropped' = satb_dropped,
    double_reclaimed' = double_reclaimed,
  }

  action badDoubleReclaim = all {
    caller_st == ST_POISONED,
    double_reclaimed' = true,
    stack_break' = stack_break,
    prompt_st' = prompt_st,
    prompt_sb' = prompt_sb,
    sub_st' = sub_st,
    sub_sb' = sub_sb,
    sub_link' = sub_link,
    sub_consumed' = sub_consumed,
    caller_st' = caller_st,
    caller_sb' = caller_sb,
    caller_next_dirty' = caller_next_dirty,
    inner_live' = inner_live,
    satb_active' = satb_active,
    live_clobbered' = live_clobbered,
    satb_dropped' = satb_dropped,
    stack_corrupted' = stack_corrupted,
  }

  action step = any {
    enterPrompt,
    captureSubOneshot,
    promoteSub,
    invokeOneshotComposable,
    captureInnerLive,
    toggleSatb,
    returnUnderflowSafe,
    returnPromptChainSafe,
    fallbackReset,
  }

  action stepNegUnderflowIgnoreInner = any { step, badUnderflowIgnoreInner }
  action stepNegSkipUnpoisonedSub = any { step, badSkipUnpoisonedSub }
  action stepNegPoisonPromotedSub = any { step, badPoisonPromotedSub }
  action stepNegReclaimDuringSatb = any { step, badReclaimDuringSatb }
  action stepNegNonMonotonicLink = any { step, badNonMonotonicLink }
  action stepNegDoubleReclaim = any { step, badDoubleReclaim }

  val inv_no_live_clobber = not(live_clobbered)
  val inv_no_satb_drop = not(satb_dropped)
  val inv_no_double_reclaim = not(double_reclaimed)
  val inv_stack_bounded = not(stack_corrupted) and stack_break >= 0 and stack_break <= SB0
  val inv_poisoned_link_valid = (sub_st != ST_POISONED) or (sub_consumed and sub_sb < sub_link and sub_link <= prompt_sb)

  val inv_all_safe = all {
    inv_no_live_clobber,
    inv_no_satb_drop,
    inv_no_double_reclaim,
    inv_stack_bounded,
    inv_poisoned_link_valid,
  }

  run zeroLeakCycleTest = {
    init
      .then(enterPrompt)
      .then(captureSubOneshot)
      .then(invokeOneshotComposable)
      .then(returnUnderflowSafe)
      .then(returnPromptChainSafe)
      .then(all { assert(stack_break == SB0), assert(inv_all_safe), step })
  }

  run escapedSubDeclinesReclaimTest = {
    init
      .then(enterPrompt)
      .then(captureSubOneshot)
      .then(all {
        assert(sub_st == ST_LIVE),
        assert(not(sub_consumed)),
        assert(inv_all_safe),
        fallbackReset
      })
  }

  run promotedSubNeverPoisonedTest = {
    init
      .then(enterPrompt)
      .then(captureSubOneshot)
      .then(promoteSub)
      .then(all {
        assert(sub_st == ST_PROMOTED),
        assert(inv_all_safe),
        fallbackReset
      })
  }

  run satbGuardTest = {
    init
      .then(enterPrompt)
      .then(captureSubOneshot)
      .then(invokeOneshotComposable)
      .then(toggleSatb)
      .then(all {
        assert(satb_active),
        assert(inv_all_safe),
        fallbackReset
      })
  }
}
