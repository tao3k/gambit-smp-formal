// Protocol specification for IM_SYNC1 Still-Bloom DRF-0 Handshake & wb_hot_card_ SATB Safety
// Grounded in:
//   - lib/_mem/concurrent-satb-handshake.inc.c (major_hs_phase_expected_tag, parked-proxy ack)
//   - lib/_mem/concurrent-satb-mark.inc.c      (major_still_bloom_ready_=0 before memset)
//   - lib/_mem/write-barrier.inc.c             (major_still_bloom_load_relaxed, wb_hot_card_)
//   - include/_gambit/memory_state.h.in      (___GC_SYNC_WB_FLAGS clears wb_hot_card_ under SATB)

module im_sync1_still_bloom_and_hot_card {
  var phase: str            // "idle" | "im_sync1" | "im_sync2" | "marking"
  var target_tag: int       // 0 | 1 | 2
  var bloom_ready: bool
  var bloom_clearing: bool
  var parked_ack_stamped: bool
  var satb_active: bool
  var wb_hot_card_active: bool
  var bloom_race_bug: bool
  var torn_skip_im2_bug: bool
  var satb_bypass_bug: bool

  action init = all {
    phase' = "idle",
    target_tag' = 0,
    bloom_ready' = false,
    bloom_clearing' = false,
    parked_ack_stamped' = false,
    satb_active' = false,
    wb_hot_card_active' = false,
    bloom_race_bug' = false,
    torn_skip_im2_bug' = false,
    satb_bypass_bug' = false,
  }

  action start_reset_safe = all {
    phase == "idle",
    not(bloom_clearing),
    bloom_ready' = false,
    bloom_clearing' = true,
    parked_ack_stamped' = false,
    phase' = phase,
    target_tag' = target_tag,
    satb_active' = satb_active,
    wb_hot_card_active' = wb_hot_card_active,
    bloom_race_bug' = bloom_race_bug,
    torn_skip_im2_bug' = torn_skip_im2_bug,
    satb_bypass_bug' = satb_bypass_bug,
  }

  action finish_reset_to_im_sync1 = all {
    phase == "idle",
    bloom_clearing,
    phase' = "im_sync1",
    target_tag' = 1,
    bloom_clearing' = false,
    bloom_ready' = false,
    satb_active' = true,
    wb_hot_card_active' = false,
    parked_ack_stamped' = parked_ack_stamped,
    bloom_race_bug' = bloom_race_bug,
    torn_skip_im2_bug' = torn_skip_im2_bug,
    satb_bypass_bug' = satb_bypass_bug,
  }

  action stamp_parked_ack_im1 = all {
    phase == "im_sync1",
    not(parked_ack_stamped),
    parked_ack_stamped' = true,
    phase' = phase,
    target_tag' = target_tag,
    bloom_ready' = bloom_ready,
    bloom_clearing' = bloom_clearing,
    satb_active' = satb_active,
    wb_hot_card_active' = wb_hot_card_active,
    bloom_race_bug' = bloom_race_bug,
    torn_skip_im2_bug' = torn_skip_im2_bug,
    satb_bypass_bug' = satb_bypass_bug,
  }

  action finalize_im_sync1_safe = all {
    phase == "im_sync1",
    parked_ack_stamped,
    phase' = "im_sync2",
    target_tag' = 2,
    bloom_ready' = true,
    bloom_clearing' = bloom_clearing,
    parked_ack_stamped' = parked_ack_stamped,
    satb_active' = satb_active,
    wb_hot_card_active' = wb_hot_card_active,
    bloom_race_bug' = bloom_race_bug,
    torn_skip_im2_bug' = torn_skip_im2_bug,
    satb_bypass_bug' = satb_bypass_bug,
  }

  action enter_marking = all {
    phase == "im_sync2",
    phase' = "marking",
    target_tag' = 0,
    bloom_ready' = bloom_ready,
    bloom_clearing' = bloom_clearing,
    parked_ack_stamped' = parked_ack_stamped,
    satb_active' = satb_active,
    wb_hot_card_active' = wb_hot_card_active,
    bloom_race_bug' = bloom_race_bug,
    torn_skip_im2_bug' = torn_skip_im2_bug,
    satb_bypass_bug' = satb_bypass_bug,
  }

  action finish_cycle_to_idle = all {
    phase == "marking",
    phase' = "idle",
    target_tag' = 0,
    bloom_ready' = false,
    parked_ack_stamped' = false,
    satb_active' = false,
    bloom_clearing' = bloom_clearing,
    wb_hot_card_active' = wb_hot_card_active,
    bloom_race_bug' = bloom_race_bug,
    torn_skip_im2_bug' = torn_skip_im2_bug,
    satb_bypass_bug' = satb_bypass_bug,
  }

  action cache_hot_card_idle = all {
    not(satb_active),
    wb_hot_card_active' = true,
    phase' = phase,
    target_tag' = target_tag,
    bloom_ready' = bloom_ready,
    bloom_clearing' = bloom_clearing,
    parked_ack_stamped' = parked_ack_stamped,
    satb_active' = satb_active,
    bloom_race_bug' = bloom_race_bug,
    torn_skip_im2_bug' = torn_skip_im2_bug,
    satb_bypass_bug' = satb_bypass_bug,
  }

  action step = any {
    start_reset_safe,
    finish_reset_to_im_sync1,
    stamp_parked_ack_im1,
    finalize_im_sync1_safe,
    enter_marking,
    finish_cycle_to_idle,
    cache_hot_card_idle,
  }

  val inv_drf0_and_hot_card = all {
    not(bloom_race_bug),
    not(torn_skip_im2_bug),
    not(satb_bypass_bug),
    bloom_clearing implies not(bloom_ready),
    satb_active implies not(wb_hot_card_active),
    (phase == "im_sync2") implies (parked_ack_stamped and target_tag == 2),
  }
}
