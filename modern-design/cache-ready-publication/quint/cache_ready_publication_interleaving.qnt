// -*- mode: Bluespec; -*-
// Multi-actor concurrent interleaving model for cache-ready publication,
// pre-publication rollback, reader snapshot pinning, and shutdown retirement.
// Unbounded parametric laws live in `CacheReadyPublicationLaws.lean` (Zero-Mirror).

module cache_ready_publication_interleaving {
  import architecture_traits.* from "../../../common/quint/architecture_traits"
  val init_before_publish = true
  val forbid_rollback_after_publish = true
  val drain_pins_before_reclaim = true

  // Publisher phase: 0=alloc, 1=init_done, 2=published, 3=rolled_back, 4=retired, 5=reclaimed
  var pub_phase: int
  var entry_initialized: bool
  var entry_visible: bool
  var entry_freed: bool

  // Concurrent reader & diagnostic snapshotter pins
  var r1_pinned: bool
  var r2_pinned: bool
  var active_pins: int

  // Fault latches
  var read_uninitialized: bool
  var read_after_free: bool

  action init = all {
    pub_phase' = 0,
    entry_initialized' = false,
    entry_visible' = false,
    entry_freed' = false,
    r1_pinned' = false,
    r2_pinned' = false,
    active_pins' = 0,
    read_uninitialized' = false,
    read_after_free' = false,
  }

  action pub_initialize = all {
    pub_phase == 0,
    pub_phase' = 1,
    entry_initialized' = true,
    entry_visible' = entry_visible,
    entry_freed' = entry_freed,
    r1_pinned' = r1_pinned,
    r2_pinned' = r2_pinned,
    active_pins' = active_pins,
    read_uninitialized' = read_uninitialized,
    read_after_free' = read_after_free,
  }

  action pub_publish = all {
    if (init_before_publish) pub_phase == 1 else (pub_phase == 0 or pub_phase == 1),
    pub_phase' = 2,
    entry_visible' = true,
    entry_initialized' = entry_initialized,
    entry_freed' = entry_freed,
    r1_pinned' = r1_pinned,
    r2_pinned' = r2_pinned,
    active_pins' = active_pins,
    read_uninitialized' = read_uninitialized,
    read_after_free' = read_after_free,
  }

  action pub_rollback = all {
    if (forbid_rollback_after_publish) (pub_phase == 0 or pub_phase == 1) else (pub_phase <= 2),
    pub_phase' = 3,
    entry_visible' = false,
    entry_freed' = true,
    read_after_free' = (read_after_free or (active_pins > 0)),
    entry_initialized' = entry_initialized,
    r1_pinned' = r1_pinned,
    r2_pinned' = r2_pinned,
    active_pins' = active_pins,
    read_uninitialized' = read_uninitialized,
  }

  action pub_retire = all {
    pub_phase == 2,
    pub_phase' = 4,
    entry_visible' = false,
    entry_initialized' = entry_initialized,
    entry_freed' = entry_freed,
    r1_pinned' = r1_pinned,
    r2_pinned' = r2_pinned,
    active_pins' = active_pins,
    read_uninitialized' = read_uninitialized,
    read_after_free' = read_after_free,
  }

  action pub_reclaim = all {
    pub_phase == 4,
    not(drain_pins_before_reclaim) or (active_pins == 0),
    pub_phase' = 5,
    entry_freed' = true,
    read_after_free' = (read_after_free or (active_pins > 0)),
    entry_initialized' = entry_initialized,
    entry_visible' = entry_visible,
    r1_pinned' = r1_pinned,
    r2_pinned' = r2_pinned,
    active_pins' = active_pins,
    read_uninitialized' = read_uninitialized,
  }

  action r1_pin = all {
    not(r1_pinned),
    entry_visible,
    r1_pinned' = true,
    active_pins' = active_pins + 1,
    read_uninitialized' = (read_uninitialized or not(entry_initialized)),
    read_after_free' = (read_after_free or entry_freed),
    pub_phase' = pub_phase,
    entry_initialized' = entry_initialized,
    entry_visible' = entry_visible,
    entry_freed' = entry_freed,
    r2_pinned' = r2_pinned,
  }

  action r1_unpin = all {
    r1_pinned,
    r1_pinned' = false,
    active_pins' = active_pins - 1,
    read_after_free' = (read_after_free or entry_freed),
    pub_phase' = pub_phase,
    entry_initialized' = entry_initialized,
    entry_visible' = entry_visible,
    entry_freed' = entry_freed,
    r2_pinned' = r2_pinned,
    read_uninitialized' = read_uninitialized,
  }

  action r2_pin = all {
    not(r2_pinned),
    entry_visible,
    r2_pinned' = true,
    active_pins' = active_pins + 1,
    read_uninitialized' = (read_uninitialized or not(entry_initialized)),
    read_after_free' = (read_after_free or entry_freed),
    pub_phase' = pub_phase,
    entry_initialized' = entry_initialized,
    entry_visible' = entry_visible,
    entry_freed' = entry_freed,
    r1_pinned' = r1_pinned,
  }

  action r2_unpin = all {
    r2_pinned,
    r2_pinned' = false,
    active_pins' = active_pins - 1,
    read_after_free' = (read_after_free or entry_freed),
    pub_phase' = pub_phase,
    entry_initialized' = entry_initialized,
    entry_visible' = entry_visible,
    entry_freed' = entry_freed,
    r1_pinned' = r1_pinned,
    read_uninitialized' = read_uninitialized,
  }

  action step = any {
    pub_initialize,
    pub_publish,
    pub_rollback,
    pub_retire,
    pub_reclaim,
    r1_pin,
    r1_unpin,
    r2_pin,
    r2_unpin,
  }

  val inv_no_uninit_read = not(read_uninitialized)
  val inv_no_uaf = refcount_reclamation_inv(entry_visible, active_pins, entry_freed, if (entry_freed) 1 else 0, read_after_free)
  val inv_pin_count = active_pins == (if (r1_pinned) 1 else 0) + (if (r2_pinned) 1 else 0)
  val inv_all = inv_no_uninit_read and inv_no_uaf and inv_pin_count
}
