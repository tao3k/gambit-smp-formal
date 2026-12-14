// Quint Multi-Actor Interleaving Model:
// Runtime TLS Readiness Initialization/Finalization & Image Enrollment.

module runtime_tls_image_interleaving {
  import architecture_traits.* from "../../../common/quint/architecture_traits"
  val forbid_fast_during_global_close = true
  val forbid_enroll_after_global_close = true
  val require_clean_drain_before_finalizer = true

  var runtime_published: bool
  var cache_published: bool
  var fast_published: bool
  var global_closing: bool
  var late_tsd_pending: int   // 0..2
  var active_images: int      // 0..2
  var finalizer_done: bool

  action init = all {
    runtime_published' = false,
    cache_published' = false,
    fast_published' = false,
    global_closing' = false,
    late_tsd_pending' = 0,
    active_images' = 0,
    finalizer_done' = false,
  }

  action publish_runtime = all {
    not(runtime_published),
    runtime_published' = true,
    cache_published' = cache_published, fast_published' = fast_published,
    global_closing' = global_closing, late_tsd_pending' = late_tsd_pending,
    active_images' = active_images, finalizer_done' = finalizer_done,
  }

  action publish_cache = all {
    runtime_published, not(cache_published),
    cache_published' = true,
    runtime_published' = runtime_published, fast_published' = fast_published,
    global_closing' = global_closing, late_tsd_pending' = late_tsd_pending,
    active_images' = active_images, finalizer_done' = finalizer_done,
  }

  action publish_fast = all {
    cache_published, not(fast_published),
    if (forbid_fast_during_global_close) not(global_closing) else true,
    fast_published' = true,
    runtime_published' = runtime_published, cache_published' = cache_published,
    global_closing' = global_closing, late_tsd_pending' = late_tsd_pending,
    active_images' = active_images, finalizer_done' = finalizer_done,
  }

  action enroll_image = all {
    runtime_published, active_images < 2,
    if (forbid_enroll_after_global_close) not(global_closing) else true,
    active_images' = active_images + 1,
    runtime_published' = runtime_published, cache_published' = cache_published,
    fast_published' = fast_published, global_closing' = global_closing,
    late_tsd_pending' = late_tsd_pending, finalizer_done' = finalizer_done,
  }

  action unload_image = all {
    active_images > 0,
    active_images' = active_images - 1,
    runtime_published' = runtime_published, cache_published' = cache_published,
    fast_published' = fast_published, global_closing' = global_closing,
    late_tsd_pending' = late_tsd_pending, finalizer_done' = finalizer_done,
  }

  action begin_global_close = all {
    runtime_published, not(global_closing),
    global_closing' = true,
    fast_published' = false,
    runtime_published' = runtime_published, cache_published' = cache_published,
    late_tsd_pending' = late_tsd_pending, active_images' = active_images,
    finalizer_done' = finalizer_done,
  }

  action derive_late_tsd = all {
    global_closing, not(finalizer_done), late_tsd_pending < 2,
    late_tsd_pending' = late_tsd_pending + 1,
    runtime_published' = runtime_published, cache_published' = cache_published,
    fast_published' = fast_published, global_closing' = global_closing,
    active_images' = active_images, finalizer_done' = finalizer_done,
  }

  action drain_late_tsd = all {
    late_tsd_pending > 0,
    late_tsd_pending' = late_tsd_pending - 1,
    runtime_published' = runtime_published, cache_published' = cache_published,
    fast_published' = fast_published, global_closing' = global_closing,
    active_images' = active_images, finalizer_done' = finalizer_done,
  }

  action finish_finalizer = all {
    global_closing, not(finalizer_done),
    if (require_clean_drain_before_finalizer) (
      late_tsd_pending == 0 and not(fast_published) and active_images == 0
    ) else true,
    finalizer_done' = true,
    runtime_published' = runtime_published, cache_published' = cache_published,
    fast_published' = fast_published, global_closing' = global_closing,
    late_tsd_pending' = late_tsd_pending, active_images' = active_images,
  }

  action stutter = all {
    runtime_published' = runtime_published, cache_published' = cache_published,
    fast_published' = fast_published, global_closing' = global_closing,
    late_tsd_pending' = late_tsd_pending, active_images' = active_images,
    finalizer_done' = finalizer_done,
  }

  action step = any {
    publish_runtime, publish_cache, publish_fast, enroll_image, unload_image,
    begin_global_close, derive_late_tsd, drain_late_tsd, finish_finalizer, stutter,
  }

  val inv_fast_not_closing = all {
    fast_published implies cache_published,
    safepoint_lock_inv(if (fast_published) 1 else 0, global_closing, false),
  }
  val inv_finalizer_drained = all {
    finalizer_done implies global_closing,
    safepoint_lock_inv(
      late_tsd_pending + active_images + (if (fast_published) 1 else 0),
      finalizer_done,
      false
    ),
  }
  val inv_all = inv_fast_not_closing and inv_finalizer_drained
}
