/*
 * CBMC PSO Weak-Memory Verification Harness:
 *   1. Parallel Beltway Survivor chunk publication & stealing `gc_role`
 *      release/acquire discipline (`lib/_mem/object-scanning.inc.c:121,220`,
 *      `lib/_mem/generational-survivor.inc.c:358`).
 *   2. Zero-STW Concurrent Mature-Still Sweep unlink-on-free + `major_sweep_active_`
 *      STW safepoint gate, `gc_still_hints_.overflow` invalidation, `RM_SYNC2`
 *      `wb_hot_still_obj_` clearing, and idle/teardown `satb_buf_` discarding
 *      (`lib/_mem/concurrent-immix-sweep.inc.c`, `lib/_mem/generational-card-scan.inc.c`,
 *      `lib/_mem/concurrent-satb-handshake.inc.c`, `lib/_mem/mem-setup-cleanup.inc.c`,
 *      `lib/_setup/vm-resize-tx.inc`).
 *
 * Clean verification:
 *   cbmc --mm pso --bounds-check --unwind 6 concurrent_still_sweep_and_surv_role_pso.c
 *
 * Adversarial mutants (each must FAIL with rc=10):
 *   -DMUTANT_NONATOMIC_SURV_ROLE_SEAL
 *   -DMUTANT_PUBLISH_SURV_CHUNK_BEFORE_ROLE
 *   -DMUTANT_SKIP_STILL_HINTS_OVERFLOW_ON_SWEEP_FREE
 *   -DMUTANT_FREE_STILL_BEFORE_UNLINK
 *   -DMUTANT_KEEP_WB_HOT_STILL_ACROSS_RM_SYNC2
 *   -DMUTANT_FLUSH_SATB_DURING_IDLE_TEARDOWN
 */

#include <assert.h>
#include <stdint.h>

extern _Bool nondet_bool(void);
extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

/* --- Scenario 1: Parallel Survivor Chunk Stealing & `gc_role` Atomicity --- */

static uint8_t g_surv_gc_role = 0u;
static uint8_t g_surv_role_atomic_tag = 0u;
static uint32_t g_surv_chunk_has_old_surv_edge = 0u;
static uint32_t g_surv_chunk_published = 0u;
static uint32_t g_surv_role_tear_detected = 0u;
static uint32_t g_surv_missed_card_detected = 0u;

static void surv_owner_thread(void) {
  /* 1. Claim fresh survivor msection (`next_surv_heap_msection`). */
#ifndef MUTANT_PUBLISH_SURV_CHUNK_BEFORE_ROLE
  __CPROVER_atomic_begin();
  g_surv_gc_role = 7u;
  g_surv_role_atomic_tag = 1u;
  __CPROVER_atomic_end();
  fence_release();
#endif

  /* 2. Copy object containing new-survivor -> old-survivor edge & end_surv_chunk. */
  g_surv_chunk_has_old_surv_edge = 1u;
  fence_release();
  __CPROVER_atomic_begin();
  g_surv_chunk_published = 1u;
  __CPROVER_atomic_end();

#ifdef MUTANT_PUBLISH_SURV_CHUNK_BEFORE_ROLE
  fence_release();
  __CPROVER_atomic_begin();
  g_surv_gc_role = 7u;
  g_surv_role_atomic_tag = 1u;
  __CPROVER_atomic_end();
#endif

  /* 3. Full survivor msection seal (`object-scanning.inc:220`). */
#ifdef MUTANT_NONATOMIC_SURV_ROLE_SEAL
  g_surv_role_atomic_tag = 0u;
  g_surv_gc_role = 7u;
#else
  fence_release();
  __CPROVER_atomic_begin();
  g_surv_gc_role = 7u;
  g_surv_role_atomic_tag = 1u;
  __CPROVER_atomic_end();
#endif
}

static void surv_stealer_thread(void) {
  uint32_t pub = 0u;
  __CPROVER_atomic_begin();
  pub = g_surv_chunk_published;
  __CPROVER_atomic_end();
  if (pub != 0u) {
    uint8_t crole = 0u;
    uint8_t atomic_ok = 0u;
    fence_acquire();
    __CPROVER_atomic_begin();
    crole = g_surv_gc_role;
    atomic_ok = g_surv_role_atomic_tag;
    __CPROVER_atomic_end();
    if (atomic_ok == 0u) {
      g_surv_role_tear_detected = 1u;
    }
    if (g_surv_chunk_has_old_surv_edge != 0u && crole != 7u) {
      g_surv_missed_card_detected = 1u;
    }
  }
}

/* --- Scenario 2: Zero-STW Concurrent Still Sweep vs `gc_still_hints_` & Teardown --- */

#define STILL_NODES 2

static uint32_t g_still_alive[STILL_NODES] = { 1u, 1u };
static int32_t g_still_next[STILL_NODES] = { 1, -1 };
static int32_t g_still_head = 0;

static int32_t g_hint_entries[STILL_NODES] = { 1, -1 };
static uint32_t g_hint_count = 1u;
static uint32_t g_hint_overflow = 0u;
static int32_t g_wb_hot_still_id = 1;

static uint32_t g_setup_state = 1u;
static uint32_t g_major_phase_active = 1u;
static uint32_t g_major_sweep_active = 0u;
static uint32_t g_in_stw = 0u;
static int32_t g_satb_buf_slot = 1;
static uint32_t g_satb_idx = 1u;
static uint32_t g_sweep_done_flag = 0u;

static uint32_t g_uaf_detected = 0u;
static uint32_t g_dangling_link_detected = 0u;
static uint32_t g_missed_wb_detected = 0u;

static void still_sweeper_thread(void) {
  int32_t link1 = g_still_next[1];
  uint32_t can_sweep = 0u;

  /* Enter non-STW `major_sweep_step` strictly outside STW (`g_in_stw == 0`). */
  __CPROVER_atomic_begin();
  if (g_in_stw == 0u) {
    g_major_sweep_active = 1u;
    can_sweep = 1u;
  }
  __CPROVER_atomic_end();
  if (can_sweep == 0u) {
    return;
  }

  /* RM_SYNC2 transition disarms SATB and clears wb_hot_still_obj_. */
#ifndef MUTANT_KEEP_WB_HOT_STILL_ACROSS_RM_SYNC2
  g_wb_hot_still_id = -1;
#endif
  fence_release();

  /* `major_sweep_stills_for_ps_ex` sweeps node 0 (kept) and node 1 (dead):
   * unlinks `*last = link` BEFORE freeing node 1. */
#ifdef MUTANT_FREE_STILL_BEFORE_UNLINK
  g_still_alive[1] = 0u;
  /* Buggy: frees dead node and exits step / safepoint before unlinking! */
  fence_release();
  __CPROVER_atomic_begin();
  g_major_sweep_active = 0u;
  __CPROVER_atomic_end();
#else
  __CPROVER_atomic_begin();
  g_still_next[0] = link1;
  __CPROVER_atomic_end();
  fence_release();
  g_still_alive[1] = 0u;
#endif

#ifndef MUTANT_SKIP_STILL_HINTS_OVERFLOW_ON_SWEEP_FREE
  fence_release();
  __CPROVER_atomic_begin();
  g_hint_overflow = 1u;
  __CPROVER_atomic_end();
#endif

  fence_release();
  __CPROVER_atomic_begin();
  g_major_sweep_active = 0u;
  g_major_phase_active = 0u;
  g_sweep_done_flag = 1u;
  __CPROVER_atomic_end();
}

static void still_observer_and_minor_gc_thread(void) {
  uint32_t entered_stw = 0u;
  uint32_t done = 0u;

  /* STW safepoint list-walk check: STW excludes `major_sweep_step`. */
  __CPROVER_atomic_begin();
  if (g_major_sweep_active == 0u) {
    g_in_stw = 1u;
    entered_stw = 1u;
  }
  __CPROVER_atomic_end();
  if (entered_stw != 0u) {
    int32_t h;
    fence_acquire();
    __CPROVER_atomic_begin();
    h = g_still_head;
    __CPROVER_atomic_end();
    fence_acquire();
    if (h >= 0 && h < STILL_NODES) {
      if (g_still_alive[h] == 0u) {
        g_dangling_link_detected = 1u;
      } else {
        int32_t nx;
        __CPROVER_atomic_begin();
        nx = g_still_next[h];
        __CPROVER_atomic_end();
        fence_acquire();
        if (nx >= 0 && nx < STILL_NODES && g_still_alive[nx] == 0u) {
          g_dangling_link_detected = 1u;
        }
      }
    }
    __CPROVER_atomic_begin();
    g_in_stw = 0u;
    __CPROVER_atomic_end();
  }

  /* Post-sweep Minor GC / Address-Recycle / Teardown checks. */
  __CPROVER_atomic_begin();
  done = g_sweep_done_flag;
  __CPROVER_atomic_end();
  if (done != 0u) {
    fence_acquire();
    if (nondet_bool()) {
      /* Minor GC `scan_dirty_mature_stills`. */
      uint32_t ovf = 0u;
      __CPROVER_atomic_begin();
      ovf = g_hint_overflow;
      __CPROVER_atomic_end();
      fence_acquire();
      if (ovf == 0u) {
        uint32_t i;
        for (i = 0u; i < g_hint_count; i++) {
          int32_t id = g_hint_entries[i];
          if (id >= 0 && id < STILL_NODES && g_still_alive[id] == 0u) {
            g_uaf_detected = 1u;
          }
        }
      } else {
        int32_t cur = g_still_head;
        while (cur >= 0 && cur < STILL_NODES) {
          if (g_still_alive[cur] == 0u) {
            g_uaf_detected = 1u;
          }
          cur = g_still_next[cur];
        }
      }
    } else if (nondet_bool()) {
      /* Recycled mature still address 1 (`B'`) checks `wb_hot_still_obj_`. */
      if (g_wb_hot_still_id == 1) {
        g_missed_wb_detected = 1u;
      }
    } else {
      /* `___cleanup()` VM teardown (`setup_state == 2`, `major_phase == IDLE`). */
      g_setup_state = 2u;
#ifdef MUTANT_FLUSH_SATB_DURING_IDLE_TEARDOWN
      if (g_satb_idx > 0u) {
        int32_t sid = g_satb_buf_slot;
        if (sid >= 0 && sid < STILL_NODES && g_still_alive[sid] == 0u) {
          g_uaf_detected = 1u;
        }
      }
#else
      if (g_setup_state == 1u && g_major_phase_active != 0u) {
        int32_t sid = g_satb_buf_slot;
        if (sid >= 0 && sid < STILL_NODES && g_still_alive[sid] == 0u) {
          g_uaf_detected = 1u;
        }
      } else {
        g_satb_idx = 0u;
      }
#endif
    }
  }
}

int main(void) {
  if (nondet_bool()) {
  __CPROVER_ASYNC_1:
    surv_owner_thread();
    surv_stealer_thread();
    assert(g_surv_role_tear_detected == 0u);
    assert(g_surv_missed_card_detected == 0u);
  } else {
  __CPROVER_ASYNC_2:
    still_sweeper_thread();
    still_observer_and_minor_gc_thread();
    assert(g_dangling_link_detected == 0u);
    assert(g_uaf_detected == 0u);
    assert(g_missed_wb_detected == 0u);
  }
  return 0;
}
