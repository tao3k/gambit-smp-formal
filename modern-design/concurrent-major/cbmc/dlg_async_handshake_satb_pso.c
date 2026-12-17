/*
 * CBMC Weak-Memory (PSO) Formal Verification Harness:
 *   Doligez-Leroy-Gonthier (DLG) Asynchronous Two-Handshake SATB Major GC,
 *   FFI-Park Proxy Acquire Reload & Stack Watermark Return-Barrier
 *   (Doligez-Gonthier POPL '94 / Yuasa '90 / JEP 312 / JEP 376).
 *
 * Verifies under weak-memory PSO store-buffer reordering:
 *   1. Two-Handshake Ordering (`IM_SYNC1 -> IM_SYNC2`): Coordinator waits for
 *      `p1_ack >= PH_IM_SYNC1` before opening `IM_SYNC2`, guaranteeing `p1`'s
 *      `wb_satb` is armed before any peer scans roots (eliminating the classic
 *      1-handshake lost-object race).
 *   2. FFI-Park Proxy + Unpark Acquire Reload: When Coordinator proxies `IM_SYNC1`
 *      for an `FFI_PARKED` processor, `p1` executes `fence_acquire()` on unpark
 *      and reloads `wb_satb` before mutating heap slots.
 *   3. Stack Watermark Return-Barrier: Returning into a cold stack frame below
 *      `stack_watermark` shades the cold-frame pointer into `p1`'s SATB buffer
 *      BEFORE transferring/overwriting the frame slot.
 *   4. `RM_SYNC1 -> RM_SYNC2` Flush Ordering: `p1` flushes its SATB entry to the
 *      global mark queue with `fence_release()` BEFORE writing `p1_ack = PH_RM_SYNC1`;
 *      Coordinator executes `fence_acquire()` after observing `p1_ack == PH_RM_SYNC1`,
 *      drains the global mark queue, and ONLY THEN enters `SWEEPING`.
 *
 * Safe verification:
 *   cbmc --mm pso --bounds-check --signed-overflow-check --unwind 4 \
 *     modern-design/concurrent-major/cbmc/dlg_async_handshake_satb_pso.c
 *
 * Mutation-killing checks (each MUST fail with exit code 10):
 *   -DMUTANT_SINGLE_HANDSHAKE_IM
 *   -DMUTANT_UNPARK_SKIP_ACQUIRE_WB_RELOAD
 *   -DMUTANT_RETURN_BARRIER_SKIP_COLD_SCAN
 *   -DMUTANT_SWEEP_BEFORE_RM_FLUSH
 *   -DMUTANT_SKIP_RM_RELEASE_BEFORE_ACK
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

#define PH_IDLE     0
#define PH_IM_SYNC1 1
#define PH_IM_SYNC2 2
#define PH_MARKING  3
#define PH_RM_SYNC1 4
#define PH_SWEEPING 5

/* Shared coordinator / processor 1 handshake & SATB state (scalar globals for fast PSO) */
static int g_coord_phase = PH_IDLE;
static int g_p1_ack = PH_IDLE;
static int g_p1_parked = 1;           /* p1 starts FFI-parked during IM_SYNC1 */
static int g_p1_proxy_wb_satb = 0;    /* armed by coordinator proxy while p1 parked */
static int g_p1_local_wb_satb = 0;    /* p1's cached wb_satb flag */
static int g_p1_cold_frame_has_x = 1; /* live snapshot object X in p1's cold frame */
static int g_p1_satb_buf_x = 0;       /* p1's local unflushed SATB entry */
static int g_global_mark_q_x = 0;     /* global SATB mark queue entry for X */
static int g_x_marked = 0;            /* final mark bitmap bit for X */
static int g_x_live_in_black = 0;     /* X transferred to already-scanned black object */
static int g_sweep_started = 0;

static void mutator_p1_thread(void) {
  /* 1. Wait until coordinator has moved past IM_SYNC1 (proxying parked p1). */
  if (g_coord_phase >= PH_IM_SYNC2) {
    /* Exit FFI park: MUST acquire-reload proxy-armed wb_satb! */
    g_p1_parked = 0;
#ifndef MUTANT_UNPARK_SKIP_ACQUIRE_WB_RELOAD
    fence_acquire();
    g_p1_local_wb_satb = g_p1_proxy_wb_satb;
#endif

    /* Acknowledge IM_SYNC2 (hot stack scan only; cold frame stays lazy below watermark). */
    g_p1_ack = PH_IM_SYNC2;

    /* Return across stack_watermark into cold frame holding X and transfer X to black obj. */
    if (g_p1_cold_frame_has_x) {
      g_p1_cold_frame_has_x = 0;
#ifndef MUTANT_RETURN_BARRIER_SKIP_COLD_SCAN
      if (g_p1_local_wb_satb) {
        g_p1_satb_buf_x = 1;
      }
#endif
      g_x_live_in_black = 1;
    }

    /* Acknowledge RM_SYNC1: flush local SATB buffer to global queue BEFORE release-ack! */
    if (g_p1_satb_buf_x) {
      g_global_mark_q_x = 1;
      g_p1_satb_buf_x = 0;
    }
#ifndef MUTANT_SKIP_RM_RELEASE_BEFORE_ACK
    fence_release();
#endif
    g_p1_ack = PH_RM_SYNC1;
  }
}

static void coordinator_thread(void) {
  /* Phase 1: IM_SYNC1 — proxy-arm parked p1's wb_satb before opening IM_SYNC2. */
#ifndef MUTANT_SINGLE_HANDSHAKE_IM
  g_coord_phase = PH_IM_SYNC1;
  if (g_p1_parked) {
    g_p1_proxy_wb_satb = 1;
    fence_release();
    g_p1_ack = PH_IM_SYNC1;
  }
#endif

  /* Phase 2: Open IM_SYNC2 (p0 scans roots independently). */
  g_coord_phase = PH_IM_SYNC2;

  /* Phase 3: Advance to RM_SYNC1 and wait for p1 to flush its SATB buffer. */
#ifdef MUTANT_SWEEP_BEFORE_RM_FLUSH
  /* Buggy: skips waiting for RM_SYNC1 flush before sweeping! */
  if (g_x_live_in_black) {
    g_sweep_started = 1;
  }
#else
  if (g_p1_ack == PH_RM_SYNC1) {
    fence_acquire();
    /* Drain global mark queue (and any cold frame if p1 never returned) before sweeping. */
    if (g_global_mark_q_x || g_p1_cold_frame_has_x) {
      g_x_marked = 1;
    }
    g_sweep_started = 1;
  }
#endif
}

int main(void) {
__CPROVER_ASYNC_1:
  mutator_p1_thread();

  coordinator_thread();

  /* Core DLG + SATB + Stack Watermark Safety Property:
   * Whenever sweep starts while live snapshot object X was transferred into a black object,
   * X MUST have been marked BLACK (zero lost live objects under PSO weak memory!). */
  if (g_sweep_started && g_x_live_in_black) {
    assert(g_x_marked == 1);
  }

  return 0;
}
