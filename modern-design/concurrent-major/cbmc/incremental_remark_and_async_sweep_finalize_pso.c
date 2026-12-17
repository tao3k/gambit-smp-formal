/*
 * CBMC Weak-Memory PSO (--mm pso) Verification Harness:
 * Bounded-Budget STW Remark Bounce, Post-Snapshot Catch-Up Seeding,
 * and Zero-STW Concurrent Sweep Finalization.
 *
 * Models two concurrent SMP processors under PSO store-buffer reordering:
 *   - Thread 0 (Sweep Worker / Minor-End Post-Snapshot Seeder):
 *       (A) Publishes `g_sweep_dead_secs = 1` with `fence_release()` BEFORE
 *           publishing `g_sweep_done = 1` when sweeping a 100%-dead section.
 *       (B) Publishes `g_x_marked = 1` with `fence_release()` BEFORE
 *           clearing `g_saw_prev_young = 0` during Minor GC catch-up seeding.
 *   - Thread 1 (Async Finalizer / RM_SYNC2 Skipper / Remark Bounce):
 *       (A) Observes `g_sweep_done == 1`, executes `fence_acquire()`, checks
 *           `g_sweep_dead_secs == 0`, and transitions `SWEEP -> IDLE` off-STW
 *           strictly when zero dead sections exist.
 *       (B) Observes `g_saw_prev_young == 0`, executes `fence_acquire()`, and
 *           asserts `g_x_marked == 1` before skipping STW Remark.
 *       (C) Verifies Remark bounce keeps `satb_active == 1` and defers
 *           weak-table clearing whenever bounded drain leaves remaining work.
 *
 * Negative Mutants (all 7 must fail with exit code 10 under `cbmc --mm pso`):
 *   -DMUTANT_RELAXED_SWEEP_DONE
 *   -DMUTANT_FINALIZE_IGNORE_DEAD
 *   -DMUTANT_BOUNCE_DISARM_SATB
 *   -DMUTANT_BOUNCE_EARLY_WEAK_CLEAR
 *   -DMUTANT_CLEAR_PREV_YOUNG_NO_SEED
 *   -DMUTANT_FINALIZE_IGNORE_ACTIVE_SWEEPER
 *   -DMUTANT_YOUNG_SHRINK_NO_FILLER
 *   -DMUTANT_REMARK_BOUNCE_BARRIER_DESYNC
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

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static int g_major_phase = 4; /* 0=IDLE, 2=MARK, 3=REMARK, 4=SWEEP */
static int g_sweep_done = 0;
static int g_sweep_dead_secs = 0;
static int g_sweep_active = 0;
static int g_sweep_cursor_reset = 0;
static int g_async_finalized_to_idle = 0;
static int g_straggler_aba_bug = 0;

static int g_x_marked = 0;
static int g_saw_prev_young = 1;
static int g_rm2_saw_unmarked = 0;

static void worker_thread(void) {
  /* Enter major_sweep_step: publish active sweeper before reading limit/cursor. */
  g_sweep_active = 1;
  fence_seq_cst();
  if (g_major_phase == 4) {
    /* If finalizer already reset cursor while we are active, ABA corruption occurs! */
    if (g_sweep_cursor_reset) {
      g_straggler_aba_bug = 1;
    }
    /* Part A: Sweep the final snapshotted mature section (100% dead). */
    g_sweep_dead_secs = 1;
#ifndef MUTANT_RELAXED_SWEEP_DONE
    fence_release();
#endif
    g_sweep_done = 1;
  }
  fence_seq_cst();
  g_sweep_active = 0;

  /* Part B: Minor GC catch-up seeding of post-snapshot mature section. */
#ifndef MUTANT_CLEAR_PREV_YOUNG_NO_SEED
  g_x_marked = 1;
  fence_release();
#endif
  g_saw_prev_young = 0;
}

static void finalizer_thread(void) {
  /* Part A: Attempt zero-STW CONCURRENT_SWEEP -> IDLE finalization. */
  if (g_sweep_done == 1) {
    fence_acquire();
    int dead = g_sweep_dead_secs;
    int active = g_sweep_active;
#ifdef MUTANT_FINALIZE_IGNORE_DEAD
    (void)dead;
    if (active == 0) {
      g_major_phase = 0;
      g_async_finalized_to_idle = 1;
    }
#elif defined(MUTANT_FINALIZE_IGNORE_ACTIVE_SWEEPER)
    (void)active;
    /* BUG: reset sweep cursor and transition to IDLE while straggler is active! */
    g_major_phase = 0;
    fence_seq_cst();
    g_sweep_cursor_reset = 1;
#else
    if (dead == 0 && active == 0) {
      g_major_phase = 0;
      fence_seq_cst();
      g_sweep_cursor_reset = 1;
      g_async_finalized_to_idle = 1;
    }
#endif
  }

  /* Part B: Attempt zero-STW RM_SYNC2 skip once saw_prev_young clears. */
  if (g_saw_prev_young == 0) {
    fence_acquire();
    if (g_x_marked == 0) {
      g_rm2_saw_unmarked = 1;
    }
  }
}

static void check_young_shrink_walkability(void) {
  /* Models in-place shrink of a young ___MOVABLE0 object (e.g. ___BIGASHRINK)
   * followed by IM_SYNC2 linear young-nursery span walking [alloc_start, hp). */
  int old_words = 8;
  int new_words = 4;
  int tail_hdr_valid = 0;

#ifndef MUTANT_YOUNG_SHRINK_NO_FILLER
  /* ___GC_SHRINK_HEADER / ___gc_shrink_object_slow writes a leaf ___sU8VECTOR
   * filler header of length (old_words - new_words - 1) at hdr + 1 + new_words. */
  int filler_words = old_words - new_words - 1;
  tail_hdr_valid = (filler_words == 3);
#endif

  /* Linear IM_SYNC2 walker steps from hdr + 1 + new_words: MUST see valid filler! */
  assert(tail_hdr_valid == 1);
}

static void check_remark_bounce_protocol(int remaining_work, int bounces, int overdue) {
  int phase = 3; /* REMARK */
  int satb_active = 1;
  int weak_cleared = 0;

#ifdef MUTANT_BOUNCE_EARLY_WEAK_CLEAR
  weak_cleared = 1;
#endif

  if (remaining_work > 0 && !overdue && bounces < 2) {
    phase = 2;
#ifdef MUTANT_BOUNCE_DISARM_SATB
    satb_active = 0;
#endif
  } else {
    satb_active = 0;
    weak_cleared = 1;
    phase = 4;
  }

  if (phase == 2) {
    assert(satb_active == 1);
    assert(weak_cleared == 0);
  } else {
    assert(phase == 4);
    assert(satb_active == 0);
    assert(weak_cleared == 1);
  }

  /* Verify lockstep barrier-count agreement between coordinator and worker:
   * coordinator decides bounce before BARRIER() and publishes post_phase;
   * Phase B will-shading mutates quiescence back > 0, so workers MUST branch
   * on frozen post_phase (never raw quiescence) to match BARRIER() counts. */
  if (remaining_work == 0) {
    int quiescence_after_phase_b = 1; /* will-action shading pushed work */
    int coord_barriers = 2; /* Phase B + sweep-stills BARRIER */
#ifdef MUTANT_REMARK_BOUNCE_BARRIER_DESYNC
    int worker_bounced = (quiescence_after_phase_b > 0);
    int worker_barriers = worker_bounced ? 1 : 2;
#else
    int post_phase = phase; /* frozen across BARRIER() */
    int worker_barriers = (post_phase == 2) ? 1 : 2;
#endif
    assert(worker_barriers == coord_barriers);
  }
}

int main(void) {
__CPROVER_ASYNC_1:
  worker_thread();
  finalizer_thread();

  /* Safety A: Dead section swept -> off-STW finalizer MUST NEVER transition to IDLE. */
  assert(g_async_finalized_to_idle == 0);
  assert(g_straggler_aba_bug == 0);
  assert(g_major_phase == 4);

  /* Safety B: RM_SYNC2 skip NEVER observes unmarked live X after saw_prev_young clears. */
  assert(g_rm2_saw_unmarked == 0);

  /* Safety C: Remark bounce preserves SATB arming & defers weak-table clearing. */
  check_remark_bounce_protocol(100, 0, 0);
  check_remark_bounce_protocol(100, 1, 0);
  check_remark_bounce_protocol(100, 2, 0);
  check_remark_bounce_protocol(100, 0, 1);
  check_remark_bounce_protocol(0, 0, 0);

  /* Safety D: Young-nursery in-place shrink always leaves a valid leaf filler header. */
  check_young_shrink_walkability();

  return 0;
}
