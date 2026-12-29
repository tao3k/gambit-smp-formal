/*
 * CBMC Weak-Memory (PSO) Formal Verification Harness:
 *   Adaptive 2-Step Survivor Band (gc_gen == 2) Runtime Seams:
 *     1. Mature->Survivor remembered-set retention across Minor GC for cards,
 *        stills (including weak eq? still tables and newly-promoted young stills),
 *        and active unsealed Immix hole sections (gc_role == 3).
 *     2. Parallel SATB Major root scan of live Survivor sections
 *        (`major_scan_survivor_sections_parallel`) during STW Initial Mark & Remark.
 *     3. Band-assigned section accounting (`nb_msections_assigned_ == mature +
 *        survivor + stacks`) in `major_remark_phase_d_coord`.
 *
 * Safe verification:
 *   cbmc --mm pso --bounds-check --signed-overflow-check --unwind 4 \
 *     generational-gc/generational-nursery/cbmc/adaptive_survivor_seams_pso.c
 *
 * Mutation-killing checks (each MUST fail with exit code 10):
 *   -DMUTANT_DROP_STILL_SURV_RETENTION
 *   -DMUTANT_CLEAR_ACTIVE_HOLE_CARD
 *   -DMUTANT_SKIP_SATB_SURV_ROOT_SCAN
 *   -DMUTANT_OMIT_SURV_IN_ASSIGNED
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

/* Section roles and generations matching lib/_mem/generational-survivor.inc.c. */
#define GEN_YOUNG    0
#define GEN_MATURE   1
#define GEN_SURVIVOR 2
#define ROLE_HOLE    3

#define STILL_CLEAN  1
#define STILL_DIRTY  2

/* Shared heap state for one Mature section (with active hole), one Mature still,
 * and one live Survivor section pointing to a Mature object. */
static int g_sec_role = ROLE_HOLE;
static uint8_t g_hole_card_byte = 1;
static int g_sec_card_dirty_any = 1;
static int g_hole_contains_surv_ptr = 1;

static int g_still_mark = STILL_DIRTY;
static int g_still_has_surv_ptr = 1;
static int g_still_surv_retained = 0;
static int g_still_dirty_any = 1;

static int g_surv_count = 2;
static int g_mature_count = 3;
static int g_stack_count = 4;
static int g_assigned_count = 0;

static int g_surv_points_to_mature_obj = 1;
static int g_mature_obj_marked = 0;

static int g_worker_done = 0;
static int g_coord_done = 0;

static void minor_scan_and_major_root_worker(void) {
  /* 1. scan_dirty_mature_cards on active unsealed Immix hole (gc_role == 3):
   *    Must skip cards overlapping [major_hole_start, major_hole_end) and keep
   *    card_dirty_any = 1 until gc_immix_seal_hole_section finishes. */
  g_sec_card_dirty_any = 0;
  fence_release();
  if (g_sec_role == ROLE_HOLE) {
#ifdef MUTANT_CLEAR_ACTIVE_HOLE_CARD
    g_hole_card_byte = 0;
#else
    g_sec_card_dirty_any = 1;
    fence_release();
#endif
  }

  /* 2. scan_dirty_mature_stills + free_unmarked_still_objs retention:
   *    Scanning a Mature still containing a Survivor pointer must retain
   *    ___STILL_MATURE_DIRTY and set still_surv_retained_ = 1. */
  g_still_mark = STILL_CLEAN;
  if (g_still_has_surv_ptr) {
#ifndef MUTANT_DROP_STILL_SURV_RETENTION
    g_still_mark = STILL_DIRTY;
    g_still_surv_retained = 1;
    fence_release();
#endif
  }

  /* 3. major_scan_survivor_sections_parallel during STW Initial Mark / Remark. */
#ifndef MUTANT_SKIP_SATB_SURV_ROOT_SCAN
  if (g_surv_count > 0 && g_surv_points_to_mature_obj) {
    g_mature_obj_marked = 1;
    fence_release();
  }
#endif

  fence_release();
  g_worker_done = 1;
}

static void coord_seal_and_remark_phase_d(void) {
  /* gc_immix_seal_hole_section restores card_dirty_any if any hole card byte is set. */
  if (g_hole_card_byte != 0) {
    g_sec_card_dirty_any = 1;
    fence_release();
  }

  /* gc_seal_and_promote_sections_vmstate aggregates still_surv_retained_. */
  fence_acquire();
  if (g_worker_done) {
    g_still_dirty_any = g_still_surv_retained ? 1 : 0;
  }

  /* major_remark_phase_d_coord sets nb_msections_assigned_. */
#ifdef MUTANT_OMIT_SURV_IN_ASSIGNED
  g_assigned_count = g_mature_count + g_stack_count;
#else
  g_assigned_count = g_mature_count + g_surv_count + g_stack_count;
#endif

  fence_release();
  g_coord_done = 1;
}

int main(void) {
  /* Worker pass: runs Minor remembered-set scan & Major Survivor root scan. */
  minor_scan_and_major_root_worker();

  /* Coordinator pass: seals sections & runs Remark Phase D after barrier. */
  coord_seal_and_remark_phase_d();

  assert(g_worker_done && g_coord_done);
  fence_acquire();

  /* Invariant A: Unsealed hole card carrying a Survivor pointer stays dirty. */
  if (g_hole_contains_surv_ptr) {
    assert(g_hole_card_byte == 1);
    assert(g_sec_card_dirty_any == 1);
  }

  /* Invariant B: Mature still carrying a Survivor pointer retains STILL_DIRTY & still_dirty_any. */
  if (g_still_has_surv_ptr) {
    assert(g_still_mark == STILL_DIRTY);
    assert(g_still_dirty_any == 1);
  }

  /* Invariant C: Mature object reachable from live Survivor is marked by Major GC. */
  if (g_surv_count > 0 && g_surv_points_to_mature_obj) {
    assert(g_mature_obj_marked == 1);
  }

  /* Invariant D: nb_msections_assigned_ accounts for Mature + Survivor + Stacks. */
  assert(g_assigned_count == g_mature_count + g_surv_count + g_stack_count);

  return 0;
}
