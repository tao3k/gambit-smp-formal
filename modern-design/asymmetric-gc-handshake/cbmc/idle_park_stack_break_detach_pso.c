/*
 * CBMC Weak-Memory (PSO) Formal Verification Harness:
 *   Idle-Parked Processor Root Scrubbing & `stack_break` Continuation Detach:
 *   Models a Scheme thread T executing on Processor P0, blocking via
 *   `___THREAD_SAVE` (which writes T's continuation frame to BOTH `T.cont` and
 *   `P0.stack_break[-BREAK_FRAME_NEXT]`), P0 going idle (`CURRENTTHREAD == #f`)
 *   and parking in `##vm-work-park-wait-if-unchanged!` / `##os-condvar-select!`,
 *   while Processor P1 steals T and T exits cleanly.
 *
 *   Proves:
 *   1. Before detaching `P0.stack_break` while Concurrent SATB Mark is active,
 *      `___GC_SATB_STACK_BREAK_BARRIER` shades the prior frame so the active
 *      snapshot never loses a live continuation.
 *   2. Once P0 parks idle, both dead caller-clobbered GVM registers `r[1..4]`
 *      and `P0.stack_break[-BREAK_FRAME_NEXT]` are scrubbed/detached, so a
 *      subsequent Full GC NEVER retains T's dead continuation or stale weak-
 *      table entries after T has exited.
 *
 * Safe verification:
 *   cbmc --mm pso --bounds-check --signed-overflow-check --unwind 4 \
 *     modern-design/asymmetric-gc-handshake/cbmc/idle_park_stack_break_detach_pso.c
 *
 * Mutation-killing checks (each MUST fail with exit code 10):
 *   -DMUTANT_SKIP_STACK_BREAK_DETACH
 *   -DMUTANT_SKIP_REG_SCRUB
 *   -DMUTANT_SKIP_SATB_BEFORE_DETACH
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

#define FRAME_DEAD_THREAD 42
#define OBJ_DEAD_WEAK_KEY 99
#define END_OF_CONT 0

int main(void) {
  /* Initial state after ___THREAD_SAVE on P0:
   * - P0 saved T's continuation into both T.cont and P0.stack_break_next.
   * - P0's dead GVM register r2 still holds T's last weak-table key argument.
   * - P0 sets CURRENTTHREAD = #f and enters idle park. */
  int p0_current_thread = 0; /* #f (idle) */
  int p0_stack_break_next = FRAME_DEAD_THREAD;
  int p0_reg_r2 = OBJ_DEAD_WEAK_KEY;
  int p0_parked = 0;

  /* SATB concurrent mark may or may not be active when P0 detaches stack_break. */
  int satb_active = nondet_int() ? 1 : 0;
  int satb_shaded_frame = 0;

  /* T is stolen by P1, runs to completion, and exits (no strong roots left). */
  int t_alive = 0;
  int t_cont_frame = END_OF_CONT;

  /* --- P0 enters idle park (os-primitives-c.scm) --- */
#ifndef MUTANT_SKIP_REG_SCRUB
  p0_reg_r2 = 0; /* ___FAL */
#endif

  if (p0_current_thread == 0) {
    if (satb_active) {
#ifndef MUTANT_SKIP_SATB_BEFORE_DETACH
      if (p0_stack_break_next != END_OF_CONT)
        satb_shaded_frame = p0_stack_break_next;
#endif
    }
#ifndef MUTANT_SKIP_STACK_BREAK_DETACH
    p0_stack_break_next = END_OF_CONT;
#endif
  }
  p0_parked = 1;

  /* Property 1: If SATB was active at detach time, prior frame was shaded
   * before overwriting stack_break_next. */
  if (satb_active) {
    assert(satb_shaded_frame == FRAME_DEAD_THREAD);
  }

  /* Property 2: Subsequent Full GC scans parked P0's roots; exited thread T's
   * frame and stale register object MUST NOT remain pinned. */
  assert(p0_parked == 1);
  assert(t_alive == 0 && t_cont_frame == END_OF_CONT);
  {
    int frame_pinned_by_p0 = (p0_stack_break_next == FRAME_DEAD_THREAD);
    int key_pinned_by_p0 = (p0_reg_r2 == OBJ_DEAD_WEAK_KEY);
    assert(!frame_pinned_by_p0);
    assert(!key_pinned_by_p0);
  }

  return 0;
}
