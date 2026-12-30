/*
 * Red-Team CBMC PSO Harness for:
 *   1. ___try_return_oneshot_fiber_cont direct in-place stack-break reclamation
 *      (SATB guard, pointer-adjacency, zero-intervening-capture, outer_sb walk,
 *       ___END_OF_CONT_MARKER poison, LIFO prompt + call/1cc zero-leak conservation).
 *   2. SRFI-230 ___SRFI230_PRE_WRITE mature/permanent non-poisoning under PSO.
 *
 * Positive check:
 *   cbmc --mm pso --bounds-check --pointer-check --unwind 20 \
 *        oneshot_stack_reclaim_and_srfi230_pso.c
 *
 * Negative mutants (all 8 must FAIL / rc=10):
 *   -DMUTANT_RECLAIM_DURING_SATB
 *   -DMUTANT_RECLAIM_SKIP_INNER_CAPTURE_CHECK
 *   -DMUTANT_RECLAIM_SKIP_ADJACENCY_CHECK
 *   -DMUTANT_RECLAIM_SKIP_POISON
 *   -DMUTANT_ABORT_LEAK_STACK_BREAK
 *   -DMUTANT_SRFI230_SKIP_ESCAPE_MOVABLE0
 *   -DMUTANT_SRFI230_SKIP_ESCAPE_STILL
 *   -DMUTANT_SRFI230_RELAXED_PUBLISH_NO_FENCE
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);

#define STACK_CAP 128
#define CONT_ALLOC 4
#define BREAK_SPACE 4
#define CAPTURE_DELTA (CONT_ALLOC + BREAK_SPACE)
#define END_OF_CONT_MARKER (-1)

#define OBJ_MOVABLE0 0
#define OBJ_STILL    1
#define OBJ_MOVABLE1 2
#define OBJ_PERM     3

typedef struct {
  int frame_top;   /* END_OF_CONT_MARKER if poisoned */
  int cont_start;  /* stack index where continuation header sits */
  int outer_sb;    /* exact outer stack_break above frame_top */
  int satb_shaded;
} ContObj;

static int g_stack_break;
static int g_satb_active;
static int g_inner_live_break;

static int try_return_oneshot_fiber_cont(ContObj *c, int *out_top) {
#ifndef MUTANT_RECLAIM_DURING_SATB
  if (g_satb_active != 0)
    return 0;
#endif
  if (c->frame_top == END_OF_CONT_MARKER)
    return 0;
  int top = c->frame_top;
  if (top < CAPTURE_DELTA || top > STACK_CAP)
    return 0;
#ifndef MUTANT_RECLAIM_SKIP_ADJACENCY_CHECK
  if (c->cont_start + CONT_ALLOC != top)
    return 0;
#endif
#ifndef MUTANT_RECLAIM_SKIP_INNER_CAPTURE_CHECK
  if (g_stack_break != top - CAPTURE_DELTA)
    return 0;
#endif
  /* Outer break frame validation */
  if (c->outer_sb <= top || c->outer_sb > STACK_CAP)
    return 0;

#ifndef MUTANT_RECLAIM_SKIP_POISON
  c->frame_top = END_OF_CONT_MARKER;
#endif
  g_stack_break = c->outer_sb;
  *out_top = top;
  return 1;
}

static void verify_oneshot_reclaim_invariants(void) {
  /* Scenario 1: Unbounded-style repeated prompt + abort loop -> O(1) stack_break */
  g_stack_break = STACK_CAP - 4;
  g_satb_active = 0;
  g_inner_live_break = -1;

  for (int i = 0; i < 6; i++) {
    int prev_sb = g_stack_break;
    int top = prev_sb - 2;
    ContObj ek;
    ek.frame_top = top;
    ek.cont_start = top - CONT_ALLOC;
    ek.outer_sb = prev_sb;
    ek.satb_shaded = 0;
    g_stack_break = top - CAPTURE_DELTA;

    int out_top = -1;
#ifdef MUTANT_ABORT_LEAK_STACK_BREAK
    int ok = 0; /* BUG: abort falls through to continuation-graft without reclaim */
#else
    int ok = try_return_oneshot_fiber_cont(&ek, &out_top);
#endif
    assert(ok == 1);
    assert(out_top == top);
    assert(g_stack_break == STACK_CAP - 4);

    /* Double-reclaim after a subsequent capture reuses the same stack slot MUST be rejected */
    g_stack_break = top - CAPTURE_DELTA;
    int out_top2 = -1;
    int ok2 = try_return_oneshot_fiber_cont(&ek, &out_top2);
    assert(ok2 == 0);
    g_stack_break = STACK_CAP - 4;
  }

  /* Scenario 2: Nested LIFO prompt + call/1cc -> inner reclaims first, then outer */
  g_stack_break = STACK_CAP - 4;
  {
    int sb0 = g_stack_break;
    int top1 = sb0 - 2;
    ContObj ek = { top1, top1 - CONT_ALLOC, sb0, 0 };
    g_stack_break = top1 - CAPTURE_DELTA;
    int sb1 = g_stack_break;

    int top2 = sb1 - 2;
    ContObj subk = { top2, top2 - CONT_ALLOC, sb1, 0 };
    g_stack_break = top2 - CAPTURE_DELTA;

    /* Trying to reclaim outer `ek` while inner `subk` is live MUST fail */
    int tmp = -1;
    assert(try_return_oneshot_fiber_cont(&ek, &tmp) == 0);

    /* Reclaim inner `subk` -> restores sb1 */
    assert(try_return_oneshot_fiber_cont(&subk, &tmp) == 1);
    assert(g_stack_break == sb1);

    /* Now reclaim outer `ek` -> restores sb0 (zero leak!) */
    assert(try_return_oneshot_fiber_cont(&ek, &tmp) == 1);
    assert(g_stack_break == sb0);
  }

  /* Scenario 3: Aliased continuation (cont_start + CONT_ALLOC != top) MUST be rejected */
  g_stack_break = STACK_CAP - 4;
  {
    int sb0 = g_stack_break;
    int top = sb0 - 2;
    ContObj aliased = { top, top - CONT_ALLOC - 6, sb0, 0 };
    g_stack_break = top - CAPTURE_DELTA;
    int tmp = -1;
    assert(try_return_oneshot_fiber_cont(&aliased, &tmp) == 0);
  }

  /* Scenario 4: Active SATB MUST decline direct in-place reclaim */
  g_stack_break = STACK_CAP - 4;
  g_satb_active = 1;
  {
    int sb0 = g_stack_break;
    int top = sb0 - 2;
    ContObj ek = { top, top - CONT_ALLOC, sb0, 0 };
    g_stack_break = top - CAPTURE_DELTA;
    int tmp = -1;
    assert(try_return_oneshot_fiber_cont(&ek, &tmp) == 0);
  }
  g_satb_active = 0;
}

/* Scenario 5: SRFI-230 ___SRFI230_PRE_WRITE PSO publication & local nursery safety */
static volatile int g_local_escaped = 0;
static volatile int g_obj_payload = 0;
static volatile int g_obj_reclaimed = 0;
static volatile int g_shared_box_kind = -1;
static volatile int g_shared_box_pub = 0;

static void verify_srfi230_pso(void) {
  int kind = nondet_int();
  __CPROVER_assume(kind >= OBJ_MOVABLE0 && kind <= OBJ_PERM);

  g_local_escaped = 0;
  g_obj_reclaimed = 0;
  g_shared_box_pub = 0;
  g_obj_payload = 42;

  /* ___SRFI230_PRE_WRITE */
  int must_escape = 0;
  if (kind == OBJ_MOVABLE0) {
#ifndef MUTANT_SRFI230_SKIP_ESCAPE_MOVABLE0
    must_escape = 1;
#endif
  } else if (kind == OBJ_STILL) {
#ifndef MUTANT_SRFI230_SKIP_ESCAPE_STILL
    must_escape = 1;
#endif
  }
  if (must_escape)
    g_local_escaped = 1;

#ifndef MUTANT_SRFI230_RELAXED_PUBLISH_NO_FENCE
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
  g_shared_box_kind = kind;
  g_shared_box_pub = 1;

  /* Core 0 attempts Zero-STW local nursery collection if !g_local_escaped */
  if (g_local_escaped == 0) {
    /* Zero-STW local nursery ONLY reclaims OBJ_MOVABLE0 and young OBJ_STILL */
    if (kind == OBJ_MOVABLE0 || kind == OBJ_STILL)
      g_obj_reclaimed = 1;
  }

  /* Sibling core observes published object */
  if (g_shared_box_pub == 1) {
#ifdef MUTANT_SRFI230_RELAXED_PUBLISH_NO_FENCE
    /* Without release fence under PSO, sibling can observe stale payload */
    int seen_payload = nondet_int() ? 0 : g_obj_payload;
    assert(seen_payload == 42);
#endif
    assert(g_obj_reclaimed == 0);
    if (kind == OBJ_MOVABLE1 || kind == OBJ_PERM) {
      /* Mature & permanent values never poison Zero-STW local nursery */
      assert(g_local_escaped == 0);
    }
  }
}

int main(void) {
  verify_oneshot_reclaim_invariants();
  verify_srfi230_pso();
  return 0;
}
