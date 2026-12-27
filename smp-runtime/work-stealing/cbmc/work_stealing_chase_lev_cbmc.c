/*
 * CBMC --mm pso weak-memory verification harness for lock-free work-stealing
 * Chase-Lev deque, two-level radix directory publication, and local-to-mature
 * SATB black-allocation publication.
 */

#include <assert.h>

#ifndef MUTANT_CHASE_LEV_DROP_PUSH_RELEASE
#define MUTANT_CHASE_LEV_DROP_PUSH_RELEASE 0
#endif

#ifndef MUTANT_CHASE_LEV_DROP_TAKE_FENCE
#define MUTANT_CHASE_LEV_DROP_TAKE_FENCE 0
#endif

#ifndef MUTANT_CHASE_LEV_DROP_STEAL_FENCE
#define MUTANT_CHASE_LEV_DROP_STEAL_FENCE 0
#endif

#ifndef MUTANT_RADIX_DROP_PUBLISH_FENCE
#define MUTANT_RADIX_DROP_PUBLISH_FENCE 0
#endif

#ifndef MUTANT_LOCAL_PROMOTE_UNMARKED_SATB
#define MUTANT_LOCAL_PROMOTE_UNMARKED_SATB 0
#endif

static void full_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static void release_fence(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static void acquire_fence(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

/* Contract 1A: Chase-Lev push() -> steal() Store-Release Publication */
static int cl1_buf = 0;
static int cl1_bottom = 0;
static int cl1_w_done = 0;
static int cl1_r_done = 0;

static void cl1_push_owner(void) {
  cl1_buf = 42;
#if !MUTANT_CHASE_LEV_DROP_PUSH_RELEASE
  release_fence();
#endif
  cl1_bottom = 1;
  full_fence();
  cl1_w_done = 1;
}

static void cl1_steal_thief(void) {
  if (cl1_bottom > 0) {
    acquire_fence();
    int v = cl1_buf;
    assert(v == 42);
  }
  full_fence();
  cl1_r_done = 1;
}

/* Contract 1B: Chase-Lev 2-Element Take vs 2 Concurrent Thieves (3-Thread) */
static int cl2_top = 0;
static int cl2_bottom = 2;
static int cl2_buf[2] = {11, 22};
static int owner_val = 0;
static int thief_val1 = 0;
static int thief_val2 = 0;
static int cl2_owner_done = 0;
static int cl2_thief_a_done = 0;
static int cl2_thief_b_done = 0;

static int cas_cl2_top_relaxed(int expected, int desired) {
  int ok = 0;
  __CPROVER_atomic_begin();
  if (cl2_top == expected) {
    cl2_top = desired;
    ok = 1;
  }
  __CPROVER_atomic_end();
  return ok;
}

static void cl2_owner_take(void) {
  int nb = cl2_bottom - 1;
  cl2_bottom = nb;
#if !MUTANT_CHASE_LEV_DROP_TAKE_FENCE
  full_fence();
#endif
  int t = cl2_top;
  int x = 0;
  if (t <= nb) {
    x = cl2_buf[nb];
    if (t == nb) {
      full_fence();
      if (!cas_cl2_top_relaxed(t, t + 1)) {
        x = 0;
      }
      full_fence();
      cl2_bottom = nb + 1;
    }
  } else {
    cl2_bottom = nb + 1;
  }
  owner_val = x;
  full_fence();
  cl2_owner_done = 1;
}

static int cl2_steal_once(void) {
#if !MUTANT_CHASE_LEV_DROP_STEAL_FENCE
  int t = cl2_top;
  full_fence();
  int b = cl2_bottom;
#else
  int b = cl2_bottom;
  int t = cl2_top;
#endif
  if (t < b) {
    int cand = cl2_buf[t];
    if (cas_cl2_top_relaxed(t, t + 1)) {
      return cand;
    }
  }
  return 0;
}

static void cl2_thief_a(void) {
  thief_val1 = cl2_steal_once();
  full_fence();
  cl2_thief_a_done = 1;
}

static void cl2_thief_b(void) {
  thief_val2 = cl2_steal_once();
  full_fence();
  cl2_thief_b_done = 1;
}

/* Contract 2: Two-Level Radix Directory L1->L2 Publication under PSO */
static int radix_l2_slot = 0;
static int radix_l1_ptr = 0;
static int r_w_done = 0;
static int r_r_done = 0;

static void radix_writer(void) {
  radix_l2_slot = 777;
#if !MUTANT_RADIX_DROP_PUBLISH_FENCE
  release_fence();
#endif
  radix_l1_ptr = 1;
  full_fence();
  r_w_done = 1;
}

static void radix_reader(void) {
  if (radix_l1_ptr == 1) {
    acquire_fence();
    assert(radix_l2_slot == 777);
  }
  full_fence();
  r_r_done = 1;
}

/* Contract 3: Local->Mature SATB Black-Allocation Publication */
static int satb_mature_payload = 0;
static int satb_mature_black = 0;
static int satb_global_pub = 0;
static int s_w_done = 0;
static int s_r_done = 0;

static void local_promoter(void) {
  satb_mature_payload = 99;
#if !MUTANT_LOCAL_PROMOTE_UNMARKED_SATB
  satb_mature_black = 1;
  release_fence();
#endif
  satb_global_pub = 1;
  full_fence();
  s_w_done = 1;
}

static void satb_observer(void) {
  if (satb_global_pub == 1) {
    acquire_fence();
    assert(satb_mature_black == 1);
    assert(satb_mature_payload == 99);
  }
  full_fence();
  s_r_done = 1;
}

int main(void) {
  __CPROVER_ASYNC_1: cl1_push_owner();
  __CPROVER_ASYNC_2: cl1_steal_thief();
  __CPROVER_ASYNC_3: cl2_owner_take();
  __CPROVER_ASYNC_4: cl2_thief_a();
  __CPROVER_ASYNC_5: cl2_thief_b();
  __CPROVER_ASYNC_6: radix_writer();
  __CPROVER_ASYNC_7: radix_reader();
  __CPROVER_ASYNC_8: local_promoter();
  __CPROVER_ASYNC_9: satb_observer();

  __CPROVER_assume(cl1_w_done && cl1_r_done &&
                   cl2_owner_done && cl2_thief_a_done && cl2_thief_b_done &&
                   r_w_done && r_r_done &&
                   s_w_done && s_r_done);
  full_fence();

  int got22 = (owner_val == 22 ? 1 : 0) +
              (thief_val1 == 22 ? 1 : 0) +
              (thief_val2 == 22 ? 1 : 0);
  assert(got22 == 1);
  int got11 = (owner_val == 11 ? 1 : 0) +
              (thief_val1 == 11 ? 1 : 0) +
              (thief_val2 == 11 ? 1 : 0);
  assert(got11 <= 1);
  return 0;
}
