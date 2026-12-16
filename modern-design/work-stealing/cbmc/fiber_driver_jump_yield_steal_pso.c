/*
 * protocol (runtime / runtime) Bounded Weak-Memory Model (CBMC 6.11 PSO)
 * 1-to-1 with:
 * - io/reactor.scm + scheduler.scm: Zero-hop C-inline driver direct oneshot jump
 * - spawn.scm: Deferred-pop single-barrier yield pool swap (incl. thief + self-pop)
 * - deque.scm: Split dual-loop card-coalesced batch steal with single RELEASE tail
 * - semaphore.scm: Default count==1 try-acquire / release CAS
 *
 * Verify clean:
 * cbmc --mm pso --unwind 8 fiber_driver_jump_yield_steal_pso.c
 * Verify all 8 mutants fail:
 * for m in 1 2 3 4 5 6 7 8; do cbmc --mm pso --unwind 8 -DP65_MUTANT=$m...; done
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);
extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

/* =========================================================================
 * Harness 1: Zero-Hop Driver Wakeup Direct Oneshot Jump (io/reactor.scm)
 * ========================================================================= */
static void test_driver_direct_jump(void) {
  int woken = nondet_int();
  __CPROVER_assume(woken >= 1 && woken <= 4);
  int slow_n = nondet_int() ? 1 : 0;
  int timer_active = nondet_int() ? 1 : 0;
  int caller0_done = nondet_int() ? 1 : 0;
  int direct_tc = nondet_int() ? 1 : 0;
  int oneshot_ok = nondet_int() ? 1 : 0;
  int uncov = nondet_int();
  __CPROVER_assume(uncov >= 0 && uncov <= 2);

  int fast_elig = (slow_n == 0 && !timer_active);
  int dq_pushed = woken - 1;
  int woke_io = 0;

#if MUTANT == 1
  /* Bug: forget to wake uncovered/surplus sleepers before direct jump */
  woke_io = 0;
#else
  if (woken > 1 || uncov > 0) woke_io = 1;
#endif

  int jumped = 0;
  int lifo_present = 0;
  int lifo_writes = 0;

#if MUTANT == 2
  /* Bug: skip caller0_done guard before direct jump */
  if (fast_elig && !direct_tc && oneshot_ok) {
    jumped = 1;
  } else {
    lifo_present = 1;
    lifo_writes = 1;
  }
#elif MUTANT == 3
  /* Bug: drop direct_fk on oneshot decline instead of saving to ctx.lifo */
  if (fast_elig && !caller0_done && !direct_tc) {
    if (oneshot_ok) jumped = 1;
  } else {
    lifo_present = 1;
    lifo_writes = 1;
  }
#else
  if (fast_elig && !caller0_done && !direct_tc && oneshot_ok) {
    jumped = 1;
  } else {
    lifo_present = 1;
    lifo_writes = 1;
  }
#endif

  assert(jumped + lifo_present + dq_pushed == woken);
  if (jumped) {
    assert(slow_n == 0);
    assert(!timer_active);
    assert(!caller0_done);
    assert(!direct_tc);
    assert(lifo_writes == 0);
    if (woken > 1 || uncov > 0) assert(woke_io == 1);
  }
}

/* =========================================================================
 * Harness 2: Deferred-Pop Yield Pool Swap (spawn.scm) incl. Self-Pop
 * ========================================================================= */
static void test_yield_deferred_pool_swap(void) {
  int pool_head = 1; /* parked_fk = 1, pool_nxt = 2 */
  int saved_plen = 2;
  int pool_len = 2;
  int dq_has_parked = 1;
  int thief_stole_other = nondet_int() ? 1 : 0;
  int dq_has_other = !thief_stole_other;
  int fallback_tick = nondet_int() ? 1 : 0;
  int next_nursery = nondet_int() ? 1 : 0;
  int oneshot_ok = nondet_int() ? 1 : 0;

  if (fallback_tick) {
#if MUTANT == 4
    /* Bug: forget to commit deferred pop on tick/global fallback */
#else
    pool_head = 2;
    pool_len = saved_plen - 1;
#endif
    assert(!(dq_has_parked && pool_head == 1));
    assert(pool_head == 2 && pool_len == 1);
    return;
  }

  int picked = dq_has_other ? 3 : 1; /* 1 = self-popped parked_fk */
  if (picked == 1) dq_has_parked = 0;
  else dq_has_other = 0;

  int recycled = next_nursery;
  if (recycled) {
    pool_head = picked;
    pool_len = saved_plen;
  } else {
    pool_head = 2;
    pool_len = saved_plen - 1;
  }

  if (!oneshot_ok) {
    if (recycled) {
#if MUTANT == 5
      /* Bug: rollback restores old parked_fk(1) instead of pool_nxt(2) */
      pool_head = 1;
      pool_len = saved_plen;
#else
      pool_head = 2;
      pool_len = saved_plen - 1;
#endif
    }
  }

  assert(!(dq_has_parked && pool_head == 1));
  if (oneshot_ok && next_nursery) {
    assert(pool_head == picked && pool_len == saved_plen);
  } else {
    assert(pool_head == 2 && pool_len == saved_plen - 1);
  }
}

/* =========================================================================
 * Harness 3: Split Dual-Loop Batch Steal under PSO (deque.scm)
 * ========================================================================= */
static volatile int g_lbuf1, g_lbuf2;
static volatile int g_lnbuf1, g_lnbuf2;
static volatile int g_ltail;

static void test_dual_loop_steal_pso(void) {
  g_lbuf1 = 0; g_lbuf2 = 0;
  g_lnbuf1 = 0; g_lnbuf2 = 0;
  g_ltail = 1;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  __CPROVER_ASYNC_1: {
    int t = g_ltail;
    __CPROVER_fence("RRfence", "RWfence"); /* ACQUIRE load of ltail */
    if (t >= 3) {
      int t1 = g_lbuf1;
      int n1 = g_lnbuf1;
      int t2 = g_lbuf2;
      int n2 = g_lnbuf2;
      assert(t1 == 101 && n1 == 201);
      assert(t2 == 102 && n2 == 202);
    }
  }

  /* Loop A: contiguous lbuf stores */
  g_lbuf1 = 101;
  g_lbuf2 = 102;
#if MUTANT == 6
  /* Bug: publish ltail BEFORE Loop B finishes lnbuf stores */
  __CPROVER_fence("WWfence", "RWfence");
  g_ltail = 3;
  g_lnbuf1 = 201;
  g_lnbuf2 = 202;
#elif MUTANT == 7
  /* Bug: RELAXED ltail store under PSO allows store reordering past ltail */
  g_lnbuf1 = 201;
  g_lnbuf2 = 202;
  g_ltail = 3;
#else
  /* Loop B: contiguous lnbuf stores, then single RELEASE ltail publish */
  g_lnbuf1 = 201;
  g_lnbuf2 = 202;
  __CPROVER_fence("WWfence", "RWfence");
  g_ltail = 3;
#endif
}

/* =========================================================================
 * Harness 4: Default count==1 Semaphore Fast Path under PSO (semaphore.scm)
 * ========================================================================= */
static volatile int g_sem_word;
static volatile int g_sem_data;

static void test_sem_fast1_pso(void) {
  g_sem_word = 0;
  g_sem_data = 0;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  __CPROVER_ASYNC_1: {
    int cur = g_sem_word;
    if ((cur & 3) == 0 && cur >= 4) {
      int ok = 0;
      __CPROVER_atomic_begin();
      if (g_sem_word == cur) { g_sem_word = cur - 4; ok = 1; }
      __CPROVER_atomic_end();
      __CPROVER_fence("RRfence", "RWfence"); /* ACQUIRE CAS */
      if (ok) {
        int d = g_sem_data;
        assert(d == 42);
      }
    }
  }

  g_sem_data = 42;
  int cur = g_sem_word;
  if ((cur & 3) == 0) {
#if MUTANT == 8
    /* Bug: RELAXED release CAS under PSO allows g_sem_data store to reorder */
    __CPROVER_atomic_begin();
    if (g_sem_word == cur) { g_sem_word = cur + 4; }
    __CPROVER_atomic_end();
#else
    __CPROVER_fence("WWfence", "RWfence"); /* RELEASE CAS */
    __CPROVER_atomic_begin();
    if (g_sem_word == cur) { g_sem_word = cur + 4; }
    __CPROVER_atomic_end();
#endif
  }
}

int main(void) {
  test_driver_direct_jump();
  test_yield_deferred_pool_swap();
  test_dual_loop_steal_pso();
  test_sem_fast1_pso();
  return 0;
}
