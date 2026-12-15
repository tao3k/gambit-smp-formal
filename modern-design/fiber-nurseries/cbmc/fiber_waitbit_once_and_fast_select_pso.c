/*
 * Stage M32 (Phase C85) CBMC PSO Memory-Model Verification Harness:
 *   S1: 4-State Waiter-Bit-in-State `fiber-once` (0=UNINIT, 1=RUNNING, 2=DONE, 3=RUNNING_WAITERS)
 *       - True concurrent PSO commit vs waiter park (zero stranded waiter, exact val visibility)
 *       - Poison-free rollback vs waiter park (zero stranded waiter, clean retry)
 *   S2: Zero-Allocation Inline Rotating Fast-Poll `fiber-select`
 *       - Exact coverage without division + fallback only when all clauses miss
 *
 * Negative mutants (must fail assertion when enabled):
 *   -DMUTANT_ONCE_COMMIT_IGNORES_WAITBIT
 *   -DMUTANT_ONCE_COMMIT_BEFORE_VAL
 *   -DMUTANT_ONCE_ROLLBACK_IGNORES_WAITBIT
 *   -DMUTANT_SELECT_SKIPS_LAST_CLAUSE
 */

#include <assert.h>
#include <stdint.h>

static inline void fence_acq(void) { __CPROVER_fence("RRfence", "RWfence"); }
static inline void fence_rel(void) { __CPROVER_fence("WWfence", "RWfence"); }
static inline void fence_seq(void) { __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence"); }

/* === S1a: Concurrent PSO commit vs waiter park === */
static int o_state = 1; /* Initializer won CAS(0 -> 1) */
static int o_val = 0;
static int o_lock = 0;
static int o_q_waiter = 0;
static int o_waiter_done = 0;
static int o_waiter_seen_val = 0;
static int s1a_t1_done = 0;
static int s1a_t2_done = 0;

static void o_spin_lock(void) {
  int got = 0;
  __CPROVER_atomic_begin();
  if (o_lock == 0) { o_lock = 1; got = 1; }
  __CPROVER_atomic_end();
  __CPROVER_assume(got == 1);
  fence_acq();
}

static void o_spin_unlock(void) {
  fence_rel();
  __CPROVER_atomic_begin();
  o_lock = 0;
  __CPROVER_atomic_end();
}

static void s1a_initializer_commit(void) {
#ifdef MUTANT_ONCE_COMMIT_BEFORE_VAL
  __CPROVER_atomic_begin();
  o_state = 2;
  __CPROVER_atomic_end();
  o_val = 42;
#else
  o_val = 42;
  fence_rel();
  int fast_ok = 0;
  __CPROVER_atomic_begin();
  if (o_state == 1) {
    o_state = 2;
    fast_ok = 1;
  }
  __CPROVER_atomic_end();
  if (!fast_ok) {
#ifndef MUTANT_ONCE_COMMIT_IGNORES_WAITBIT
    o_spin_lock();
    __CPROVER_atomic_begin();
    o_state = 2;
    __CPROVER_atomic_end();
    int had_w = o_q_waiter;
    o_q_waiter = 0;
    o_spin_unlock();
    if (had_w) {
      fence_acq();
      o_waiter_seen_val = o_val;
      fence_rel();
      o_waiter_done = 1;
    }
#else
    __CPROVER_atomic_begin();
    o_state = 2;
    __CPROVER_atomic_end();
#endif
  }
#endif
  fence_rel();
  s1a_t1_done = 1;
}

static void s1a_waiter_call(void) {
  int s;
  __CPROVER_atomic_begin();
  s = o_state;
  __CPROVER_atomic_end();
  fence_acq();
  if (s == 2) {
    o_waiter_seen_val = o_val;
    o_waiter_done = 1;
  } else {
    o_spin_lock();
    int done_now = 0;
    __CPROVER_atomic_begin();
    if (o_state == 2) {
      done_now = 1;
    } else if (o_state == 1) {
      o_state = 3;
    }
    __CPROVER_atomic_end();
    if (done_now) {
      o_spin_unlock();
      fence_acq();
      o_waiter_seen_val = o_val;
      o_waiter_done = 1;
    } else {
      o_q_waiter = 1;
      o_spin_unlock();
    }
  }
  fence_rel();
  s1a_t2_done = 1;
}

/* === S1b: Concurrent PSO poison-free rollback vs waiter park === */
static int r_state = 1;
static int r_lock = 0;
static int r_q_waiter = 0;
static int r_waiter_woken = 0;
static int s1b_t1_done = 0;
static int s1b_t2_done = 0;

static void r_spin_lock(void) {
  int got = 0;
  __CPROVER_atomic_begin();
  if (r_lock == 0) { r_lock = 1; got = 1; }
  __CPROVER_atomic_end();
  __CPROVER_assume(got == 1);
  fence_acq();
}

static void r_spin_unlock(void) {
  fence_rel();
  __CPROVER_atomic_begin();
  r_lock = 0;
  __CPROVER_atomic_end();
}

static void s1b_initializer_rollback(void) {
  int fast_ok = 0;
  __CPROVER_atomic_begin();
  if (r_state == 1) {
    r_state = 0;
    fast_ok = 1;
  }
  __CPROVER_atomic_end();
  if (!fast_ok) {
#ifndef MUTANT_ONCE_ROLLBACK_IGNORES_WAITBIT
    r_spin_lock();
    __CPROVER_atomic_begin();
    r_state = 0;
    __CPROVER_atomic_end();
    int had_w = r_q_waiter;
    r_q_waiter = 0;
    r_spin_unlock();
    if (had_w) {
      fence_rel();
      r_waiter_woken = 1;
    }
#else
    __CPROVER_atomic_begin();
    r_state = 0;
    __CPROVER_atomic_end();
#endif
  }
  fence_rel();
  s1b_t1_done = 1;
}

static void s1b_waiter_call(void) {
  r_spin_lock();
  int retry_now = 0;
  __CPROVER_atomic_begin();
  if (r_state == 0) {
    retry_now = 1;
  } else if (r_state == 1) {
    r_state = 3;
  }
  __CPROVER_atomic_end();
  if (retry_now) {
    r_spin_unlock();
    r_waiter_woken = 1;
  } else {
    r_q_waiter = 1;
    r_spin_unlock();
  }
  fence_rel();
  s1b_t2_done = 1;
}

/* === S2: Inline rotating fast-poll fiber-select (N=4 clauses, no division) === */
static void s2_check_select_poll(void) {
  int start;
  __CPROVER_assume(start >= 0 && start < 4);
  int ready[4];
  int r0, r1, r2, r3;
  ready[0] = (r0 != 0);
  ready[1] = (r1 != 0);
  ready[2] = (r2 != 0);
  ready[3] = (r3 != 0);

  int winner = -1;
  int idx = start;
#ifdef MUTANT_SELECT_SKIPS_LAST_CLAUSE
  int limit = 3; /* BUG: polls only N-1 clauses */
#else
  int limit = 4;
#endif
  for (int step = 0; step < limit; step++) {
    if (ready[idx]) {
      winner = idx;
      break;
    }
    idx = (idx == 3) ? 0 : (idx + 1);
  }

  int any_ready = ready[0] || ready[1] || ready[2] || ready[3];
  if (any_ready) {
    assert(winner >= 0 && winner < 4);
    assert(ready[winner] == 1);
  } else {
    assert(winner == -1);
  }
}

int main(void) {
  /* S1a: Wait-bit fiber-once commit vs waiter park */
  __CPROVER_ASYNC_1: s1a_initializer_commit();
  __CPROVER_ASYNC_2: s1a_waiter_call();
  __CPROVER_assume(s1a_t1_done == 1 && s1a_t2_done == 1);
  fence_acq();
  assert(o_state == 2);
  assert(o_waiter_done == 1);
  assert(o_waiter_seen_val == 42);
  assert(o_q_waiter == 0);

  /* S1b: Wait-bit fiber-once poison-free rollback vs waiter park */
  __CPROVER_ASYNC_3: s1b_initializer_rollback();
  __CPROVER_ASYNC_4: s1b_waiter_call();
  __CPROVER_assume(s1b_t1_done == 1 && s1b_t2_done == 1);
  fence_acq();
  assert(r_state == 0);
  assert(r_waiter_woken == 1);
  assert(r_q_waiter == 0);

  /* S2: Zero-division inline rotating fast-poll coverage */
  s2_check_select_poll();

  return 0;
}
