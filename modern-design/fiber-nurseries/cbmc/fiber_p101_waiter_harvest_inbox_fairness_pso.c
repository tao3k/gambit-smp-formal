/*
 * Program P101 (Stage M149 / Phase C202):
 * CBMC 6.11 --mm pso Weak-Memory C Verification Harness
 *
 * Verifies under PSO (Partial Store Order):
 *   1. Single-visit 2-pass waiter-first `fiber_io_reactor_poll_nowait` (`tried` bitmask)
 *      never double-polls any shard, prioritizes ready waiting shards in Pass 0,
 *      and preserves zero-waiter edge pre-harvesting in Pass 1.
 *   2. Concurrent Dekker publication (`waiters_count++` SEQ_CST + `has_waiter = 1`)
 *      vs concurrent `%io-c-driver-free?` waiter-gated tick discovery under PSO.
 *   3. Concurrent peer `fiber_inbox_try_push` (Release `inbox_count++`) vs owner
 *      `%sched-switch-next!` (`streak == 8`, relaxed `inbox_count > 0` check + acquire pop).
 *   4. `fiber_io_spawn_wake_elastic` Cluster-0 containment (`armed < 48`) and
 *      high-fanout widening (`armed >= 48`).
 *
 * Build & Run:
 *   Blue:        cbmc --mm pso --unwind 10 fiber_p101_waiter_harvest_inbox_fairness_pso.c
 *   Red M1..M8:  cbmc -DRED_M<k> --mm pso --unwind 10 fiber_p101_waiter_harvest_inbox_fairness_pso.c
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
extern void __CPROVER_fence(const char *, ...);

#define FULL_FENCE() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")
#define MAX_LIFO_STREAK 8
#define HIGH_FANOUT_FDS 48
#define NUM_SHARDS 4

/* =========================================================================
 * Part 1: Single-Visit 2-Pass Waiter-First `fiber_io_reactor_poll_nowait`
 * ========================================================================= */
static int g_armed[NUM_SHARDS];
static int g_waiters[NUM_SHARDS];
static int g_ready[NUM_SHARDS];
static int g_visits[NUM_SHARDS];

static int poll_nowait_model(int wid, int scan_all, int *picked_shard_out) {
  int ns = NUM_SHARDS;
  int home = wid % ns;
  int lim = scan_all ? ns : 1;
  uint32_t tried = 0u;
  *picked_shard_out = -1;

#ifdef RED_M3
  /* Red M3: drop Pass 1 completely -> misses ready zero-waiter shards! */
  int max_pass = 1;
#else
  int max_pass = 2;
#endif

  for (int pass = (scan_all && ns > 1) ? 0 : 1; pass < max_pass; pass++) {
    for (int k = 0; k < (pass == 0 ? ns : lim); k++) {
      int si = (home + k) % ns;
      uint32_t sbit = (1u << (unsigned int)si);
      if (pass == 0) {
        if (g_waiters[si] <= 0) continue;
#ifndef RED_M1
        tried |= sbit;
#endif
      } else {
#ifndef RED_M1
        if ((tried & sbit) != 0u) continue;
#endif
      }
      if (g_armed[si] <= 0) continue;
      g_visits[si]++;
      if (g_ready[si] > 0) {
        *picked_shard_out = si;
        return g_ready[si];
      }
    }
  }
  return 0;
}

static void verify_single_visit_and_priority(void) {
  /* Scenario A: All shards empty, shards 1 and 3 have waiters -> <= 1 visit each */
  for (int i = 0; i < NUM_SHARDS; i++) {
    g_armed[i] = 4; g_waiters[i] = (i == 1 || i == 3) ? 1 : 0;
    g_ready[i] = 0; g_visits[i] = 0;
  }
  int picked = -1;
  int n = poll_nowait_model(0, 1, &picked);
  assert(n == 0 && picked == -1);
  for (int i = 0; i < NUM_SHARDS; i++) {
    assert(g_visits[i] <= 1); /* Killed by RED_M1 */
  }

  /* Scenario B: Shard 0 (home, 0 waiters) ready AND Shard 2 (1 waiter) ready -> Shard 2 wins */
  for (int i = 0; i < NUM_SHARDS; i++) {
    g_armed[i] = 4; g_waiters[i] = (i == 2) ? 1 : 0;
    g_ready[i] = (i == 0 || i == 2) ? 1 : 0; g_visits[i] = 0;
  }
  n = poll_nowait_model(0, 1, &picked);
  assert(n == 1 && picked == 2);

  /* Scenario C: Only Shard 0 (0 waiters, armed) has pending edge -> Pass 1 pre-harvests it */
  for (int i = 0; i < NUM_SHARDS; i++) {
    g_armed[i] = 4; g_waiters[i] = 0;
    g_ready[i] = (i == 0) ? 1 : 0; g_visits[i] = 0;
  }
  n = poll_nowait_model(0, 1, &picked);
  assert(n == 1 && picked == 0); /* Killed by RED_M3 */
}

/* =========================================================================
 * Part 2: Concurrent PSO Dekker (`waiters_count++` vs `%io-c-driver-free?`)
 * ========================================================================= */
static volatile int g_sh_waiters = 0;
static volatile int g_sh_gen = 0;
static volatile int g_parker_parked = 0;
static volatile int g_poller_saw_waiter = 0;
static volatile int g_t1_done = 0;
static volatile int g_t2_done = 0;

static void verify_pso_dekker_waiter_gate(void) {
  g_sh_waiters = 0;
  g_sh_gen = 0;
  g_parker_parked = 0;
  g_poller_saw_waiter = 0;
  g_t1_done = 0;
  g_t2_done = 0;

  /* Thread 1: Fiber parks via `fiber_io_st_publish_waiter_and_gen` */
  __CPROVER_ASYNC_0: {
    int seen_gen = 0;
#ifdef RED_M4
    /* Red M4: Broken park fails to increment waiters_count */
    int g = g_sh_gen;
#elif defined(RED_M5)
    /* Red M5: Missing SEQ_CST fence between waiters_count++ and gen read under PSO! */
    g_sh_waiters = 1;
    int g = g_sh_gen;
#else
    g_sh_waiters = 1;
    FULL_FENCE();
    int g = g_sh_gen;
#endif
    if (g == seen_gen) {
      g_parker_parked = 1;
    }
    FULL_FENCE();
    g_t1_done = 1;
  }

  /* Thread 2: Kernel delivers edge (gen++) & tick poller checks `%io-c-driver-free?` */
  __CPROVER_ASYNC_1: {
    g_sh_gen = 1;
#ifndef RED_M5
    FULL_FENCE();
#endif
    if (g_sh_waiters > 0) {
      g_poller_saw_waiter = 1;
    }
    FULL_FENCE();
    g_t2_done = 1;
  }

  __CPROVER_assume(g_t1_done == 1 && g_t2_done == 1);
  /* Lost-wakeup impossibility: cannot both park AND miss waiter discovery! */
  assert(!(g_parker_parked == 1 && g_poller_saw_waiter == 0));
}

/* =========================================================================
 * Part 3: Concurrent PSO Inbox Push vs `%sched-switch-next!` LIFO Fairness
 * ========================================================================= */
static volatile int g_inbox_slot = 0;
static volatile int g_inbox_count = 0;
static volatile int g_owner_dequeued_val = 0;
static volatile int g_owner_starved = 0;
static volatile int g_p1_done = 0;
static volatile int g_p2_done = 0;

static void verify_pso_inbox_fairness(void) {
  g_inbox_slot = 0;
  g_inbox_count = 0;
  g_owner_dequeued_val = 0;
  g_owner_starved = 0;
  g_p1_done = 0;
  g_p2_done = 0;

  /* Peer thread: `fiber_inbox_try_push` publishes payload then Release-stores inbox_count */
  __CPROVER_ASYNC_2: {
    g_inbox_slot = 42;
#ifndef RED_M6
    FULL_FENCE(); /* Release store fence before publishing inbox_count */
#endif
    g_inbox_count = 1;
    FULL_FENCE();
    g_p1_done = 1;
  }

  /* Owner thread: at `streak == 8` with `dq_empty == 1` and `lifo` refilling */
  __CPROVER_ASYNC_3: {
    __CPROVER_assume(g_inbox_count == 1);
    int streak = MAX_LIFO_STREAK;
    int dq_empty = 1;
#ifdef RED_M2
    /* Red M2: pre-P101 ignores inbox when dq_empty == 1 -> starves inbox! */
    int take_lifo = (streak < MAX_LIFO_STREAK) || dq_empty;
#else
    int has_inbox = (g_inbox_count > 0);
    int take_lifo = (streak < MAX_LIFO_STREAK) || (dq_empty && !has_inbox);
#endif
    if (take_lifo) {
      g_owner_starved = 1;
    } else {
#ifndef RED_M6
      FULL_FENCE(); /* Acquire load fence in `fiber_inbox_try_pop` */
#endif
      g_owner_dequeued_val = g_inbox_slot;
    }
    FULL_FENCE();
    g_p2_done = 1;
  }

  __CPROVER_assume(g_p1_done == 1 && g_p2_done == 1);
  assert(g_owner_starved == 0);        /* Killed by RED_M2 */
  assert(g_owner_dequeued_val == 42);  /* Killed by RED_M6 under PSO */
}

/* =========================================================================
 * Part 4: `fiber_io_spawn_wake_elastic` High-Fanout Widening & C0 Containment
 * ========================================================================= */
static int spawn_wake_elastic_c(int eff_pc, int qlen, int active_p, int armed, int is_bulk) {
  int want = (qlen > 16) ? 16 : qlen;
  int half_p = (eff_pc > 1) ? ((eff_pc + 1) >> 1) : 1;
#ifdef RED_M7
  int thresh = 24; /* Red M7: breaks C0 containment on 24/32-FD RPC/UDP/pipe */
#elif defined(RED_M8)
  int thresh = 1000000; /* Red M8: never widens high-fanout 64-FD accept ramp */
#else
  int thresh = HIGH_FANOUT_FDS;
#endif
  if (qlen < 16 && !is_bulk && armed < thresh) {
    int need = half_p - active_p;
    if (need <= 0) return 0;
    if (want > need) want = need;
  }
  return want;
}

static void verify_spawn_elastic(void) {
  /* 24-FD (UDP/pipe) and 32-FD (20k/50k RPC) stay strictly inside C0 when active_p == 4 */
  assert(spawn_wake_elastic_c(8, 1, 4, 24, 0) == 0); /* Killed by RED_M7 */
  assert(spawn_wake_elastic_c(8, 1, 4, 32, 0) == 0); /* Killed by RED_M7 */
  /* 48-FD / 64-FD (100k RPC, unix_echo, tcp_echo) widens immediately on accept ramp */
  assert(spawn_wake_elastic_c(8, 1, 4, 48, 0) == 1); /* Killed by RED_M8 */
  assert(spawn_wake_elastic_c(8, 1, 4, 64, 0) == 1); /* Killed by RED_M8 */
}

int main(void) {
  verify_single_visit_and_priority();
  verify_pso_dekker_waiter_gate();
  verify_pso_inbox_fairness();
  verify_spawn_elastic();
  return 0;
}
