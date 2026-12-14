/*
 * CBMC PSO Weak-Memory Verification Model (Program P21):
 *   Sharded Multi-Driver Cooperative OS I/O Reactor (2 shards under PSO)
 *   Verifies:
 *     1. External task publish + SEQ_CST wake_io_driver_once across shards (no lost wake under PSO)
 *     2. Shutdown wake-all wakes EVERY sleeping shard (no stranded driver under PSO)
 *     3. Zero-UAF teardown: io_num_shards=0 (SEQ_CST) BEFORE closing shard FDs
 *     4. Per-FD Dekker on sharded kqueue/epoll (r_gen snapshot BEFORE read + SEQ_CST recheck)
 *
 * Negative Mutants (all 6 must be caught by CBMC with exit code 10):
 *   MUTANT_1: External task wake only checks shard 0 and skips shard 1 (lost wake on shard 1!)
 *   MUTANT_2: Shard park drops seq_cst fence between driver_sleeping=1 and work check (PSO lost wake!)
 *   MUTANT_3: Shutdown wake-all stops after waking shard 0, stranding shard 1!
 *   MUTANT_4: Teardown closes shard FD before clearing io_num_shards=0 (use-after-close!)
 *   MUTANT_5: Sharded FD read snapshots r_gen AFTER EAGAIN instead of BEFORE (lost edge!)
 *   MUTANT_6: Shard driver drops seq_cst fence between has_waiter=1 and r_gen load (PSO lost edge!)
 */

#include <assert.h>
#include <stdbool.h>

extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_assume(bool);

static void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

/* ---- 1. Sharded External Wakeup Dekker under PSO (shard 1 sleeps while shard 0 is busy) ---- */
static int g_ext_work = 0;
static int g_s0_sleep = 0; /* shard 0 busy/not sleeping */
static int g_s1_sleep = 0; /* shard 1 entering sleep */
static int g_s1_saw_work = 0;
static int g_waker_woke_s1 = 0;
static int g_s1_done = 0;

static void shard1_driver_park(void) {
  g_s1_sleep = 1;
#ifndef MUTANT_2
  fence_seq_cst();
#endif
  g_s1_saw_work = g_ext_work;
  fence_seq_cst();
  g_s1_done = 1;
}

/* ---- 2. Sharded Per-FD Dekker under PSO ---- */
static int g_fd_ready = 0;
static int g_fd_rgen = 0;
static int g_fd_has_waiter = 0;
static int g_shard_saw_waiter = 0;
static int g_fiber_saw_edge = 0;
static int g_shard_done = 0;

static void shard_poller(void) {
  g_fd_ready = 1;
  fence_seq_cst();
  g_fd_rgen = 1;
  fence_seq_cst();
  g_shard_saw_waiter = g_fd_has_waiter;
  fence_seq_cst();
  g_shard_done = 1;
}

int main(void) {
  /* Verify 1: External work publish + multi-shard wake_io_driver_once under PSO */
__CPROVER_ASYNC_1:
  shard1_driver_park();
  g_ext_work = 1;
  fence_seq_cst();
  if (g_s0_sleep == 1) {
    g_s0_sleep = 2;
  }
#ifndef MUTANT_1
  else if (g_s1_sleep == 1) {
    g_s1_sleep = 2;
    g_waker_woke_s1 = 1;
  }
#endif
  __CPROVER_assume(g_s1_done == 1);
  assert(g_s1_saw_work == 1 || g_waker_woke_s1 == 1);

  /* Verify 2: Shutdown wake-all wakes EVERY sleeping shard */
  int slp[2] = {1, 1};
  int limit = 2;
#ifdef MUTANT_3
  limit = 1; /* bug: only wakes shard 0 */
#endif
  for (int i = 0; i < limit; i++) {
    if (slp[i] == 1) slp[i] = 2;
  }
  assert(slp[0] == 2 && slp[1] == 2);

  /* Verify 3: Teardown clears io_num_shards=0 BEFORE closing shard FDs */
  int io_num_shards = 2;
  int fd_closed = 0;
  int uaf_detected = 0;
#ifdef MUTANT_4
  fd_closed = 1;
  if (io_num_shards > 0 && fd_closed) uaf_detected = 1;
  io_num_shards = 0;
#else
  io_num_shards = 0;
  fence_seq_cst();
  fd_closed = 1;
  if (io_num_shards > 0 && fd_closed) uaf_detected = 1;
#endif
  assert(uaf_detected == 0);

  /* Verify 4: Sharded Per-FD Dekker under PSO */
  int seen_gen = 0;
__CPROVER_ASYNC_2:
  shard_poller();
#ifndef MUTANT_5
  seen_gen = g_fd_rgen;
  fence_seq_cst();
#endif
  int got = g_fd_ready;
#ifdef MUTANT_5
  seen_gen = g_fd_rgen;
#endif
  if (!got) {
    g_fd_has_waiter = 1;
#ifndef MUTANT_6
    fence_seq_cst();
#endif
    if (g_fd_rgen != seen_gen) {
      g_fiber_saw_edge = 1;
    }
  } else {
    g_fiber_saw_edge = 1;
  }
  __CPROVER_assume(g_shard_done == 1);
  assert(g_fiber_saw_edge == 1 || g_shard_saw_waiter == 1);

  return 0;
}
