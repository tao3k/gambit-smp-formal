/*
 * CBMC PSO Concurrency Verification Harness:
 * Program P9 / Stage M57 / Phase C110:
 *   1. Reference-counted atomic admission word (rt_admit: bit 0 = CLOSED, bits 1.. = in_flight)
 *      protecting concurrent external fiber-runtime-spawn / block-on vs fiber-runtime-shutdown!
 *   2. Per-call handle independence (block-on A returns while background spawn B runs;
 *      shutdown drains all admitted tasks before stopping carriers).
 *
 * Clean run:
 *   cbmc --mm pso --unwind 6 --unwinding-assertions harness.c
 *
 * Negative mutants (all 5 MUST fail with rc=10):
 *   -DMUTANT_SPAWN_NO_ADMIT_REFCOUNT   (spawn checks closed without refcount -> enqueues after drain!)
 *   -DMUTANT_SHUTDOWN_SKIP_ADMIT_WAIT  (shutdown skips waiting for in_flight == 0 -> stops with orphan!)
 *   -DMUTANT_SHUTDOWN_SKIP_TASK_DRAIN  (shutdown skips completed == spawned drain -> carrier exits with live task!)
 *   -DMUTANT_BLOCK_ON_WAITS_GLOBAL     (block-on A waits for global quiescence -> hangs on background task B!)
 *   -DMUTANT_DOUBLE_SHUTDOWN_RACE      (2nd concurrent shutdown does not serialize -> premature free!)
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_assume(_Bool);
extern void __CPROVER_assert(_Bool, const char *);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_seq(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RWcumul");
}
static inline void fence_acq(void) {
  __CPROVER_fence("RRfence", "RWfence", "RWcumul");
}

/* rt_admit: bit 0 = CLOSED, bits 1.. = in-flight admissions */
static int rt_admit = 0;
static int ext_spawned = 0;
static int completed = 0;
static int carriers_stopped = 0;
static int resources_freed = 0;
static int shut_lock = 0;
static int shut_done = 0;

static int task_a_queued = 0;
static int task_a_done = 0;
static int task_a_rejected = 0;
static int caller_a_returned = 0;

static int task_b_queued = 0;
static int task_b_done = 0;
static int task_b_rejected = 0;

static int t_a_finished = 0;
static int t_b_finished = 0;
static int t_s1_finished = 0;
static int t_s2_finished = 0;

/* External caller A: fiber-runtime-block-on */
static void caller_a_block_on(void) {
  int admitted = 0;
#ifdef MUTANT_SPAWN_NO_ADMIT_REFCOUNT
  if ((rt_admit & 1) == 0) admitted = 1;
#else
  __CPROVER_atomic_begin();
  if ((rt_admit & 1) == 0) {
    rt_admit += 2;
    admitted = 1;
  }
  __CPROVER_atomic_end();
  fence_seq();
#endif
  if (admitted) {
    __CPROVER_atomic_begin();
    ext_spawned += 1;
    task_a_queued = 1;
    __CPROVER_atomic_end();
    fence_seq();
#ifndef MUTANT_SPAWN_NO_ADMIT_REFCOUNT
    __CPROVER_atomic_begin();
    rt_admit -= 2;
    __CPROVER_atomic_end();
    fence_seq();
#endif
    /* Carrier executes task A (must not already be stopped!) */
    __CPROVER_assert(carriers_stopped == 0, "Carrier stopped before admitted Task A ran!");
    __CPROVER_atomic_begin();
    task_a_done = 1;
    completed += 1;
    __CPROVER_atomic_end();
    fence_seq();
#ifdef MUTANT_BLOCK_ON_WAITS_GLOBAL
    /* BUG: waits for unrelated background Task B -> cannot return while B is still queued! */
    if (completed == ext_spawned) caller_a_returned = 1;
#else
    /* Per-call completion handle: returns immediately once task_a_done == 1! */
    if (task_a_done == 1) caller_a_returned = 1;
#endif
  } else {
    task_a_rejected = 1;
  }
  fence_seq();
  t_a_finished = 1;
}

/* External caller B: concurrent fiber-runtime-spawn (background task) */
static void caller_b_spawn(void) {
  int admitted = 0;
#ifdef MUTANT_SPAWN_NO_ADMIT_REFCOUNT
  if ((rt_admit & 1) == 0) admitted = 1;
#else
  __CPROVER_atomic_begin();
  if ((rt_admit & 1) == 0) {
    rt_admit += 2;
    admitted = 1;
  }
  __CPROVER_atomic_end();
  fence_seq();
#endif
  if (admitted) {
    __CPROVER_atomic_begin();
    ext_spawned += 1;
    task_b_queued = 1;
    __CPROVER_atomic_end();
    fence_seq();
#ifndef MUTANT_SPAWN_NO_ADMIT_REFCOUNT
    __CPROVER_atomic_begin();
    rt_admit -= 2;
    __CPROVER_atomic_end();
    fence_seq();
#endif
  } else {
    task_b_rejected = 1;
  }
  fence_seq();
  t_b_finished = 1;
}

static void run_shutdown(int *done_flag) {
#ifndef MUTANT_DOUBLE_SHUTDOWN_RACE
  int got = 0;
  __CPROVER_atomic_begin();
  if (shut_lock == 0) { shut_lock = 1; got = 1; }
  __CPROVER_atomic_end();
  __CPROVER_assume(got == 1);
  fence_acq();
#endif
  if (shut_done == 0) {
    /* 1. Close admission (set bit 0) */
    __CPROVER_atomic_begin();
    rt_admit |= 1;
    __CPROVER_atomic_end();
    fence_seq();

    /* 2. Wait for all in-flight admissions to finish enqueuing */
#ifndef MUTANT_SHUTDOWN_SKIP_ADMIT_WAIT
    __CPROVER_assume((rt_admit >> 1) == 0);
    fence_seq();
#endif

    /* 3. Drain all queued tasks (including background Task B!) */
    if (task_b_queued && !task_b_done) {
#ifndef MUTANT_SHUTDOWN_SKIP_TASK_DRAIN
      __CPROVER_atomic_begin();
      task_b_done = 1;
      completed += 1;
      __CPROVER_atomic_end();
      fence_seq();
#endif
    }
#ifndef MUTANT_SHUTDOWN_SKIP_TASK_DRAIN
    __CPROVER_assume(completed == ext_spawned);
    fence_seq();
#endif

    /* 4. Stop carriers & free resources exactly once */
    carriers_stopped = 1;
    resources_freed += 1;
    shut_done = 1;
    fence_seq();
  }
#ifndef MUTANT_DOUBLE_SHUTDOWN_RACE
  __CPROVER_atomic_begin();
  shut_lock = 0;
  __CPROVER_atomic_end();
#endif
  fence_seq();
  *done_flag = 1;
}

static void shutdown_caller_1(void) { run_shutdown(&t_s1_finished); }
static void shutdown_caller_2(void) { run_shutdown(&t_s2_finished); }

int main(void) {
__CPROVER_ASYNC_1:
  caller_a_block_on();
__CPROVER_ASYNC_2:
  caller_b_spawn();
__CPROVER_ASYNC_3:
  shutdown_caller_1();
__CPROVER_ASYNC_4:
  shutdown_caller_2();

  __CPROVER_assume(t_a_finished == 1 && t_b_finished == 1 &&
                   t_s1_finished == 1 && t_s2_finished == 1);
  fence_seq();

  /* 1. Zero orphaned tasks on stop: every queued task completed */
  __CPROVER_assert(!task_a_queued || task_a_done == 1, "Admitted Task A orphaned on shutdown!");
  __CPROVER_assert(!task_b_queued || task_b_done == 1, "Admitted Task B orphaned on shutdown!");
  __CPROVER_assert(completed == ext_spawned, "Task completion mismatch on shutdown!");

  /* 2. Per-call block-on independence: if Task A ran, caller A returned cleanly */
  __CPROVER_assert(!task_a_done || caller_a_returned == 1, "block-on A stalled on unrelated background task B!");

  /* 3. Concurrent shutdown serialization: resources freed exactly once */
  __CPROVER_assert(resources_freed == 1 && carriers_stopped == 1, "Shutdown double-free or incomplete stop!");
  return 0;
}
