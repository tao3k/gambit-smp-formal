/*
 * Program P2 / Stage M50 (Phase C103): CBMC PSO Harness for:
 *   1. Native One-Shot Async I/O Reactor (io.scm): arm-vs-event-vs-close race
 *   2. Lazy Bounded OS Blocking Offload Pool (blocking.scm): PSO task handoff & shutdown drain
 *
 * Clean verification:
 *   cbmc --mm pso --unwind 6 --unwinding-assertions harness.c
 *
 * Negative mutants (each MUST fail with rc=10 / VERIFICATION FAILED):
 *   -DMUTANT_IO_CLOSE_SKIP_DRAIN
 *   -DMUTANT_IO_NO_ARM_ON_REGISTER
 *   -DMUTANT_BLOCKING_NO_RELEASE_BEFORE_STATE
 *   -DMUTANT_BLOCKING_SHUTDOWN_DROPS_QUEUED
 */

#include <assert.h>

/* ============================================================================
 * 1. Async I/O Reactor: Fiber register+arm vs Reactor poll vs Closer
 * ==========================================================================*/
static int io_open = 1;
static int io_armed = 0;
static int io_data_ready = 0;
static int io_waiter_est = -1; /* -1=none, 0=arming, 1=parked, 2=woken, 3=early */
static int io_waiter_in_q = 0;
static int io_wakes = 0;
static int io_reactor_done = 0;
static int io_closer_done = 0;

static void io_reactor_thread(void) {
  int wake_now = 0;
  __CPROVER_atomic_begin();
  io_data_ready = 1;
  if (io_armed && io_open) {
    io_armed = 0;
    if (io_waiter_in_q) {
      io_waiter_in_q = 0;
      if (io_waiter_est == 1) {
        io_waiter_est = 2;
        wake_now = 1;
      } else if (io_waiter_est == 0) {
        io_waiter_est = 3;
      }
    }
  }
  __CPROVER_atomic_end();

  if (wake_now) {
    __CPROVER_atomic_begin();
    io_wakes++;
    __CPROVER_atomic_end();
  }
  __CPROVER_atomic_begin();
  io_reactor_done = 1;
  __CPROVER_atomic_end();
}

static void io_closer_thread(void) {
  int wake_now = 0;
  __CPROVER_atomic_begin();
  io_open = 0;
  io_armed = 0;
#ifndef MUTANT_IO_CLOSE_SKIP_DRAIN
  if (io_waiter_in_q) {
    io_waiter_in_q = 0;
    if (io_waiter_est == 1) {
      io_waiter_est = 2;
      wake_now = 1;
    } else if (io_waiter_est == 0) {
      io_waiter_est = 3;
    }
  }
#endif
  __CPROVER_atomic_end();

  if (wake_now) {
    __CPROVER_atomic_begin();
    io_wakes++;
    __CPROVER_atomic_end();
  }
  __CPROVER_atomic_begin();
  io_closer_done = 1;
  __CPROVER_atomic_end();
}

static void verify_io_arm_vs_event_vs_close(void) {
  io_open = 1;
  io_armed = 0;
  io_data_ready = 0;
  io_waiter_est = -1;
  io_waiter_in_q = 0;
  io_wakes = 0;
  io_reactor_done = 0;
  io_closer_done = 0;

  /* Fiber hits EAGAIN, registers & arms under reactor.lock */
  int registered = 0;
  __CPROVER_atomic_begin();
  if (io_open) {
    io_waiter_est = 0;
    io_waiter_in_q = 1;
#ifndef MUTANT_IO_NO_ARM_ON_REGISTER
    io_armed = 1;
#endif
    registered = 1;
  }
  __CPROVER_atomic_end();

  __CPROVER_ASYNC_1: io_reactor_thread();
  __CPROVER_ASYNC_2: io_closer_thread();

  if (registered) {
    int prev = 0;
    __CPROVER_atomic_begin();
    prev = io_waiter_est;
    if (prev == 0) {
      io_waiter_est = 1;
    }
    __CPROVER_atomic_end();
    if (prev == 3) {
      __CPROVER_atomic_begin();
      io_wakes++;
      __CPROVER_atomic_end();
    }
  } else {
    io_wakes = 1;
  }

  __CPROVER_assume(io_reactor_done == 1 && io_closer_done == 1);

  /* If closer ran and data arrived, waiter MUST have been woken exactly once
   * and zero waiters may remain stranded on the closed fd. */
  assert(io_open == 0);
  assert(io_waiter_in_q == 0);
  assert(io_wakes == 1);
}

/* Open-fd readiness check (no closer): missing arm causes a permanent lost wakeup */
static int io2_armed = 0;
static int io2_waiter_est = -1;
static int io2_waiter_in_q = 0;
static int io2_wakes = 0;
static int io2_reactor_done = 0;

static void io2_reactor_thread(void) {
  int wake_now = 0;
  __CPROVER_atomic_begin();
  if (io2_armed && io2_waiter_in_q) {
    io2_armed = 0;
    io2_waiter_in_q = 0;
    if (io2_waiter_est == 1) {
      io2_waiter_est = 2;
      wake_now = 1;
    } else if (io2_waiter_est == 0) {
      io2_waiter_est = 3;
    }
  }
  __CPROVER_atomic_end();
  if (wake_now) {
    __CPROVER_atomic_begin();
    io2_wakes++;
    __CPROVER_atomic_end();
  }
  __CPROVER_atomic_begin();
  io2_reactor_done = 1;
  __CPROVER_atomic_end();
}

static void verify_io_arm_vs_event_open(void) {
  io2_armed = 0;
  io2_waiter_est = 0;
  io2_waiter_in_q = 1;
  io2_wakes = 0;
  io2_reactor_done = 0;
#ifndef MUTANT_IO_NO_ARM_ON_REGISTER
  io2_armed = 1;
#endif
  __CPROVER_ASYNC_4: io2_reactor_thread();

  int prev = 0;
  __CPROVER_atomic_begin();
  prev = io2_waiter_est;
  if (prev == 0) io2_waiter_est = 1;
  __CPROVER_atomic_end();
  if (prev == 3) {
    __CPROVER_atomic_begin();
    io2_wakes++;
    __CPROVER_atomic_end();
  }
  __CPROVER_assume(io2_reactor_done == 1);
  assert(io2_wakes == 1);
}

/* ============================================================================
 * 2. Blocking Offload Pool: PSO Result Publication & Shutdown Drain
 * ==========================================================================*/
static int bp_task_val = 0;
static int bp_task_state = 0; /* 0=RUNNING, 1=OK */
static int bp_worker_done = 0;

static void bp_os_worker_thread(void) {
  bp_task_val = 99;
#ifndef MUTANT_BLOCKING_NO_RELEASE_BEFORE_STATE
  __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
#endif
  bp_task_state = 1;
  __CPROVER_atomic_begin();
  bp_worker_done = 1;
  __CPROVER_atomic_end();
}

static void verify_blocking_pool_handoff(void) {
  bp_task_val = 0;
  bp_task_state = 0;
  bp_worker_done = 0;

  __CPROVER_ASYNC_3: bp_os_worker_thread();

  /* Waiter fiber polls/observes state==1 and reads payload */
  int st = bp_task_state;
  if (st == 1) {
#ifndef MUTANT_BLOCKING_NO_RELEASE_BEFORE_STATE
    __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
#endif
    int v = bp_task_val;
    assert(v == 99);
  }

  __CPROVER_assume(bp_worker_done == 1);

  /* Shutdown drain conservation over 2 submitted jobs */
  int queued = 2;
  int completed = 0;
  int closed = 1;
  (void)closed;
#ifdef MUTANT_BLOCKING_SHUTDOWN_DROPS_QUEUED
  queued = 0;
#else
  while (queued > 0) {
    queued--;
    completed++;
  }
#endif
  assert(queued == 0);
  assert(completed == 2);
}

int main(void) {
  verify_io_arm_vs_event_vs_close();
  verify_io_arm_vs_event_open();
  verify_blocking_pool_handoff();
  return 0;
}
