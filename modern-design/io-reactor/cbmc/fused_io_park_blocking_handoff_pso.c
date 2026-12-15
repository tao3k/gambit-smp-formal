/*
 * fused_io_park_blocking_handoff_pso.c
 *
 * CBMC PSO Weak-Memory Harness for Fused Edge-Triggered I/O Park & Blocking-Pool Handoff:
 *   1. Fused C edge-triggered I/O park (`%io-park-edge-and-pop-c!`) and fast
 *      event dispatch (`%io-dispatch-fast-c!`) under explicit PSO store buffers
 *      with 2-variable Dekker (`has_waiter` seq_cst vs monotonic `r_gen` seq_cst),
 *      concurrent `kevent` harvest, and stripe-locked `close(fd)`.
 *   2. Zero-spin blocking-pool carrier handoff without `%parker-evict-for-blocking!`
 *      (verifying that waking `car-cv` + `__ulock_wake` on job completion never
 *      loses a carrier wakeup even when carriers sleep in `__ulock_wait` across
 *      blocking-pool submission) + exact-demand worker wakeup.
 *
 * Targeted bug-injection mutants (MUST all fail with rc=10):
 *   -DMUTANT=1 : Omit seq_cst flush of has_waiter before reading r_gen in fused park
 *   -DMUTANT=2 : Omit seq_cst bump of r_gen before reading has_waiter in kevent harvest
 *   -DMUTANT=3 : Fast dispatch fails to clear slot[6] (r_fast) before releasing lock
 *   -DMUTANT=4 : close(fd) skips draining r_fast
 *   -DMUTANT=5 : Blocking completion wakes car_cv ONLY and forgets parker (__ulock_wake)
 *   -DMUTANT=6 : Blocking submit skips exact-demand worker wake when idle > 0
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern _Bool nondet_bool(void);

typedef struct {
  int mem;
  int buf;
  bool dirty;
} pso_var_t;

static inline void pso_init(pso_var_t *v, int val) {
  v->mem = val; v->buf = val; v->dirty = false;
}
static inline void pso_store_rlx(pso_var_t *v, int val) {
  v->buf = val; v->dirty = true;
}
static inline void pso_flush(pso_var_t *v) {
  if (v->dirty) { v->mem = v->buf; v->dirty = false; }
}
static inline void pso_maybe_flush(pso_var_t *v) {
  if (v->dirty && nondet_bool()) { v->mem = v->buf; v->dirty = false; }
}
static inline int pso_load_remote(const pso_var_t *v) {
  return v->mem;
}

/*---------------------------------------------------------------------------
 * Scenario 1: Fused C Edge-Triggered I/O Park & Fast Dispatch under PSO
 *---------------------------------------------------------------------------*/
static void test_fused_io_park_dekker_pso(void) {
  pso_var_t r_gen, has_waiter;
  pso_init(&r_gen, 0);
  pso_init(&has_waiter, 0);

  int stripe_lock = 0;
  int slot_r_fast = 0;
  int fd_closed = 0;

  int seen_gen = 0;
  int park_step = 0;
  int harv_step = 0;
  int close_done = 0;

  bool fiber_parked = false;
  bool fiber_retried = false;
  int wake_count = 0;

  for (int tick = 0; tick < 6; tick++) {
    pso_maybe_flush(&r_gen);
    pso_maybe_flush(&has_waiter);

    int act = nondet_int();
    if (act == 0 && park_step < 2) {
      if (park_step == 0 && stripe_lock == 0) {
        stripe_lock = 1;
        if (fd_closed) {
          stripe_lock = 0;
          fiber_retried = true;
          park_step = 2;
        } else {
          pso_store_rlx(&has_waiter, 1);
#if MUTANT != 1
          pso_flush(&has_waiter);
#endif
          park_step = 1;
        }
      } else if (park_step == 1 && stripe_lock == 1) {
        int cg = pso_load_remote(&r_gen);
        if (cg != seen_gen) {
          pso_store_rlx(&has_waiter, 0);
          pso_flush(&has_waiter);
          fiber_retried = true;
        } else {
          slot_r_fast = 1;
          fiber_parked = true;
        }
        stripe_lock = 0;
        park_step = 2;
      }
    } else if (act == 1 && harv_step < 2) {
      if (harv_step == 0) {
        pso_store_rlx(&r_gen, 1);
#if MUTANT != 2
        pso_flush(&r_gen);
#endif
        harv_step = 1;
      } else if (harv_step == 1 && stripe_lock == 0) {
        if (pso_load_remote(&has_waiter) != 0) {
          stripe_lock = 2;
          if (slot_r_fast != 0) {
#if MUTANT != 3
            slot_r_fast = 0;
#endif
            pso_store_rlx(&has_waiter, 0);
            pso_flush(&has_waiter);
            wake_count++;
          }
          stripe_lock = 0;
        }
        harv_step = 2;
      }
    } else if (act == 2 && !close_done && stripe_lock == 0) {
      stripe_lock = 3;
      fd_closed = 1;
      pso_store_rlx(&has_waiter, 0);
      pso_flush(&has_waiter);
#if MUTANT != 4
      if (slot_r_fast != 0) {
        slot_r_fast = 0;
        wake_count++;
      }
#endif
      stripe_lock = 0;
      close_done = 1;
    }
  }

  pso_flush(&r_gen);
  pso_flush(&has_waiter);

  assert(wake_count <= 1);
  if (fiber_parked && !fiber_retried && harv_step == 2) {
    assert(wake_count == 1);
  }
  if (fiber_parked && !fiber_retried && close_done) {
    assert(wake_count == 1);
  }
}

/*---------------------------------------------------------------------------
 * Scenario 2: Blocking-Pool No-Evict-Sleeping-Parker & Exact-Demand Wake PSO
 *---------------------------------------------------------------------------*/
static void test_blocking_handoff_no_evict_pso(void) {
  pso_var_t bp_pending, bp_idle, global_pending, ulock_waiters;
  pso_init(&bp_pending, 0);
  pso_init(&bp_idle, 1);
  pso_init(&global_pending, 0);
  pso_init(&ulock_waiters, 1);

  int worker_awake = 0;
  int parker_seq = 0;
  int seen_parker_seq = 0;
  int job_submitted = 0;
  int job_completed = 0;

  for (int step = 0; step < 5; step++) {
    pso_maybe_flush(&bp_pending);
    pso_maybe_flush(&bp_idle);
    pso_maybe_flush(&global_pending);
    pso_maybe_flush(&ulock_waiters);

    int act = nondet_int();
    if (act == 0 && !job_submitted) {
      pso_store_rlx(&bp_pending, 1);
      pso_flush(&bp_pending);
#if MUTANT != 6
      if (pso_load_remote(&bp_idle) > 0) {
        pso_store_rlx(&bp_idle, 0);
        pso_flush(&bp_idle);
        worker_awake = 1;
      }
#endif
      job_submitted = 1;
    } else if (act == 1 && job_submitted && worker_awake && !job_completed) {
      pso_store_rlx(&global_pending, 1);
      pso_flush(&global_pending);
      pso_store_rlx(&bp_pending, 0);
      pso_flush(&bp_pending);
#if MUTANT != 5
      if (pso_load_remote(&ulock_waiters) > 0) {
        parker_seq++;
        pso_store_rlx(&ulock_waiters, 0);
        pso_flush(&ulock_waiters);
      }
#endif
      job_completed = 1;
    }
  }

  pso_flush(&bp_pending);
  pso_flush(&bp_idle);
  pso_flush(&global_pending);
  pso_flush(&ulock_waiters);

  if (job_submitted) {
    assert(worker_awake == 1);
  }
  if (job_completed) {
    assert(parker_seq > seen_parker_seq);
  }
}

int main(void) {
  if (nondet_bool()) {
    test_fused_io_park_dekker_pso();
  } else {
    test_blocking_handoff_no_evict_pso();
  }
  return 0;
}
