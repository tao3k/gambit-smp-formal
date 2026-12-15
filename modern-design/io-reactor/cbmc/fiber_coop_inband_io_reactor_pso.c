/*
 * CBMC PSO Concurrency Verification Harness:
 * Program P7 — Tokio-Style Single-Lease Cooperative I/O Driver (0 Background Pthreads),
 * 3-State driver_sleeping (0/1/2) CAS Dekker Wakeup, 64-Stripe FD-Lock Readiness Epochs,
 * and Direct r-fast + Overflow Waiter Slots.
 *
 * Clean run:
 *   cbmc --mm pso --unwind 6 --unwinding-assertions harness.c
 *
 * Negative mutants (all 5 MUST fail with rc=10):
 *   -DMUTANT_DUAL_DROP_EVENT           (poller consumes kernel edge without draining stripe)
 *   -DMUTANT_STRIPE_SKIP_GEN_CHECK     (reader parks in r_fast without checking r_gen != seen_gen)
 *   -DMUTANT_RFAST_OVERWRITE_WAITER    (2nd reader overwrites r_fast instead of using r_list overflow)
 *   -DMUTANT_DRAIN_SKIP_RFAST          (stripe drain clears r_list but forgets to wake r_fast)
 *   -DMUTANT_WAKE_SKIP_IO_DRIVER       (producer skips driver_sleeping CAS 1->2 wake pipe -> lost wakeup)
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

static inline void fence_rel(void) {
  __CPROVER_fence("WWfence", "RWfence", "WWcumul", "RWcumul");
}

/* Shared single-lease driver & striped FD slot state */
static int stripe_lock = 0;
static int driver_locked = 0;
static int driver_sleeping = 0; /* 0 = awake, 1 = sleeping in kevent, 2 = wake byte sent */
static int driver_parked_in_kevent = 0;
static int wake_pipe = 0;
static int work_pending = 0;

static int readable = 0;
static int kernel_edge = 0;
static int r_gen = 0;
static int r_fast = 0;          /* 0 = empty, 1 = reader A, 2 = reader B */
static int r_list = 0;          /* 0 = empty, 1 = reader A, 2 = reader B */

static int woken_a = 0;
static int woken_b = 0;
static int retried_a = 0;
static int retried_b = 0;

static int peer_done = 0;
static int driver_done = 0;
static int inband_done = 0;
static int reader_a_done = 0;
static int reader_b_done = 0;

static void spin_lock(int *lk) {
  int got = 0;
  __CPROVER_atomic_begin();
  if (*lk == 0) {
    *lk = 1;
    got = 1;
  }
  __CPROVER_atomic_end();
  __CPROVER_assume(got == 1);
  fence_acq();
}

static void spin_unlock(int *lk) {
  fence_rel();
  __CPROVER_atomic_begin();
  *lk = 0;
  __CPROVER_atomic_end();
}

static void drain_stripe_fd(void) {
  spin_lock(&stripe_lock);
  r_gen = r_gen + 1;
#ifndef MUTANT_DRAIN_SKIP_RFAST
  if (r_fast == 1) { woken_a = 1; r_fast = 0; }
  else if (r_fast == 2) { woken_b = 1; r_fast = 0; }
#endif
  if (r_list == 1) { woken_a = 1; r_list = 0; }
  else if (r_list == 2) { woken_b = 1; r_list = 0; }
  spin_unlock(&stripe_lock);
}

static void wake_io_driver_once(void) {
#ifndef MUTANT_WAKE_SKIP_IO_DRIVER
  int won = 0;
  fence_seq();
  __CPROVER_atomic_begin();
  if (driver_sleeping == 1) {
    driver_sleeping = 2;
    won = 1;
  }
  __CPROVER_atomic_end();
  if (won) {
    __CPROVER_atomic_begin();
    wake_pipe = 1;
    __CPROVER_atomic_end();
    fence_seq();
  }
#endif
}

/* Peer writes socket data (posting kernel_edge) AND enqueues a non-I/O task (Dekker wake) */
static void peer_and_work_producer(void) {
  readable = 1;
  fence_seq();
  __CPROVER_atomic_begin();
  kernel_edge = 1;
  __CPROVER_atomic_end();
  fence_seq();

  /* Publish non-I/O task (e.g., timer/blocking completion) and wake single-lease driver */
  work_pending = 1;
  fence_seq();
  wake_io_driver_once();
  fence_seq();
  peer_done = 1;
}

/* Single-lease blocking driver carrier (%io-park-and-poll-driver! Dekker park) */
static void blocking_driver_carrier(void) {
  int got = 0;
  __CPROVER_atomic_begin();
  if (driver_locked == 0) {
    driver_locked = 1;
    driver_sleeping = 1;
    got = 1;
  }
  __CPROVER_atomic_end();
  fence_seq();

  if (got) {
    /* Dekker re-check after publishing driver_sleeping = 1 */
    if (work_pending) {
      fence_rel();
      __CPROVER_atomic_begin();
      driver_sleeping = 0;
      driver_locked = 0;
      __CPROVER_atomic_end();
    } else {
      /* Enters blocking kevent wait; stays parked until woken by wake_pipe or kernel_edge */
      driver_parked_in_kevent = 1;
    }
  }
  fence_seq();
  driver_done = 1;
}

/* Cooperative in-band carrier poller: trylock non-blocking kevent(0) */
static void carrier_inband_poller(void) {
  int got_poll = 0;
  __CPROVER_atomic_begin();
  if (driver_locked == 0) {
    driver_locked = 1;
    got_poll = 1;
  }
  __CPROVER_atomic_end();
  if (got_poll) {
    int claimed = 0;
    __CPROVER_atomic_begin();
    if (kernel_edge == 1) {
      kernel_edge = 0;
      claimed = 1;
    }
    __CPROVER_atomic_end();
    fence_rel();
    __CPROVER_atomic_begin();
    driver_locked = 0;
    __CPROVER_atomic_end();
    if (claimed) {
#ifndef MUTANT_DUAL_DROP_EVENT
      drain_stripe_fd();
#endif
    }
  }
  fence_seq();
  inband_done = 1;
}

static void reader_fiber_a(void) {
  int seen = r_gen;
  fence_acq();
  int r = readable;
  if (r) {
    retried_a = 1;
  } else {
    spin_lock(&stripe_lock);
#ifndef MUTANT_STRIPE_SKIP_GEN_CHECK
    if (r_gen != seen) {
      retried_a = 1;
    } else
#endif
    {
#ifdef MUTANT_RFAST_OVERWRITE_WAITER
      r_fast = 1;
#else
      if (r_fast == 0) {
        r_fast = 1;
      } else {
        r_list = 1;
      }
#endif
    }
    spin_unlock(&stripe_lock);
  }
  fence_seq();
  reader_a_done = 1;
}

static void reader_fiber_b(void) {
  int seen = r_gen;
  fence_acq();
  int r = readable;
  if (r) {
    retried_b = 1;
  } else {
    spin_lock(&stripe_lock);
#ifndef MUTANT_STRIPE_SKIP_GEN_CHECK
    if (r_gen != seen) {
      retried_b = 1;
    } else
#endif
    {
#ifdef MUTANT_RFAST_OVERWRITE_WAITER
      r_fast = 2;
#else
      if (r_fast == 0) {
        r_fast = 2;
      } else {
        r_list = 2;
      }
#endif
    }
    spin_unlock(&stripe_lock);
  }
  fence_seq();
  reader_b_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  peer_and_work_producer();

__CPROVER_ASYNC_2:
  reader_fiber_a();

__CPROVER_ASYNC_3:
  reader_fiber_b();

__CPROVER_ASYNC_4:
  blocking_driver_carrier();

__CPROVER_ASYNC_5:
  carrier_inband_poller();

  __CPROVER_assume(peer_done == 1 && driver_done == 1 &&
                   reader_a_done == 1 && reader_b_done == 1 && inband_done == 1);
  fence_seq();

  /* 1. Single-lease driver Dekker safety: if parked in kevent after work_pending=1, wake_pipe MUST be set */
  __CPROVER_assert(!driver_parked_in_kevent || wake_pipe == 1,
                   "Single-lease driver missed work_pending wakeup (lost wakeup)");

  /* Complete driver wake & drain if parked */
  if (driver_parked_in_kevent) {
    int claimed_edge = 0;
    __CPROVER_atomic_begin();
    if (kernel_edge == 1) {
      kernel_edge = 0;
      claimed_edge = 1;
    }
    wake_pipe = 0;
    driver_sleeping = 0;
    driver_locked = 0;
    __CPROVER_atomic_end();
    if (claimed_edge) {
#ifndef MUTANT_DUAL_DROP_EVENT
      drain_stripe_fd();
#endif
    }
  }

  /* Final cooperative sweep after all arrivals */
  carrier_inband_poller();
  fence_seq();

  /* 2. Both reader A and reader B MUST have made progress (zero lost wakeups, zero overwrite) */
  __CPROVER_assert(woken_a == 1 || retried_a == 1, "Reader A lost wakeup under single-lease striped reactor");
  __CPROVER_assert(woken_b == 1 || retried_b == 1, "Reader B lost wakeup under single-lease striped reactor");
  __CPROVER_assert(driver_locked == 0 && driver_sleeping == 0, "Driver lease or sleeping flag leaked");
  return 0;
}
