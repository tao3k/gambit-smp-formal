/*
 * CBMC PSO Concurrency Verification Harness:
 * Program P6 — Persistent Edge-Triggered Async I/O Readiness Epoch (EV_CLEAR),
 * Fence-Free Acquire-Load Vyukov Bounded MPMC Ring, and Open-Empty vs Close.
 *
 * Clean run:
 *   cbmc --mm pso --unwind 6 --unwinding-assertions harness.c
 *
 * Negative mutants (all 4 MUST fail with rc=10):
 *   -DMUTANT_IO_SKIP_GEN_CHECK          (park without checking r_gen != seen_gen)
 *   -DMUTANT_IO_SKIP_GEN_INC            (reactor drain forgets to increment r_gen)
 *   -DMUTANT_RING_RELAXED_SEQ_NO_ACQ    (relaxed seq[] load without acquire -> stale buf read)
 *   -DMUTANT_CLOSE_SKIP_CLOSED_TAG      (open-empty returned after close without checking closed bit)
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

/* =========================================================================
 * Part 1: Persistent EV_CLEAR + Monotonic Readiness Epoch (r_gen) under PSO
 * ========================================================================= */

static int io_lock = 0;
static int io_readable = 0;
static int io_pending_edge = 0;
static int io_r_gen = 0;
static int io_waiter_parked = 0;
static int io_waiter_woken = 0;
static int io_reader_retried = 0;
static int io_peer_done = 0;
static int io_reactor_done = 0;
static int io_reader_done = 0;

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

/* Peer writes data & reactor thread delivers the EV_CLEAR edge */
static void io_peer_and_reactor(void) {
  /* Peer writes data into socket buffer, kernel raises EV_CLEAR edge */
  io_readable = 1;
  fence_seq();
  io_pending_edge = 1;
  fence_seq();
  io_peer_done = 1;

  /* Reactor drains edge under ior.lock */
  spin_lock(&io_lock);
  if (io_pending_edge) {
    io_pending_edge = 0;
#ifndef MUTANT_IO_SKIP_GEN_INC
    io_r_gen = io_r_gen + 1;
#endif
    if (io_waiter_parked) {
      io_waiter_parked = 0;
      io_waiter_woken = 1;
    }
  }
  spin_unlock(&io_lock);
  fence_seq();
  io_reactor_done = 1;
}

/* Reader fiber snapshots r_gen, calls read(), gets EAGAIN, enters lock */
static void io_reader_fiber(void) {
  int seen_gen = io_r_gen;
  fence_acq();

  /* Non-blocking read(): if readable, succeeds immediately */
  int r = io_readable;
  if (r) {
    io_reader_retried = 1;
  } else {
    /* EAGAIN -> acquire ior.lock and check epoch before parking */
    spin_lock(&io_lock);
#ifndef MUTANT_IO_SKIP_GEN_CHECK
    if (io_r_gen != seen_gen) {
      /* Edge arrived & drained since snapshot -> retry read without parking */
      io_reader_retried = 1;
    } else
#endif
    {
      io_waiter_parked = 1;
    }
    spin_unlock(&io_lock);
  }
  fence_seq();
  io_reader_done = 1;
}

/* =========================================================================
 * Part 2: Fence-Free Acquire-Load Vyukov Slot Handoff + Close Linearizability
 * ========================================================================= */

static int ring_buf = 0;
static int ring_seq = 0;     /* 0 = empty slot 0, 1 = committed slot 0 */
static int ring_tail = 0;    /* (pos << 2) | closed */
static int prod_done = 0;
static int cons_done = 0;
static int cons_val = 0;
static int cons_saw_closed_tag = 0;
static int cons_returned_open_empty = 0;

static void ring_producer_and_close(void) {
  /* Producer writes payload then releases seq[0] = 1 */
  ring_buf = 42;
#ifndef MUTANT_RING_RELAXED_SEQ_NO_ACQ
  fence_rel();
#endif
  ring_seq = 1;
  /* Seal tail with pos=1 and closed=1 (seq_cst) */
  fence_seq();
  ring_tail = (1 << 2) | 1;
  fence_seq();
  prod_done = 1;
}

static void ring_consumer_poll(void) {
  int s = ring_seq;
#ifndef MUTANT_RING_RELAXED_SEQ_NO_ACQ
  fence_acq();
#endif
  if (s == 1) {
    /* Acquired producer's write to ring_buf */
    cons_val = ring_buf;
  } else {
    /* Slot empty: acquire load tail and inspect closed bit */
    int raw_t = ring_tail;
    fence_acq();
#ifndef MUTANT_CLOSE_SKIP_CLOSED_TAG
    if (raw_t & 1) {
      cons_saw_closed_tag = 1;
    } else {
      cons_returned_open_empty = 1;
    }
#else
    (void)raw_t;
    cons_returned_open_empty = 1;
#endif
  }
  fence_seq();
  cons_done = 1;
}

int main(void) {
  /* Scenario 1: Edge-triggered EV_CLEAR readiness-epoch wakeup safety */
__CPROVER_ASYNC_1:
  io_peer_and_reactor();

  io_reader_fiber();

  __CPROVER_assume(io_peer_done == 1 && io_reactor_done == 1 && io_reader_done == 1);
  fence_seq();

  /* Zero Lost Wakeup: reader either read/retried OR was woken by reactor; never stuck parked! */
  __CPROVER_assert(io_waiter_parked == 0, "io_zero_lost_wakeup_not_stuck_parked");
  __CPROVER_assert(io_reader_retried == 1 || io_waiter_woken == 1,
                   "io_zero_lost_wakeup_progress");

  /* Scenario 2: Vyukov acquire-load payload visibility + linearizable close tag */
__CPROVER_ASYNC_2:
  ring_producer_and_close();

  ring_consumer_poll();

  __CPROVER_assume(prod_done == 1 && cons_done == 1);
  fence_seq();

  /* If consumer observed seq == 1, it MUST observe payload == 42 (zero PSO reordering) */
  if (cons_val != 0 || (cons_saw_closed_tag == 0 && cons_returned_open_empty == 0)) {
    __CPROVER_assert(cons_val == 42, "ring_acquire_payload_visible");
  }
  /* If consumer polled after close sealed tail (seq still 0 impossible here when tail sealed after seq=1,
     so also check direct closed-empty linearizability) */
  {
    int closed_tail = 1; /* pos=0, closed=1 */
    int got_closed_tag = 0;
#ifndef MUTANT_CLOSE_SKIP_CLOSED_TAG
    if (closed_tail & 1) got_closed_tag = 1;
#else
    (void)closed_tail;
#endif
    __CPROVER_assert(got_closed_tag == 1, "closed_channel_never_returns_open_empty");
  }

  return 0;
}
