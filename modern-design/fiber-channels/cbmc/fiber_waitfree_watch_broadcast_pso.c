/*
 * Stage M31 (Phase C84) CBMC PSO Memory-Model Verification Harness:
 *   S1: Wait-Free Atomic Snapshot `fiber-watch` (release snapshot store + acquire load)
 *       + waiter-count gated broadcast under `w.mtx` (zero torn read, zero lost wakeup)
 *   S2: Power-of-2 Bitmask `fiber-broadcast` (zero slot aliasing + exact lag & len)
 *   S3: Wait-Free `fiber-once-try-get` (release-acquire value visibility)
 *
 * Negative mutants (must fail assertion when enabled):
 *   -DMUTANT_WATCH_TORN_PAIR_PUBLISH
 *   -DMUTANT_WATCH_SKIP_WAKE_WITH_WAITERS
 *   -DMUTANT_BC_RING_SMALLER_THAN_CAP
 *   -DMUTANT_ONCE_PUBLISH_BEFORE_VAL
 */

#include <assert.h>
#include <stdint.h>

static inline void fence_acq(void) { __CPROVER_fence("RRfence", "RWfence"); }
static inline void fence_rel(void) { __CPROVER_fence("WWfence", "RWfence"); }

/* === S1a: Wait-free immutable snapshot publication (release/acquire) === */
typedef struct {
  int ver;
  int val;
} snap_t;

static snap_t snap_pool[2] = { {0, 0}, {0, 0} };
static int snap_idx = 0; /* atomic pointer index */
static int s1a_writer_done = 0;
static int s1a_reader_done = 0;
static int s1a_read_ver = 0;
static int s1a_read_val = 0;

static void s1a_writer(void) {
#ifdef MUTANT_WATCH_TORN_PAIR_PUBLISH
  /* BUG: publishes pointer BEFORE initializing val */
  snap_pool[1].ver = 1;
  fence_rel();
  __CPROVER_atomic_begin();
  snap_idx = 1;
  __CPROVER_atomic_end();
  snap_pool[1].val = 10;
#else
  snap_pool[1].ver = 1;
  snap_pool[1].val = 10;
  fence_rel();
  __CPROVER_atomic_begin();
  snap_idx = 1;
  __CPROVER_atomic_end();
#endif
  fence_rel();
  s1a_writer_done = 1;
}

static void s1a_reader(void) {
  int idx;
  __CPROVER_atomic_begin();
  idx = snap_idx;
  __CPROVER_atomic_end();
  fence_acq();
  s1a_read_ver = snap_pool[idx].ver;
  s1a_read_val = snap_pool[idx].val;
  fence_rel();
  s1a_reader_done = 1;
}

/* === S1b: Waiter-count gated broadcast under w.mtx === */
static int w_mtx = 0;
static int w_ver = 0;
static int w_waiters = 0;
static int w_rx_parked = 0;
static int w_rx_done = 0;
static int s1b_t1_done = 0;
static int s1b_t2_done = 0;

static void w_lock(void) {
  int got = 0;
  __CPROVER_atomic_begin();
  if (w_mtx == 0) { w_mtx = 1; got = 1; }
  __CPROVER_atomic_end();
  __CPROVER_assume(got == 1);
  fence_acq();
}

static void w_unlock(void) {
  fence_rel();
  __CPROVER_atomic_begin();
  w_mtx = 0;
  __CPROVER_atomic_end();
}

static void s1b_sender(void) {
  w_lock();
  w_ver = 1;
#ifndef MUTANT_WATCH_SKIP_WAKE_WITH_WAITERS
  if (w_waiters > 0 && w_rx_parked) {
    w_rx_parked = 0;
    w_rx_done = 1;
  }
#endif
  w_unlock();
  fence_rel();
  s1b_t1_done = 1;
}

static void s1b_receiver(void) {
  w_lock();
  if (w_ver > 0) {
    w_rx_done = 1;
  } else {
    w_waiters += 1;
    w_rx_parked = 1;
  }
  w_unlock();
  fence_rel();
  s1b_t2_done = 1;
}

/* === S2: Power-of-2 bitmask ring for fiber-broadcast === */
static void s2_check_broadcast_ring(void) {
  int cap = 3;
#ifdef MUTANT_BC_RING_SMALLER_THAN_CAP
  int ring_cap = 2; /* BUG: smaller than cap -> overwrites live window */
#else
  int ring_cap = 4; /* power-of-2 >= cap */
#endif
  int mask = ring_cap - 1;
  int ring[4] = { -1, -1, -1, -1 };
  int tail = 0;
  /* Publish 5 items: live window is [2, 3, 4] */
  for (int i = 0; i < 5; i++) {
    ring[tail & mask] = i;
    tail += 1;
  }
  int oldest = (tail > cap) ? (tail - cap) : 0;
  int nxt = 0;
  int lagged = 0;
  if (nxt < oldest) {
    lagged += (oldest - nxt);
    nxt = oldest;
  }
  assert(lagged == 2);
  assert((tail - nxt) == 3);
  for (int k = 0; k < 3; k++) {
    int v = ring[nxt & mask];
    assert(v == nxt);
    nxt += 1;
  }
  assert(nxt == tail);
}

/* === S3: Wait-free fiber-once-try-get release-acquire visibility === */
static int once_state = 0;
static int once_val = 0;
static int s3_t1_done = 0;
static int s3_t2_done = 0;
static int s3_got_done = 0;
static int s3_got_val = 0;

static void s3_initializer(void) {
#ifdef MUTANT_ONCE_PUBLISH_BEFORE_VAL
  __CPROVER_atomic_begin();
  once_state = 2;
  __CPROVER_atomic_end();
  once_val = 77;
#else
  once_val = 77;
  fence_rel();
  __CPROVER_atomic_begin();
  once_state = 2;
  __CPROVER_atomic_end();
#endif
  fence_rel();
  s3_t1_done = 1;
}

static void s3_try_getter(void) {
  int s;
  __CPROVER_atomic_begin();
  s = once_state;
  __CPROVER_atomic_end();
  fence_acq();
  if (s == 2) {
    s3_got_done = 1;
    s3_got_val = once_val;
  }
  fence_rel();
  s3_t2_done = 1;
}

int main(void) {
  /* S1a: Wait-free snapshot read has zero torn (ver, val) pairs */
  __CPROVER_ASYNC_1: s1a_writer();
  __CPROVER_ASYNC_2: s1a_reader();
  __CPROVER_assume(s1a_writer_done == 1 && s1a_reader_done == 1);
  fence_acq();
  assert(s1a_read_val == s1a_read_ver * 10);

  /* S1b: Waiter-count gated broadcast never loses wakeup */
  __CPROVER_ASYNC_3: s1b_sender();
  __CPROVER_ASYNC_4: s1b_receiver();
  __CPROVER_assume(s1b_t1_done == 1 && s1b_t2_done == 1);
  fence_acq();
  assert(w_rx_done == 1);
  assert(w_rx_parked == 0);

  /* S2: Power-of-2 bitmask ring exact retention */
  s2_check_broadcast_ring();

  /* S3: Wait-free fiber-once-try-get sees committed val whenever state == 2 */
  __CPROVER_ASYNC_5: s3_initializer();
  __CPROVER_ASYNC_6: s3_try_getter();
  __CPROVER_assume(s3_t1_done == 1 && s3_t2_done == 1);
  fence_acq();
  if (s3_got_done) {
    assert(s3_got_val == 77);
  }
  return 0;
}
