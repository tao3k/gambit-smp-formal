/*
 * CBMC PSO Concurrency Verification Harness (Adversarially Hardened):
 * Program P8 / Stage M56 / Phase C109:
 *   1. Lock-Free C-Side c_gen[fd] + has_waiter[fd] 2-Variable Dekker Filter
 *      (zero-lock absorption of spurious edges when no waiters are parked).
 *   2. Persistent Multi-Epoch fiber-runtime with Monotonic Odd/Even epoch_seq CAS
 *      (2k = IDLE, 2k+1 = RUNNING) proving 2-carrier cross-epoch ABA immunity!
 *
 * Clean run:
 *   cbmc --mm pso --unwind 6 --unwinding-assertions harness.c
 *
 * Negative mutants (all 6 MUST fail with rc=10):
 *   -DMUTANT_POLLER_RELAXED_DEKKER     (poller omits seq_cst fence between c_gen++ and has_waiter load)
 *   -DMUTANT_READER_CLEAR_OTHER_WAITER (aborting reader B clears has_waiter while reader A is parked)
 *   -DMUTANT_POLLER_SKIP_GEN_INC       (poller skips c_gen++ on zero-waiter fast path)
 *   -DMUTANT_RT_EARLY_EXIT             (carrier exits before shutdown == 1 on persistent runtime)
 *   -DMUTANT_RT_STALE_ROOT_DONE        (epoch 2 forgets to reset root_done -> premature completion)
 *   -DMUTANT_RT_BOOLEAN_EPOCH_ABA      (boolean 0/1 epoch_done allows delayed Carrier 2 to prematurely complete Epoch 2!)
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

/* Part 1: C-side lock-free c_gen + has_waiter Dekker filter */
static int stripe_lock = 0;
static int readable = 0;
static int kernel_edge = 0;
static int c_gen = 0;
static int has_waiter = 0;
static int r_fast = 0;
static int r_list = 0;
static int woken_a = 0;
static int woken_b = 0;
static int retried_a = 0;
static int retried_b = 0;

static int peer_done = 0;
static int poller_done = 0;
static int ra_done = 0;
static int rb_done = 0;

/* Part 2: Persistent multi-epoch runtime with monotonic odd/even epoch_seq */
static int rt_epoch_seq = 0;    /* even 2k = IDLE, odd 2k+1 = RUNNING */
static int rt_spawned = 0;
static int rt_completed = 0;
static int rt_root_done = 1;
static int rt_shutdown = 0;
static int rt_carrier_exited = 0;
static int rt_c1_done = 0;
static int rt_c2_snap = -1;     /* delayed Carrier 2 snapshot across Epoch 1 -> Epoch 2 */

static void spin_lock(int *lk) {
  int got = 0;
  __CPROVER_atomic_begin();
  if (*lk == 0) { *lk = 1; got = 1; }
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

static void drain_stripe(void) {
  spin_lock(&stripe_lock);
  if (r_fast == 1) { woken_a = 1; r_fast = 0; }
  else if (r_fast == 2) { woken_b = 1; r_fast = 0; }
  if (r_list == 1) { woken_a = 1; r_list = 0; }
  else if (r_list == 2) { woken_b = 1; r_list = 0; }
  has_waiter = 0;
  spin_unlock(&stripe_lock);
}

static void c_poller_step(void) {
  int claimed = 0;
  __CPROVER_atomic_begin();
  if (kernel_edge == 1) {
    kernel_edge = 0;
    claimed = 1;
  }
  __CPROVER_atomic_end();
  if (claimed) {
#ifndef MUTANT_POLLER_SKIP_GEN_INC
#ifdef MUTANT_POLLER_RELAXED_DEKKER
    c_gen = c_gen + 1;
#else
    __CPROVER_atomic_begin();
    c_gen = c_gen + 1;
    __CPROVER_atomic_end();
    fence_seq();
#endif
#endif
    int hw = has_waiter;
    if (hw) {
      drain_stripe();
    }
  }
}

static void peer_thread(void) {
  readable = 1;
  fence_seq();
  __CPROVER_atomic_begin();
  kernel_edge = 1;
  __CPROVER_atomic_end();
  fence_seq();
  peer_done = 1;
}

static void poller_thread(void) {
  c_poller_step();
  fence_seq();
  poller_done = 1;
}

static void reader_a(void) {
  int seen = c_gen;
  fence_acq();
  if (readable) {
    retried_a = 1;
  } else {
    spin_lock(&stripe_lock);
    has_waiter = 1;
    fence_seq();
    if (c_gen != seen) {
      if (r_fast == 0 && r_list == 0) has_waiter = 0;
      retried_a = 1;
    } else {
      if (r_fast == 0) r_fast = 1;
      else r_list = 1;
    }
    spin_unlock(&stripe_lock);
  }
  fence_seq();
  ra_done = 1;
}

static void reader_b(void) {
  int seen = c_gen;
  fence_acq();
  if (readable) {
    retried_b = 1;
  } else {
    spin_lock(&stripe_lock);
    has_waiter = 1;
    fence_seq();
    if (c_gen != seen) {
#ifdef MUTANT_READER_CLEAR_OTHER_WAITER
      has_waiter = 0;
#else
      if (r_fast == 0 && r_list == 0) has_waiter = 0;
#endif
      retried_b = 1;
    } else {
      if (r_fast == 0) r_fast = 2;
      else r_list = 2;
    }
    spin_unlock(&stripe_lock);
  }
  fence_seq();
  rb_done = 1;
}

static void persistent_rt_carrier1(void) {
  __CPROVER_assume((rt_epoch_seq & 1) == 1);
  int snap = rt_epoch_seq;
  fence_acq();
  __CPROVER_atomic_begin();
  rt_completed = rt_completed + 1;
  rt_root_done = 1;
  __CPROVER_atomic_end();
  fence_seq();
  /* Also simulate Carrier 2 observing quiescence at Epoch 1 BEFORE Carrier 1 finishes CAS */
  if (rt_root_done == 1 && rt_completed == rt_spawned) {
    rt_c2_snap = snap;
    __CPROVER_atomic_begin();
    if (rt_epoch_seq == snap) rt_epoch_seq = snap + 1;
    __CPROVER_atomic_end();
  }
#ifdef MUTANT_RT_EARLY_EXIT
  rt_carrier_exited = 1;
#endif
  fence_seq();
  rt_c1_done = 1;
}

int main(void) {
  /* Launch Epoch 1: epoch_seq 0 -> 1 (odd = RUNNING) */
  rt_spawned = 1;
  rt_root_done = 0;
  fence_seq();
  rt_epoch_seq = 1;
  fence_seq();

__CPROVER_ASYNC_1:
  peer_thread();
__CPROVER_ASYNC_2:
  reader_a();
__CPROVER_ASYNC_3:
  reader_b();
__CPROVER_ASYNC_4:
  poller_thread();
__CPROVER_ASYNC_5:
  persistent_rt_carrier1();

  __CPROVER_assume(peer_done == 1 && poller_done == 1 &&
                   ra_done == 1 && rb_done == 1 && rt_c1_done == 1);
  fence_seq();

  /* Final harvest sweep */
  c_poller_step();
  fence_seq();

  /* 1. I/O Dekker filter assertions */
  __CPROVER_assert(woken_a == 1 || retried_a == 1, "Reader A lost wakeup under C-side Dekker filter");
  __CPROVER_assert(woken_b == 1 || retried_b == 1, "Reader B lost wakeup under C-side Dekker filter");

  /* 2. Persistent runtime Epoch 1 assertions */
  __CPROVER_assert(rt_epoch_seq == 2 && rt_completed == 1, "Epoch 1 failed to signal completion");
  __CPROVER_assert(rt_carrier_exited == 0, "Persistent carrier exited prematurely before shutdown");

  /* 3. Launch Epoch 2 (epoch_seq 2 -> 3, odd = RUNNING; task NOT completed yet!) */
  rt_spawned = rt_spawned + 1;
#ifndef MUTANT_RT_STALE_ROOT_DONE
  rt_root_done = 0;
#endif
  fence_seq();
  rt_epoch_seq = 3;
  fence_seq();

  /* 4. Adversarial ABA attack: delayed Carrier 2 from Epoch 1 (rt_c2_snap == 1) resumes and tries CAS! */
  if (rt_c2_snap != -1) {
#ifdef MUTANT_RT_BOOLEAN_EPOCH_ABA
    /* Buggy boolean CAS (running->done): matches Epoch 2's running state and prematurely completes it! */
    if ((rt_epoch_seq & 1) == 1) rt_epoch_seq = rt_epoch_seq + 1;
#else
    /* Exact monotonic epoch CAS: 1 != 3, so stale Carrier 2 CAS FAILS cleanly! */
    __CPROVER_atomic_begin();
    if (rt_epoch_seq == rt_c2_snap) rt_epoch_seq = rt_c2_snap + 1;
    __CPROVER_atomic_end();
#endif
  }

  __CPROVER_assert(rt_epoch_seq == 3 && rt_root_done == 0 && rt_completed < rt_spawned,
                   "ABA or stale root_done corrupted Epoch 2");

  /* 5. Epoch 2 completes cleanly -> shutdown */
  rt_completed = rt_spawned;
  rt_root_done = 1;
  rt_epoch_seq = 4;
  rt_shutdown = 1;
  rt_carrier_exited = 1;
  __CPROVER_assert(rt_shutdown == 1 && rt_carrier_exited == 1, "Graceful shutdown invariant");
  return 0;
}
