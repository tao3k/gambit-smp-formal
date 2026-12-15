/*
 * CBMC Weak-Memory PSO Model:
 * 1) TEST_WAKE_CASCADE_STALLED_KM : Demand-proportional wake_n(qlen >= 2) bypasses stalled km waker.
 * 2) TEST_STEAL_OWN_DQ_CASCADE : Batch steal checks max(victim_dq, own_dq) so own surplus wakes peers.
 * 3) TEST_NURSERY_FINISH_POP_WAKE : Nursery-finish dq pop wakes parked peer when rem > 0.
 * 4) TEST_DEEP_IDLE_GRACE_DEKKER : Two-phase grace park -> deep-idle Dekker recheck under PSO + shutdown.
 * 5) TEST_BULK_SPREAD_INBOX_WAKE : Bulk-stream idle-P-core inbox push + SEQ_CST post-wake under PSO.
 *
 * Build & run with:
 * cbmc --mm pso --unwind 20 -DTEST_... fiber_p90_wake_cascade_deep_idle_pso.c
 * Mutants (must fail with RC=10):
 * -DMUTANT_WAKE_ONE_ONLY
 * -DMUTANT_CHECK_VICTIM_ONLY
 * -DMUTANT_NO_POP_WAKE
 * -DMUTANT_DROP_DEKKER_FENCE
 * -DMUTANT_SKIP_PARKER_WAKE_ON_SHUTDOWN
 * -DMUTANT_SKIP_POST_WAKE
 * -DMUTANT_RELAX_INBOX_FENCE
 * -DMUTANT_PREMATURE_DEEP_IDLE
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

static inline void seq_fence(void) { __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence"); }
static inline void rel_fence(void) { __CPROVER_fence("WWfence", "RWfence"); }
static inline void acq_fence(void) { __CPROVER_fence("RRfence", "RWfence"); }

/* -------------------------------------------------------------------------
 * 1. TEST_WAKE_CASCADE_STALLED_KM
 * Worker 1 is stalled in high32 (km = bit 1); Worker 2 is parked in low32 (pm = bit 2).
 * Spawner pushes 2 tasks (qlen = 2). Worker 2 MUST be woken even though km != 0.
 * ------------------------------------------------------------------------- */
#ifdef TEST_WAKE_CASCADE_STALLED_KM
static uint64_t p_bits = (1ULL << 33) | (1ULL << 2); /* wid 1 stalled in high32, wid 2 parked in low32 */
static int w2_signaled = 0;

static void wake_one(void) {
  uint64_t cur = p_bits;
  uint32_t pm = (uint32_t)cur;
  uint32_t km = (uint32_t)(cur >> 32);
  if (km != 0u) return; /* blocked by stalled wid 1 */
  if (pm == 0u) return;
  if (pm & (1u << 2)) {
    p_bits = (((uint64_t)(km | (1u << 2))) << 32) | (uint64_t)(pm & ~(1u << 2));
    w2_signaled = 1;
  }
}

static void wake_n(int n) {
  uint64_t cur = p_bits;
  uint32_t pm = (uint32_t)cur;
  uint32_t km = (uint32_t)(cur >> 32);
  int k = (km & (1u << 1) ? 1 : 0) + (km & (1u << 2) ? 1 : 0);
  int delta = n - k;
  if (delta <= 0 || pm == 0u) return;
  if (pm & (1u << 2)) {
    p_bits = (((uint64_t)(km | (1u << 2))) << 32) | (uint64_t)(pm & ~(1u << 2));
    w2_signaled = 1;
  }
}

int main(void) {
  /* Spawn task 1 -> qlen=1 */
  wake_one();
  /* Spawn task 2 -> qlen=2 */
#ifdef MUTANT_WAKE_ONE_ONLY
  wake_one();
#else
  wake_n(2);
#endif
  assert(w2_signaled == 1);
  return 0;
}
#endif

/* -------------------------------------------------------------------------
 * 2. TEST_STEAL_OWN_DQ_CASCADE
 * Victim has 2 tasks; Thief steals batch of 2 (victim becomes empty, own dq gets 1 surplus).
 * Parked peer MUST be woken by checking max(vdq_len, own_dq_len).
 * ------------------------------------------------------------------------- */
#ifdef TEST_STEAL_OWN_DQ_CASCADE
static int victim_dq = 2;
static int own_dq = 0;
static int peer_woken = 0;

int main(void) {
  /* Batch steal 2: 1 executed immediately, 1 deposited into own_dq */
  victim_dq -= 2;
  own_dq += 1;
#ifdef MUTANT_CHECK_VICTIM_ONLY
  int rem = victim_dq;
#else
  int rem = (victim_dq > own_dq) ? victim_dq : own_dq;
#endif
  if (rem > 0) peer_woken = 1;
  assert(peer_woken == 1);
  return 0;
}
#endif

/* -------------------------------------------------------------------------
 * 3. TEST_NURSERY_FINISH_POP_WAKE
 * Worker finishes a nursery child, pops 1 task from own dq leaving rem = 1.
 * Parked peer MUST be woken so rem = 1 does not stall behind a long task.
 * ------------------------------------------------------------------------- */
#ifdef TEST_NURSERY_FINISH_POP_WAKE
static int dq_head = 0;
static int dq_tail = 2;
static int peer_parked = 1;
static int peer_woken = 0;

int main(void) {
  int ch = dq_head;
  if (ch < dq_tail) {
    dq_head = ch + 1;
    int rem = dq_tail - (ch + 1);
#ifndef MUTANT_NO_POP_WAKE
    if (rem > 0 && peer_parked) peer_woken = 1;
#else
    (void)rem;
#endif
  }
  assert(peer_woken == 1);
  return 0;
}
#endif

/* -------------------------------------------------------------------------
 * 4. TEST_DEEP_IDLE_GRACE_DEKKER
 * Concurrent PSO proof:
 * Thread 0 (background worker): completes 1 native parker grace cycle while rt_idle,
 * then enters deep-idle via Dekker protocol (di_waiters++ ; SEQ_CST ; check admit/shutdown).
 * Thread 1 (caller): either starts block-on (admit++ ; SEQ_CST ; if di_waiters > 0 wake)
 * or triggers shutdown (shutdown = 1 ; SEQ_CST ; wake di + wake parker).
 * No lost wakeup is possible under PSO.
 * ------------------------------------------------------------------------- */
#ifdef TEST_DEEP_IDLE_GRACE_DEKKER
static int rt_admit = 0;
static int rt_shutdown = 0;
static int parker_parked = 0;
static int parker_sleeping = 0;
static int parker_woken = 0;
static int di_waiters = 0;
static int di_sleeping = 0;
static int di_woken = 0;
static int grace_done = 0;
static int t0_done = 0;
static int t1_done = 0;

static void worker_thread(void) {
  int do_grace = 1;
#ifdef MUTANT_PREMATURE_DEEP_IDLE
  do_grace = 0;
#endif
  if (do_grace) {
    /* : Native parker grace sleep (begin_wait SEQ_CST -> check admit/shutdown) */
    parker_parked = 1;
#ifndef MUTANT_DROP_DEKKER_FENCE
    seq_fence();
#endif
    if (rt_admit == 0 && rt_shutdown == 0) {
      if (nondet_int()) {
        /* Case A: Remains parked in native parker awaiting arrival or shutdown */
        parker_sleeping = 1;
        seq_fence();
        t0_done = 1;
        return;
      }
      /* Case B: 2ms grace timeout expires while still idle -> grace_done = 1 */
      grace_done = 1;
      parker_parked = 0;
      seq_fence();
    } else {
      /* Aborted park because admit/shutdown arrived -> back to dispatch, do NOT enter deep-idle */
      parker_parked = 0;
      seq_fence();
      t0_done = 1;
      return;
    }
  }
  /* Must have completed grace cycle before entering deep-idle */
  assert(grace_done == 1);

  /* : Enter deep-idle with Dekker protocol */
  di_waiters = 1;
#ifndef MUTANT_DROP_DEKKER_FENCE
  seq_fence();
#endif
  int a = rt_admit;
  int s = rt_shutdown;
  if (a == 0 && s == 0) {
    di_sleeping = 1;
  } else {
    di_waiters = 0;
  }
  seq_fence();
  t0_done = 1;
}

static void caller_thread(void) {
  int mode = nondet_int() ? 1 : 0; /* 0 = block-on, 1 = shutdown */
  if (mode == 0) {
    rt_admit = 1;
#ifndef MUTANT_DROP_DEKKER_FENCE
    seq_fence();
#endif
    if (di_waiters > 0) di_woken = 1;
    if (parker_parked) parker_woken = 1;
  } else {
    rt_shutdown = 1;
#ifndef MUTANT_DROP_DEKKER_FENCE
    seq_fence();
#endif
    if (di_waiters > 0) di_woken = 1;
#ifndef MUTANT_SKIP_PARKER_WAKE_ON_SHUTDOWN
    if (parker_parked) parker_woken = 1;
#endif
  }
  seq_fence();
  t1_done = 1;
}

int main(void) {
  __CPROVER_ASYNC_1: worker_thread();
  caller_thread();
  __CPROVER_assume(t0_done && t1_done);
  /* If worker went to deep-idle sleep while caller admitted work or shut down, it MUST have been woken */
  if (di_sleeping) assert(di_woken == 1);
  /* If worker stayed in native parker grace sleep while caller admitted work or shut down, it MUST have been woken */
  if (parker_sleeping) assert(parker_woken == 1);
  return 0;
}
#endif

/* -------------------------------------------------------------------------
 * 5. TEST_BULK_SPREAD_INBOX_WAKE
 * Concurrent PSO proof of bulk-stream routing to idle P-core inbox:
 * Thread 0 (I/O driver): pushes task to w1 inbox (SEQ_CST inbox_count++),
 * then loads p_bits (SEQ_CST) and wakes w1 if bit 1 is set.
 * Thread 1 (idle P-core w1): sets p_bits bit 1 (SEQ_CST), then loads
 * inbox_count (SEQ_CST); parks iff inbox_count == 0.
 * Under PSO, w1 CANNOT park with an unconsumed inbox item and no wakeup!
 * ------------------------------------------------------------------------- */
#ifdef TEST_BULK_SPREAD_INBOX_WAKE
static int inbox_count = 0;
static int p_bit_w1 = 0;
static int w1_woken = 0;
static int w1_parked = 0;
static int d0_done = 0;
static int w1_done = 0;

static void driver_thread(void) {
  inbox_count = 1;
#ifndef MUTANT_RELAX_INBOX_FENCE
  seq_fence();
#endif
#ifndef MUTANT_SKIP_POST_WAKE
  if (p_bit_w1) w1_woken = 1;
#endif
  d0_done = 1;
}

static void pcore_thread(void) {
  p_bit_w1 = 1;
#ifndef MUTANT_RELAX_INBOX_FENCE
  seq_fence();
#endif
  if (inbox_count == 0) {
    w1_parked = 1;
  } else {
    p_bit_w1 = 0;
  }
  w1_done = 1;
}

int main(void) {
  __CPROVER_ASYNC_1: pcore_thread();
  driver_thread();
  __CPROVER_assume(d0_done && w1_done);
  if (w1_parked) assert(w1_woken == 1);
  return 0;
}
#endif
