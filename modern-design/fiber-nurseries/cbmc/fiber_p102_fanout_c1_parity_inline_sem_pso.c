/*
 * Program P102 (Stage M150 / Phase C203):
 * CBMC 6.11 --mm pso Weak-Memory C Verification Harness
 *
 * Verifies under PSO (Partial Store Order):
 *   1. Adaptive high-fanout (`total_armed >= 48`) 16-tick uncovered-waiter gate
 *      (`%io-c-driver-free?`) preserving 32-tick cadence for `< 48` FDs and
 *      2-pass `EV_CLEAR` pre-harvesting (`scan_all = 1`).
 *   2. High-fanout Cluster-1 parity in `fiber_io_steal_skip` and
 *      `fiber_io_wake_sleeper_elastic` while preserving E-core P-core deferral
 *      and low-fanout Cluster-0 confinement.
 *   3. Direct-in-struct shiftless tagged-fixnum atomic semaphore CAS under PSO:
 *      - Release/Acquire payload publication across `release(1)` -> `try_acquire(1)`
 *      - Concurrent `release(1)` vs `steal_to_waitbit` (`SEQ_CST`) zero lost wakeups
 *      - Sticky `close!` observed even on `acquire(0)`
 *
 * Build & Run:
 *   Blue:        cbmc --mm pso --unwind 10 fiber_p102_fanout_c1_parity_inline_sem_pso.c
 *   Red M1..M8:  cbmc -DRED_M<k> --mm pso --unwind 10 fiber_p102_fanout_c1_parity_inline_sem_pso.c
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

#define FULL_FENCE() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")
#define REL_FENCE()  __CPROVER_fence("WWfence", "RWfence")
#define ACQ_FENCE()  __CPROVER_fence("RRfence", "RWfence")

#define HIGH_FANOUT_FDS 48
#define NUM_SHARDS 4
#define FIX(x) ((int64_t)(x) << 2)

/* =========================================================================
 * Part 1: Adaptive 16-Tick Uncovered-Waiter Gate & 2-Pass Edge Preservation
 * ========================================================================= */
static int driver_free_model(const int armed[NUM_SHARDS],
                             const int waiters[NUM_SHARDS],
                             const int dlock[NUM_SHARDS],
                             const int nlock[NUM_SHARDS],
                             int ticks) {
#ifdef RED_M1
  int half = 0; /* Red M1: ignores half-period check -> polls low-FD at 16 ticks */
#else
  int half = ((ticks & 31) != 31);
#endif
  int has_free = 0, armed_tot = 0;
  for (int si = 0; si < NUM_SHARDS; si++) {
    armed_tot += armed[si];
    if (!has_free && waiters[si] > 0 && dlock[si] == 0 && nlock[si] == 0) {
      has_free = 1;
      if (!half) break;
    }
  }
  return (has_free && (!half || armed_tot >= HIGH_FANOUT_FDS)) ? 1 : 0;
}

static int periodic_poll_scan_all_model(int has_zero_waiter_edge) {
#ifdef RED_M2
  /* Red M2: waiters-only periodic scan skips Pass 1 -> misses UDP EV_CLEAR edge */
  (void)has_zero_waiter_edge;
  return 0;
#else
  return has_zero_waiter_edge ? 1 : 0;
#endif
}

static void verify_adaptive_cadence(void) {
  int low_armed[NUM_SHARDS] = {3, 3, 3, 3};   /* 12 FDs (UDP) */
  int high_armed[NUM_SHARDS] = {16, 16, 16, 16}; /* 64 FDs (Unix/TCP/100k) */
  int waiters[NUM_SHARDS] = {0, 1, 0, 0};
  int zeros[NUM_SHARDS] = {0, 0, 0, 0};

  /* Low-fanout: suppressed on tick 15, allowed on tick 31 */
  assert(driver_free_model(low_armed, waiters, zeros, zeros, 15) == 0); /* Killed by RED_M1 */
  assert(driver_free_model(low_armed, waiters, zeros, zeros, 31) == 1);

  /* High-fanout: allowed on BOTH tick 15 and tick 31 */
  assert(driver_free_model(high_armed, waiters, zeros, zeros, 15) == 1);
  assert(driver_free_model(high_armed, waiters, zeros, zeros, 31) == 1);

  /* Zero waiters: never polls on either boundary */
  assert(driver_free_model(high_armed, zeros, zeros, zeros, 15) == 0);
  assert(driver_free_model(high_armed, zeros, zeros, zeros, 31) == 0);

  /* Periodic poll preserves Pass-1 EV_CLEAR pre-harvesting */
  assert(periodic_poll_scan_all_model(1) == 1); /* Killed by RED_M2 */
}

/* =========================================================================
 * Part 2: Cluster-1 High-Fanout Parity & E-Core Deferral
 * ========================================================================= */
static int steal_skip_model(int io_armed, int is_bulk, int tot_armed,
                            int wid, int eff_pc, int half_p, int avail,
                            int parked_p, int active_p, int parked_c0, int active_c0) {
  if (!io_armed || wid < half_p) return 0;
#ifdef RED_M4
  /* Red M4: bypasses E-core deferral when tot_armed >= 48 */
  if (tot_armed >= HIGH_FANOUT_FDS) return 0;
#endif
  if (wid >= eff_pc) {
    return (parked_p > 0 || active_p > 0) ? 1 : 0;
  }
#ifdef RED_M3
  /* Red M3: omits tot_armed >= 48 for Cluster-1 */
  if (is_bulk || avail >= 6 || (parked_c0 == 0 && avail >= 2)) return 0;
#else
  if (is_bulk || tot_armed >= HIGH_FANOUT_FDS || avail >= 6 || (parked_c0 == 0 && avail >= 2)) return 0;
#endif
  return (parked_c0 > 0 || active_c0 > 0) ? 1 : 0;
}

static int wake_widen_c1_model(int is_bulk, int tot_armed, int backlog, int c0_no_idle) {
#ifdef RED_M5
  (void)is_bulk; (void)tot_armed; (void)backlog; (void)c0_no_idle;
  return 1;
#else
  return (is_bulk || tot_armed >= HIGH_FANOUT_FDS || backlog >= 8 || (c0_no_idle && backlog >= 2)) ? 1 : 0;
#endif
}

static void verify_c1_parity_and_ecore_deferral(void) {
  /* High-fanout (64 FDs): Cluster-1 (wid=4) MUST NOT skip even when avail == 1 */
  assert(steal_skip_model(1, 0, 64, 4, 8, 4, 1, 0, 8, 0, 4) == 0); /* Killed by RED_M3 */
  assert(wake_widen_c1_model(0, 64, 1, 1) == 1);

  /* High-fanout (256 FDs): E-core (wid=8) MUST still defer while P-cores are active */
  assert(steal_skip_model(1, 0, 256, 8, 8, 4, 1, 0, 8, 0, 4) == 1); /* Killed by RED_M4 */

  /* Deadlock-freedom: E-core falls back to stealing when all P-cores are absent */
  assert(steal_skip_model(1, 0, 256, 8, 8, 4, 1, 0, 0, 0, 0) == 0);

  /* Low-fanout (16 FDs): Cluster-1 still defers on avail==1 & wake stays C0-contained */
  assert(steal_skip_model(1, 0, 16, 4, 8, 4, 1, 0, 4, 0, 4) == 1);
  assert(wake_widen_c1_model(0, 16, 1, 1) == 0); /* Killed by RED_M5 */
}

/* =========================================================================
 * Part 3: PSO Weak-Memory Inline Shiftless Atomic Semaphore CAS
 * ========================================================================= */
static volatile int64_t g_sem_word = 0; /* tagged fixnum: ((count<<2)|(closed<<1)|waitbit) << 2 */
static volatile int g_payload = 0;
static volatile int g_acq_ok = 0;
static volatile int g_obs_payload = 0;
static volatile int g_mp_t1_done = 0;
static volatile int g_mp_t2_done = 0;

static int sem_cas_word(int64_t expected, int64_t desired) {
  int ok = 0;
  __CPROVER_atomic_begin();
  if (g_sem_word == expected) {
    g_sem_word = desired;
    ok = 1;
  }
  __CPROVER_atomic_end();
  return ok;
}

static void sem_mp_producer(void) {
  g_payload = 42;
#ifndef RED_M6
  REL_FENCE();
#endif
  int64_t cur = g_sem_word;
  if ((cur & FIX(3)) == 0) {
    (void)sem_cas_word(cur, cur + FIX(4));
  }
  FULL_FENCE();
  g_mp_t1_done = 1;
}

static void sem_mp_consumer(void) {
  int64_t cur = g_sem_word;
  if ((cur & FIX(3)) == 0 && cur >= FIX(4)) {
    if (sem_cas_word(cur, cur - FIX(4))) {
#ifndef RED_M6
      ACQ_FENCE();
#endif
      g_obs_payload = g_payload;
      g_acq_ok = 1;
    }
  }
  FULL_FENCE();
  g_mp_t2_done = 1;
}

static void verify_pso_sem_release_acquire(void) {
  g_sem_word = FIX(0);
  g_payload = 0;
  g_acq_ok = 0;
  g_obs_payload = 0;
  g_mp_t1_done = 0;
  g_mp_t2_done = 0;

  __CPROVER_ASYNC_1: sem_mp_producer();
  __CPROVER_ASYNC_2: sem_mp_consumer();

  if (g_mp_t1_done && g_mp_t2_done) {
    assert((g_sem_word & 3) == 0); /* always valid tagged fixnum */
    if (g_acq_ok) {
      assert(g_obs_payload == 42); /* Killed by RED_M6 under PSO! */
    }
  }
}

/* Concurrent fast release vs contended steal-to-waitbit under PSO */
static volatile int64_t g_w_word = 0;
static volatile int g_w_banked = 0;
static volatile int g_w_fast_ok = 0;
static volatile int g_w_t1_done = 0;
static volatile int g_w_t2_done = 0;

static void sem_waitbit_stealer(void) {
  FULL_FENCE();
  int64_t cur = g_w_word;
  __CPROVER_atomic_begin();
  cur = g_w_word;
  if ((cur & FIX(2)) == 0 && cur != FIX(1)) {
    g_w_banked = (int)(cur >> 4);
    g_w_word = FIX(1);
  }
  __CPROVER_atomic_end();
  FULL_FENCE();
  g_w_t1_done = 1;
}

static void sem_fast_releaser(void) {
  REL_FENCE();
  int64_t cur = g_w_word;
#ifdef RED_M7
  /* Red M7: ignores wait-bit -> adds FIX(4) onto FIX(1) */
  int ok = 0;
  __CPROVER_atomic_begin();
  if (g_w_word == cur) { g_w_word = cur + FIX(4); ok = 1; }
  __CPROVER_atomic_end();
  g_w_fast_ok = ok;
#else
  if ((cur & FIX(3)) == 0) {
    int ok = 0;
    __CPROVER_atomic_begin();
    if (g_w_word == cur) { g_w_word = cur + FIX(4); ok = 1; }
    __CPROVER_atomic_end();
    g_w_fast_ok = ok;
  }
#endif
  g_w_t2_done = 1;
}

static int sem_acquire_status_zero_model(int64_t word) {
#ifdef RED_M8
  /* Red M8: returns acquired (1) for count==0 even when closed bit is set! */
  (void)word;
  return 1;
#else
  return ((word & FIX(2)) != 0) ? 2 : 1;
#endif
}

static void verify_pso_sem_waitbit_and_close(void) {
  g_w_word = FIX(0);
  g_w_banked = 0;
  g_w_fast_ok = 0;
  g_w_t1_done = 0;
  g_w_t2_done = 0;

  __CPROVER_ASYNC_3: sem_waitbit_stealer();
  __CPROVER_ASYNC_4: sem_fast_releaser();

  if (g_w_t1_done && g_w_t2_done) {
    assert((g_w_word & 3) == 0);
    /* Whenever wait-bit is set, exposed permit count MUST be 0 (Killed by RED_M7) */
    if ((g_w_word & FIX(1)) != 0) {
      assert((g_w_word >> 4) == 0);
    }
    /* Total permits conserved: if fast release succeeded, either exposed==1 or banked==1 */
    if (g_w_fast_ok) {
      assert(((g_w_word >> 4) + g_w_banked) == 1);
    }
  }

  /* Closed bit check on count==0 must return 2 (closed), never 1 (Killed by RED_M8) */
  assert(sem_acquire_status_zero_model(FIX(2)) == 2);
  assert(sem_acquire_status_zero_model(FIX(0)) == 1);
}

int main(void) {
  verify_adaptive_cadence();
  verify_c1_parity_and_ecore_deferral();
  verify_pso_sem_release_acquire();
  verify_pso_sem_waitbit_and_close();
  return 0;
}
