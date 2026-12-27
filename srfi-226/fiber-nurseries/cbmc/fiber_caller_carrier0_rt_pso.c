/*
 * CBMC 6.11 PSO Memory-Model Verification Harness for protocol:
 * 1. Zero-Oversubscription Caller-Borrows-Carrier-0 Persistent Runtime:
 * - SEQ_CST Dekker between Worker k (done:= 1; wake_all) and Caller 0 (park_armed:= 1; check done)
 * - Lock-free rt_admit lifetime pinning vs concurrent fiber-runtime-shutdown! (zero UAF)
 * - Mutual exclusion of caller_slot CAS(0 -> 1) across 2 concurrent block-on callers
 * - LIFO-to-deque flush conservation before Caller 0 detach
 * 2. Single-Barrier Semaphore Acquire/Release Wait-Bit Guard
 *
 * Negative Mutants (-DMUTANT=1..7):
 * 1: Caller 0 omits SEQ_CST fence between park_armed=1 and done load (PSO lost wake!)
 * 2: Worker 1 wakes parker BEFORE storing done=1 (PSO lost wake!)
 * 3: Caller 0 releases rt_admit -= 2 BEFORE detaching caller_slot=0 (shutdown UAF!)
 * 4: Concurrent block-on #2 skips CAS(caller_slot, 0->1) (double Carrier 0 ownership!)
 * 5: Caller 0 detaches without flushing lifo0 into dq0 (orphaned task!)
 * 6: Caller 0 admits without checking rt_admit closed bit (admits after shutdown!)
 * 7: Semaphore acquire omits (w & 1) == 0 wait-bit guard (steals past FIFO waiter!)
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

static inline void fence_sc(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}
static inline void fence_rel(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

/* ---------- Scenario 1: Caller-0 Dekker Done/Wake Under PSO ---------- */
static volatile int g_done = 0;
static volatile int g_park_armed = 0;
static volatile int g_woke = 0;
static volatile int g_entered_park = 0;
static volatile int g_t1_done = 0, g_t2_done = 0;

static void test_caller0_dekker_pso(void) {
  g_done = 0; g_park_armed = 0; g_woke = 0; g_entered_park = 0;
  g_t1_done = 0; g_t2_done = 0;

  /* Thread 1: Worker k finishes Caller 0's migrated root thunk */
  __CPROVER_ASYNC_1: {
#if MUTANT == 2
    if (g_park_armed) g_woke = 1;
    fence_sc();
    g_done = 1;
#else
    g_done = 1;
    fence_sc();
    if (g_park_armed) g_woke = 1;
#endif
    fence_rel();
    g_t1_done = 1;
  }

  /* Thread 2: Caller 0 arms park and Dekker-checks g_done */
  __CPROVER_ASYNC_2: {
    g_park_armed = 1;
#if MUTANT != 1
    fence_sc();
#endif
    if (!g_done) {
      g_entered_park = 1;
    }
    fence_rel();
    g_t2_done = 1;
  }

  __CPROVER_assume(g_t1_done && g_t2_done);
  fence_sc();
  if (g_entered_park) {
    assert(g_woke == 1);
  }
}

/* ---------- Scenario 2: rt_admit Pinning vs Concurrent Shutdown (Zero UAF) ---------- */
static volatile int g_admit = 2; /* Caller 0 already admitted (in_flight=1, closed=0) */
static volatile int g_caller_slot = 1;
static volatile int g_lifo0 = 1;
static volatile int g_dq0 = 0;
static volatile int g_destroyed = 0;
static volatile int g_uaf_seen = 0;

static void test_shutdown_vs_caller0_uaf(void) {
  g_admit = 2;
  g_caller_slot = 1;
  g_lifo0 = 1;
  g_dq0 = 0;
  g_destroyed = 0;
  g_uaf_seen = 0;
  g_t1_done = 0; g_t2_done = 0;

  /* Thread 1: Caller 0 finishes, flushes lifo0->dq0, detaches slot, releases admit */
  __CPROVER_ASYNC_1: {
#if MUTANT != 5
    g_dq0 += g_lifo0;
    g_lifo0 = 0;
#endif
#if MUTANT == 3
    /* BUG: releases admit BEFORE detaching caller_slot! */
    __CPROVER_atomic_begin();
    g_admit -= 2;
    __CPROVER_atomic_end();
    if (g_destroyed) g_uaf_seen = 1;
    g_caller_slot = 0;
#else
    g_caller_slot = 0;
    fence_sc();
    __CPROVER_atomic_begin();
    g_admit -= 2;
    __CPROVER_atomic_end();
#endif
    fence_rel();
    g_t1_done = 1;
  }

  /* Thread 2: Concurrent fiber-runtime-shutdown! seals bit 0, waits admit == 1, destroys */
  __CPROVER_ASYNC_2: {
    __CPROVER_atomic_begin();
    g_admit |= 1;
    __CPROVER_atomic_end();
    int ready = 0;
    __CPROVER_atomic_begin();
    if (g_admit == 1) ready = 1;
    __CPROVER_atomic_end();
    if (ready) {
      if (g_caller_slot != 0) g_uaf_seen = 1;
      g_destroyed = 1;
    }
    fence_rel();
    g_t2_done = 1;
  }

  __CPROVER_assume(g_t1_done && g_t2_done);
  fence_sc();
  assert(g_uaf_seen == 0);
  assert(g_lifo0 == 0);
  assert(g_dq0 == 1);
}

/* ---------- Scenario 3: Mutual Exclusion of caller_slot Across 2 Callers ---------- */
static volatile int g_owners = 0;
static volatile int g_max_owners = 0;

static void test_dual_block_on_exclusion(void) {
  g_caller_slot = 0;
  g_owners = 0;
  g_max_owners = 0;
  g_t1_done = 0; g_t2_done = 0;

  __CPROVER_ASYNC_3: {
    int won = 0;
    __CPROVER_atomic_begin();
    if (g_caller_slot == 0) { g_caller_slot = 1; won = 1; }
    __CPROVER_atomic_end();
    if (won) {
      __CPROVER_atomic_begin();
      g_owners++;
      if (g_owners > g_max_owners) g_max_owners = g_owners;
      __CPROVER_atomic_end();
      __CPROVER_atomic_begin();
      g_owners--;
      __CPROVER_atomic_end();
      g_caller_slot = 0;
    }
    fence_rel();
    g_t1_done = 1;
  }

  __CPROVER_ASYNC_4: {
    int won = 0;
#if MUTANT == 4
    won = 1;
#else
    __CPROVER_atomic_begin();
    if (g_caller_slot == 0) { g_caller_slot = 1; won = 1; }
    __CPROVER_atomic_end();
#endif
    if (won) {
      __CPROVER_atomic_begin();
      g_owners++;
      if (g_owners > g_max_owners) g_max_owners = g_owners;
      __CPROVER_atomic_end();
      __CPROVER_atomic_begin();
      g_owners--;
      __CPROVER_atomic_end();
      g_caller_slot = 0;
    }
    fence_rel();
    g_t2_done = 1;
  }

  __CPROVER_assume(g_t1_done && g_t2_done);
  fence_sc();
  assert(g_max_owners <= 1);
}

/* ---------- Scenario 4: Admission Closed Guard & Semaphore Wait-Bit Guard ---------- */
static void test_admit_closed_and_sem_guard(void) {
  int closed_admit = 1; /* closed bit set */
  int admitted = 0;
#if MUTANT == 6
  admitted = 1;
#else
  if ((closed_admit & 1) == 0) admitted = 1;
#endif
  assert(admitted == 0);

  uint32_t w_wait = (1u << 2) | 1u;
  int acq_ok;
#if MUTANT == 7
  acq_ok = ((w_wait & 2u) == 0u && w_wait >= 4u);
#else
  acq_ok = ((w_wait & 3u) == 0u && w_wait >= 4u);
#endif
  assert(acq_ok == 0);
}

int main(void) {
  test_caller0_dekker_pso();
  test_shutdown_vs_caller0_uaf();
  test_dual_block_on_exclusion();
  test_admit_closed_and_sem_guard();
  return 0;
}
