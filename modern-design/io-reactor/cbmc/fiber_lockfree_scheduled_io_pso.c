/*
 * protocol (runtime / runtime) — CBMC 6.11 PSO Verification Harness
 *
 * Verifies lock-free single-waiter ScheduledIo park/dispatch, `kevent.udata`
 * direct slab pointer, and single-atomic-RMW `bump_and_clear` (`(cur + 2) & ~1`)
 * under `--mm pso --unwind 10`:
 * 1. Lock-free park (`CAS(0->fk)` + `fetch_or(1)`) vs lock-free `bump_and_clear`
 * + `XCHG(->0)` dispatch: exact-once wake (`wakes + reclaims == 1`), zero lost wake.
 * 2. Race-cancel `XCHG(->0)` vs concurrent `XCHG(->0)` dispatch: exact-once ownership
 * (NEVER both recycled AND woken!).
 * 3. Lock-free park vs concurrent close (`armed = 0` + `XCHG(->0)` drain): zero
 * stranded waiter after close drain, exact-once ownership.
 * 4. Bit-exact `bump_and_clear` arithmetic and preservation of a subsequent `gen+1`
 * waiter's `has_waiter = 1` bit (since dispatch NEVER clears `has_waiter`).
 * 5. `slot[8]` (`r-sel-fast`) `CAS(entry->0)` unregister vs `XCHG(->0)` dispatch:
 * exact-once claim.
 *
 * Negative Mutants (MUST ALL FAIL when compiled with -DMUTANT=1..8):
 * MUTANT=1: Non-atomic `slot_fast = 0` in dispatch (causes double-wake with close/cancel)
 * MUTANT=2: Missing SEQ_CST fence between `slot_fast` CAS and `r_state` publish under PSO
 * MUTANT=3: Park recycles `fk` even when cancel `XCHG` returns 0 (double-use!)
 * MUTANT=4: Close drains `slot_fast` BEFORE setting `armed = 0` (strands waiter!)
 * MUTANT=5: Dispatch clears `has_waiter` AFTER `bump_and_clear` (erases gen+1 waiter!)
 * MUTANT=6: Wrong `bump_and_clear` formula (`cur + 1` unconditionally breaks even cur!)
 * MUTANT=7: Park publishes `r_state` BEFORE installing `slot_fast` (loses wakeup!)
 * MUTANT=8: Non-atomic `slot8 = 0` in select unregister (double-claim with dispatch!)
 */

#include <stdint.h>
#include <assert.h>

#ifndef MUTANT
#define MUTANT 0
#endif

static uint64_t g_rstate;     /* (gen << 1) | has_waiter */
static uint32_t g_armed;
static uint32_t g_closed;
static uint32_t g_slot_fast;  /* 0 = EMPTY, 1 = FK1 */
static uint32_t g_slot8;      /* 0 = EMPTY, 1 = ENTRY1 */
static int      g_wakes;
static int      g_reclaims;
static int      g_pending;
static int      g_t1_done;
static int      g_t2_done;
static int      g_t3_done;
static int      g_t5_done;

static inline int bump_and_clear_rstate(void) {
  int had_w = 0;
  __CPROVER_atomic_begin();
  uint64_t cur = g_rstate;
  had_w = (int)(cur & 1ULL);
#if MUTANT == 6
  g_rstate = cur + 1ULL; /* Bug: fails when cur is even! */
#else
  g_rstate = (cur + 2ULL) & ~1ULL;
#endif
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  return had_w;
}

static inline uint32_t xchg_slot_fast_empty(void) {
  uint32_t prev;
#if MUTANT == 1
  prev = g_slot_fast;
  g_slot_fast = 0u;
#else
  __CPROVER_atomic_begin();
  prev = g_slot_fast;
  g_slot_fast = 0u;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
  return prev;
}

static inline int publish_waiter_and_gen(void) {
  uint64_t old;
#if MUTANT == 2
  old = g_rstate;
  g_rstate = old | 1ULL;
#else
  __CPROVER_atomic_begin();
  old = g_rstate;
  g_rstate = old | 1ULL;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
  return (int)(old >> 1);
}

/* Test 1: Lock-free park vs lock-free kevent bump_and_clear + XCHG dispatch under PSO */
static void test1_lockfree_park_vs_dispatch(void) {
  g_rstate = 0ULL; /* gen = 0, hw = 0 */
  g_armed = 1u;
  g_closed = 0u;
  g_slot_fast = 0u;
  g_wakes = 0;
  g_reclaims = 0;
  g_pending = 0;
  g_t1_done = 0;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  int seen_gen = 0;

__CPROVER_ASYNC_1:
  {
    int had_w = bump_and_clear_rstate();
    if (had_w) {
      uint32_t fk = xchg_slot_fast_empty();
      if (fk == 1u) {
        __CPROVER_atomic_begin(); g_wakes++; __CPROVER_atomic_end();
      }
    }
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    g_t1_done = 1;
  }

  /* Waiter lock-free park */
#if MUTANT == 7
  /* Bug: publish r_state BEFORE installing slot_fast -> dispatch sees empty slot_fast! */
  int g = publish_waiter_and_gen();
  __CPROVER_atomic_begin();
  if (g_slot_fast == 0u) g_slot_fast = 1u;
  __CPROVER_atomic_end();
#else
  __CPROVER_atomic_begin();
  if (g_slot_fast == 0u) g_slot_fast = 1u;
  __CPROVER_atomic_end();
#if MUTANT != 2
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
  int g = publish_waiter_and_gen();
#endif
  if (g != seen_gen || g_closed != 0u || g_armed == 0u) {
    uint32_t prev = xchg_slot_fast_empty();
#if MUTANT == 3
    /* Bug: recycle unconditionally even when prev == 0! */
    __CPROVER_atomic_begin(); g_reclaims++; __CPROVER_atomic_end();
#else
    if (prev == 1u) {
      __CPROVER_atomic_begin(); g_reclaims++; __CPROVER_atomic_end();
    }
#endif
  }

  __CPROVER_assume(g_t1_done == 1);
  /* Exact-once: either woken by reactor OR reclaimed on cancel, NEVER 0 (lost) or 2 (double)! */
  assert(g_wakes + g_reclaims == 1);
}

/* Test 2: Concurrent race-cancel XCHG vs dispatch XCHG */
static void test2_cancel_vs_dispatch_exact_once(void) {
  g_slot_fast = 1u;
  g_wakes = 0;
  g_reclaims = 0;
  g_t2_done = 0;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

__CPROVER_ASYNC_2:
  {
    uint32_t fk = xchg_slot_fast_empty();
    if (fk == 1u) {
      __CPROVER_atomic_begin(); g_wakes++; __CPROVER_atomic_end();
    }
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    g_t2_done = 1;
  }

  uint32_t prev = xchg_slot_fast_empty();
#if MUTANT == 3
  __CPROVER_atomic_begin(); g_reclaims++; __CPROVER_atomic_end();
#else
  if (prev == 1u) {
    __CPROVER_atomic_begin(); g_reclaims++; __CPROVER_atomic_end();
  }
#endif
  __CPROVER_assume(g_t2_done == 1);
  assert(g_wakes + g_reclaims == 1); /* Kills MUTANT=1 and MUTANT=3 */
}

/* Test 3: Lock-free park vs concurrent close (armed=0 before XCHG drain) */
static void test3_park_vs_close_no_strand(void) {
  g_rstate = 0ULL;
  g_armed = 1u;
  g_closed = 0u;
  g_slot_fast = 0u;
  g_wakes = 0;
  g_reclaims = 0;
  g_t3_done = 0;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

__CPROVER_ASYNC_3:
  {
#if MUTANT == 4
    /* Bug: drain slot_fast BEFORE clearing armed -> concurrent park strands waiter! */
    uint32_t fk = xchg_slot_fast_empty();
    if (fk == 1u) {
      __CPROVER_atomic_begin(); g_wakes++; __CPROVER_atomic_end();
    }
    g_closed = 1u;
    g_armed = 0u;
#else
    g_closed = 1u;
    g_armed = 0u;
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    uint32_t fk = xchg_slot_fast_empty();
    if (fk == 1u) {
      __CPROVER_atomic_begin(); g_wakes++; __CPROVER_atomic_end();
    }
#endif
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    g_t3_done = 1;
  }

  __CPROVER_atomic_begin();
  if (g_slot_fast == 0u) g_slot_fast = 1u;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  (void)publish_waiter_and_gen();
  if (g_closed != 0u || g_armed == 0u) {
    uint32_t prev = xchg_slot_fast_empty();
    if (prev == 1u) {
      __CPROVER_atomic_begin(); g_reclaims++; __CPROVER_atomic_end();
    }
  }
  __CPROVER_assume(g_t3_done == 1);
  assert(g_slot_fast == 0u);          /* Zero stranded waiter! Kills MUTANT=4 */
  assert(g_wakes + g_reclaims == 1);  /* Exact-once! */
}

/* Test 4: bump_and_clear arithmetic + preservation of subsequent gen+1 waiter bit */
static void test4_bump_and_clear_and_gen1_waiter(void) {
  /* Even case: gen=3, hw=0 -> rstate=6 -> bump_and_clear -> gen=4, hw=0 (8) */
  g_rstate = 6ULL;
  int h0 = bump_and_clear_rstate();
  assert(h0 == 0);
  assert((g_rstate >> 1) == 4ULL && (g_rstate & 1ULL) == 0ULL); /* Kills MUTANT=6 */

  /* Odd case: gen=4, hw=1 -> rstate=9 -> bump_and_clear -> gen=5, hw=0 (10) */
  g_rstate = 9ULL;
  int h1 = bump_and_clear_rstate();
  assert(h1 == 1);
  assert((g_rstate >> 1) == 5ULL && (g_rstate & 1ULL) == 0ULL);

  /* Subsequent gen=5 waiter publishes hw=1 before previous dispatch runs */
  int g = publish_waiter_and_gen();
  assert(g == 5);
#if MUTANT == 5
  /* Bug: dispatch clears waiter bit AFTER bump_and_clear, erasing gen=5 waiter! */
  g_rstate &= ~1ULL;
#endif
  assert((g_rstate & 1ULL) == 1ULL); /* Kills MUTANT=5 */
}

/* Test 5: slot[8] (r-sel-fast) CAS(entry->0) unregister vs XCHG(->0) dispatch */
static void test5_slot8_cas_unreg_vs_xchg_dispatch(void) {
  g_slot8 = 1u;
  g_wakes = 0;
  g_reclaims = 0;
  g_t5_done = 0;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

__CPROVER_ASYNC_4:
  {
    uint32_t e;
    __CPROVER_atomic_begin();
    e = g_slot8;
    g_slot8 = 0u;
    __CPROVER_atomic_end();
    if (e == 1u) {
      __CPROVER_atomic_begin(); g_wakes++; __CPROVER_atomic_end();
    }
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    g_t5_done = 1;
  }

#if MUTANT == 8
  /* Bug: non-atomic check-then-clear races with dispatch XCHG! */
  if (g_slot8 == 1u) {
    g_slot8 = 0u;
    __CPROVER_atomic_begin(); g_reclaims++; __CPROVER_atomic_end();
  }
#else
  int unlinked = 0;
  __CPROVER_atomic_begin();
  if (g_slot8 == 1u) {
    g_slot8 = 0u;
    unlinked = 1;
  }
  __CPROVER_atomic_end();
  if (unlinked) {
    __CPROVER_atomic_begin(); g_reclaims++; __CPROVER_atomic_end();
  }
#endif
  __CPROVER_assume(g_t5_done == 1);
  assert(g_slot8 == 0u);
  assert(g_wakes + g_reclaims == 1); /* Kills MUTANT=8 */
}

int main(void) {
  test1_lockfree_park_vs_dispatch();
  test2_cancel_vs_dispatch_exact_once();
  test3_park_vs_close_no_strand();
  test4_bump_and_clear_and_gen1_waiter();
  test5_slot8_cas_unreg_vs_xchg_dispatch();
  return 0;
}
