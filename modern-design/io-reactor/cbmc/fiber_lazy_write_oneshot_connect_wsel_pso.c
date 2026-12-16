/*
 * CBMC 6.11 PSO model for protocol (runtime / runtime):
 * 1. Single-syscall EINPROGRESS connect (EVFILT_READ|EV_CLEAR +
 * EVFILT_WRITE|EV_ONESHOT) with armed=1, Dekker w_gen non-stranding,
 * and zero spurious EVFILT_WRITE after connect.
 * 2. Lazy EVFILT_WRITE|EV_CLEAR promotion (armed: 1 -> 3) preserving
 * persistent EVFILT_READ under concurrent read/write/close.
 * 3. Lock-free slot[9] (w-sel-fast) CAS register/unregister vs batch
 * dispatch CAS vs close XCHG drain under PSO weak memory.
 * 4. Single-kqueue (ns=1) full parallel batch wakeup conservation.
 *
 * Verify:
 * cbmc --mm pso --unwind 10 dev/refactoring/modern-c/models/cbmc/fiber_lazy_write_oneshot_connect_wsel_pso.c
 * Negative mutants: -DMUTANT=1..8 (all 8 must fail!).
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RRcumul", "RWcumul", "WRcumul");
}

static uint64_t g_wstate;       /* (w_gen << 1) | w_has_waiter */
static uint32_t g_armed;        /* bit0=read persistent, bit1=write persistent */
static uint32_t g_kq_r_pers;
static uint32_t g_kq_w_oneshot;
static uint32_t g_kq_w_pers;
static uint32_t g_slot7;        /* w-fast */
static uint32_t g_slot9;        /* w-sel-fast */
static uint32_t g_est;          /* 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY */
static uint32_t g_closed;
static int g_wakes_conn;
static int g_wakes_wsel;
static int g_async_done;

static uint64_t atomic_publish_waiter(uint64_t *sp) {
  uint64_t old;
  __CPROVER_atomic_begin();
  old = *sp;
  *sp = old | 1ULL;
  __CPROVER_atomic_end();
  fence_seq_cst();
  return old >> 1;
}

static int atomic_bump_and_clear(uint64_t *sp) {
  uint64_t old;
  __CPROVER_atomic_begin();
  old = *sp;
  *sp = (old + 2ULL) & ~1ULL;
  __CPROVER_atomic_end();
  fence_seq_cst();
  return (int)(old & 1ULL);
}

static uint32_t atomic_cas_u32(uint32_t *p, uint32_t exp, uint32_t des) {
  uint32_t prev;
  __CPROVER_atomic_begin();
  prev = *p;
  if (prev == exp) *p = des;
  __CPROVER_atomic_end();
  fence_seq_cst();
  return prev;
}

static uint32_t atomic_xchg_u32(uint32_t *p, uint32_t des) {
  uint32_t prev;
  __CPROVER_atomic_begin();
  prev = *p;
  *p = des;
  __CPROVER_atomic_end();
  fence_seq_cst();
  return prev;
}

/* Test 1: Single-syscall EINPROGRESS connect (EVFILT_READ|CLEAR + EVFILT_WRITE|ONESHOT)
 * racing with immediate kernel EVFILT_WRITE completion under PSO! */
static void test1_oneshot_connect_dekker(void) {
  g_wstate = 2ULL; /* w_gen = 1, hw = 0 */
  g_armed = 1u;    /* read-only persistent */
  g_kq_r_pers = 1u;
  g_kq_w_oneshot = 1u;
  g_kq_w_pers = 0u;
  g_slot7 = 0u;
  g_closed = 0u;
  g_wakes_conn = 0;
  g_async_done = 0;

  uint64_t seen_w = 1ULL;
#if MUTANT == 1
  /* BUG: snapshot w_gen AFTER kernel may already have fired! */
  seen_w = g_wstate >> 1;
#endif

  /* Concurrent kernel EVFILT_WRITE|EV_ONESHOT completion & reactor harvest */
  __CPROVER_ASYNC_1: {
    g_kq_w_oneshot = 0u;
#if MUTANT == 2
    /* BUG: wrongly clear EVFILT_READ persistent on write oneshot! */
    g_kq_r_pers = 0u;
#endif
    int had = atomic_bump_and_clear(&g_wstate);
    if (had) {
      uint32_t p = atomic_cas_u32(&g_slot7, 1u, 0u);
      if (p == 1u) {
        __CPROVER_atomic_begin();
        g_wakes_conn++;
        __CPROVER_atomic_end();
      }
    }
    fence_seq_cst();
    g_async_done = 1;
  }

#if MUTANT == 1
  /* Delay snapshot until after async completion can occur */
  seen_w = g_wstate >> 1;
#endif

  /* Connect waiter: publish slot[7] BEFORE atomic_publish_waiter(&g_wstate) */
#if MUTANT == 3
  /* BUG: publish waiter bit BEFORE installing slot[7] -> dispatch sees empty slot! */
  uint64_t g = atomic_publish_waiter(&g_wstate);
  (void)atomic_cas_u32(&g_slot7, 0u, 1u);
#else
  uint32_t prev = atomic_cas_u32(&g_slot7, 0u, 1u);
  assert(prev == 0u);
  uint64_t g = atomic_publish_waiter(&g_wstate);
#endif
  if (g == seen_w) {
    /* Parked cleanly; async harvest must wake us */
  } else {
    /* Dekker detected bump: try to reclaim slot[7] via CAS */
    uint32_t c = atomic_cas_u32(&g_slot7, 1u, 0u);
    if (c == 1u) {
      __CPROVER_atomic_begin();
      g_wakes_conn++;
      __CPROVER_atomic_end();
    }
  }

  __CPROVER_assume(g_async_done == 1);
  fence_seq_cst();
  assert(g_wakes_conn == 1);      /* exact-once connect completion, zero stranding! */
  assert(g_kq_r_pers == 1u);      /* persistent EVFILT_READ preserved! */
  assert(g_kq_w_oneshot == 0u);   /* one-shot auto-disarmed! */
  assert(g_kq_w_pers == 0u);      /* zero persistent EVFILT_WRITE -> 0 spurious RPC events! */
  assert(g_armed == 1u);
}

/* Test 2: Lock-free slot[9] (w-sel-fast) CAS register/park vs batch dispatch CAS
 * vs sibling arm unregister under PSO! */
static void test2_wsel_slot9_dispatch_vs_park(void) {
  g_wstate = 2ULL; /* w_gen = 1, hw = 0 */
  g_armed = 3u;    /* lazy-promoted persistent read+write */
  g_kq_r_pers = 1u;
  g_kq_w_pers = 1u;
  g_slot9 = 0u;
  g_est = 0u;      /* REG */
  g_wakes_wsel = 0;
  g_async_done = 0;

  uint64_t seen_w = 1ULL;
  int sibling_wins = nondet_int();

  /* Concurrent persistent EVFILT_WRITE harvest + lock-free slot[9] dispatch */
  __CPROVER_ASYNC_1: {
    int had = atomic_bump_and_clear(&g_wstate);
    if (had) {
      uint32_t p = atomic_cas_u32(&g_slot9, 2u, 0u);
      if (p == 2u) {
#if MUTANT == 4
        /* BUG: unconditionally wake without checking 4-state g_est! */
        __CPROVER_atomic_begin();
        g_wakes_wsel++;
        __CPROVER_atomic_end();
#else
        uint32_t cur = g_est;
        if (cur == 1u) {
          if (atomic_cas_u32(&g_est, 1u, 2u) == 1u) {
            __CPROVER_atomic_begin();
            g_wakes_wsel++;
            __CPROVER_atomic_end();
          }
        } else if (cur == 0u) {
          if (atomic_cas_u32(&g_est, 0u, 3u) != 0u) {
            /* transitioned 0->1 concurrently; retry 1->2 */
            if (atomic_cas_u32(&g_est, 1u, 2u) == 1u) {
              __CPROVER_atomic_begin();
              g_wakes_wsel++;
              __CPROVER_atomic_end();
            }
          }
        }
#endif
      }
    }
    fence_seq_cst();
    g_async_done = 1;
  }

  /* Register slot[9] BEFORE publish_waiter_and_gen */
  uint32_t prev = atomic_cas_u32(&g_slot9, 0u, 2u);
  assert(prev == 0u);
  uint64_t g = atomic_publish_waiter(&g_wstate);
#if MUTANT == 5
  /* BUG: ignore Dekker gen mismatch and park anyway! */
  g = seen_w;
#endif
  if (g != seen_w) {
    /* Early Dekker abort: CAS unregister slot[9] and claim est -> 2 */
    (void)atomic_cas_u32(&g_slot9, 2u, 0u);
    if (atomic_cas_u32(&g_est, 0u, 2u) == 0u) {
      __CPROVER_atomic_begin();
      g_wakes_wsel++;
      __CPROVER_atomic_end();
    } else if (g_est == 3u) {
      /* Dispatch already transitioned 0 -> 3 (EARLY) and did not wake: self-wake once! */
      __CPROVER_atomic_begin();
      g_wakes_wsel++;
      __CPROVER_atomic_end();
    }
  } else {
    /* Commit park: est 0 -> 1 */
    uint32_t pe = atomic_cas_u32(&g_est, 0u, 1u);
    if (pe != 0u) {
      /* Must be EARLY (3): self-wake once & clean slot[9] */
      assert(pe == 3u);
      (void)atomic_cas_u32(&g_slot9, 2u, 0u);
      __CPROVER_atomic_begin();
      g_wakes_wsel++;
      __CPROVER_atomic_end();
    } else if (sibling_wins) {
      /* Sibling arm wins 2-FD wait: claim est 1 -> 2 and CAS unregister slot[9] */
      if (atomic_cas_u32(&g_est, 1u, 2u) == 1u) {
        (void)atomic_cas_u32(&g_slot9, 2u, 0u);
        __CPROVER_atomic_begin();
        g_wakes_wsel++;
        __CPROVER_atomic_end();
      }
    }
  }

  __CPROVER_assume(g_async_done == 1);
  fence_seq_cst();
  assert(g_wakes_wsel == 1); /* exact-once wake under every PSO interleaving! */
}

/* Test 3: Concurrent close (armed=0 BEFORE XCHG drain slot[9]) vs lock-free slot[9] park */
static void test3_close_vs_wsel_slot9(void) {
  g_wstate = 2ULL;
  g_armed = 3u;
  g_slot9 = 0u;
  g_est = 0u;
  g_closed = 0u;
  g_wakes_wsel = 0;
  g_async_done = 0;

  /* Concurrent closer */
  __CPROVER_ASYNC_1: {
#if MUTANT == 6
    /* BUG: drain slot[9] BEFORE setting armed=0 -> concurrent parker strands! */
    uint32_t sf = atomic_xchg_u32(&g_slot9, 0u);
    fence_seq_cst();
    g_closed = 1u;
    g_armed = 0u;
#else
    g_closed = 1u;
    g_armed = 0u;
    fence_seq_cst();
    uint32_t sf = atomic_xchg_u32(&g_slot9, 0u);
#endif
    if (sf == 2u) {
      uint32_t cur = g_est;
      if (cur == 1u) {
        if (atomic_cas_u32(&g_est, 1u, 2u) == 1u) {
          __CPROVER_atomic_begin();
          g_wakes_wsel++;
          __CPROVER_atomic_end();
        }
      } else if (cur == 0u) {
        if (atomic_cas_u32(&g_est, 0u, 3u) != 0u) {
          if (atomic_cas_u32(&g_est, 1u, 2u) == 1u) {
            __CPROVER_atomic_begin();
            g_wakes_wsel++;
            __CPROVER_atomic_end();
          }
        }
      }
    }
    fence_seq_cst();
    g_async_done = 1;
  }

  /* Parker installs slot[9], publishes waiter, then checks armed & closed (SEQ_CST) */
  (void)atomic_cas_u32(&g_slot9, 0u, 2u);
  (void)atomic_publish_waiter(&g_wstate);
  fence_seq_cst();
#if MUTANT == 7
  /* BUG: fail to recheck armed/closed after installing slot[9]! */
  int ok = 1;
#else
  int ok = ((g_armed & 2u) != 0u && g_closed == 0u);
#endif
  if (!ok) {
    uint32_t c = atomic_cas_u32(&g_slot9, 2u, 0u);
    if (c == 2u) {
      if (atomic_cas_u32(&g_est, 0u, 2u) == 0u) {
        __CPROVER_atomic_begin();
        g_wakes_wsel++;
        __CPROVER_atomic_end();
      }
    } else {
      /* Closer already XCHG-claimed slot[9] and set est=3 (or will set 2) */
      uint32_t pe = atomic_cas_u32(&g_est, 0u, 1u);
      if (pe == 3u) {
        __CPROVER_atomic_begin();
        g_wakes_wsel++;
        __CPROVER_atomic_end();
      }
    }
  } else {
    uint32_t pe = atomic_cas_u32(&g_est, 0u, 1u);
    if (pe == 3u) {
      __CPROVER_atomic_begin();
      g_wakes_wsel++;
      __CPROVER_atomic_end();
    }
  }

  __CPROVER_assume(g_async_done == 1);
  fence_seq_cst();
  assert(g_wakes_wsel == 1);
  assert(g_slot9 == 0u);
}

/* Test 4: Amortized batch wakeup + uncovered replacement bounds (ns=2, WHALF) */
static void test4_single_shard_full_batch_wake(void) {
  int woken = nondet_int();
  int uncovered = nondet_int();
  int parked = nondet_int();
  __CPROVER_assume(woken >= 1 && woken <= 16);
  __CPROVER_assume(uncovered >= 0 && uncovered <= 1);
  __CPROVER_assume(parked >= 0 && parked <= 12);

#if MUTANT == 8
  /* BUG: forget uncovered driver replacement when woken == 1 -> shard uncovered! */
  int need = (woken > 1) ? (woken >> 1) : 0;
#else
  int need = ((woken > 1) ? (woken >> 1) : 0) + uncovered;
#endif
  int target = (need < parked) ? need : parked;
  assert(target >= 0 && target <= parked);
  if (uncovered == 1) {
    assert(need >= 1);
    assert(woken <= 1 || need >= (woken >> 1) + 1);
  }
}

int main(void) {
  test1_oneshot_connect_dekker();
  test2_wsel_slot9_dispatch_vs_park();
  test3_close_vs_wsel_slot9();
  test4_single_shard_full_batch_wake();
  return 0;
}
