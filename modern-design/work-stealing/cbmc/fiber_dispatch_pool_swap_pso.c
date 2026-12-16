/*
 * protocol (runtime / runtime):
 * CBMC 6.11 PSO model (--mm pso --unwind 8) for:
 * (A) Batch-coalesced register-LIFO I/O dispatch with single RELEASE dt_p & steal gating
 * (B) Fused single-barrier fk_pool pop-swap & exact rollback + nursery SATB elision
 * (C) UDP IPv4 peer-cache fast path family guard
 *
 * Compile-time mutants (all 8 MUST be killed by CBMC):
 * MUTANT=1: Publish dt_p BEFORE writing dq_buf slot (stealer reads uninitialized slot under PSO)
 * MUTANT=2: Return direct_out even when slow_n > 0 (violates direct_out exclusivity / loses task)
 * MUTANT=3: Wake sleeper unconditionally on avail == 1 steal (spurious empty-deque wakeup)
 * MUTANT=4: On swap rollback (oneshot declined), restore ctx.fk_pool = old_fk instead of pool_nxt
 * MUTANT=5: On mature lifo0 drop, forget to commit deferred pop ctx.fk_pool = pool_nxt
 * MUTANT=6: On Dekker cancel race, skip committing deferred pop before exchange
 * MUTANT=7: Elide SATB barrier on fk[1] when satb_active == 1
 * MUTANT=8: Accept UDP IPv4 peer-cache hit without checking pkt_af == 4
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);
extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

#define MAX_DQ 4

/* --- Subprotocol A: Shared Deque + Register-LIFO Batch Dispatch --- */
static volatile int dq_buf[MAX_DQ];
static volatile int dq_tail = 0;
static volatile int dq_head = 0;
static volatile int ctx_lifo = 0;
static volatile int direct_out = 0;
static volatile int dispatch_done = 0;
static volatile int stolen_val = 0;
static volatile int stolen_ok = 0;

static void batch_producer(int want_direct, int slow_n, int orig_lifo, int nev) {
  int dt_orig = dq_tail;
  int dt = dt_orig;
  int cur_lifo = orig_lifo;
  int woken = 0;

  for (int i = 0; i < nev; i++) {
    int fk = 10 + i; /* non-zero valid task id */
    if (cur_lifo != 0) {
      int idx = dt & (MAX_DQ - 1);
#if MUTANT == 1
      /* BUG: publish dt_p BEFORE writing dq_buf[idx]! */
      dt++;
      dq_tail = dt;
      dq_buf[idx] = cur_lifo;
#else
      dq_buf[idx] = cur_lifo;
      dt++;
#endif
    }
    cur_lifo = fk;
    woken++;
  }

  if (dt != dt_orig) {
#if MUTANT != 1
    __CPROVER_fence("WWfence", "RWfence"); /* RELEASE store of dt_p */
    dq_tail = dt;
#endif
  }

#if MUTANT == 2
  /* BUG: ignore slow_n > 0 when assigning direct_out! */
  if (want_direct && orig_lifo == 0 && cur_lifo != 0) {
    direct_out = cur_lifo;
  } else if (cur_lifo != orig_lifo) {
    ctx_lifo = cur_lifo;
  }
#else
  if (want_direct && slow_n == 0 && orig_lifo == 0 && cur_lifo != 0) {
    direct_out = cur_lifo;
  } else if (cur_lifo != orig_lifo) {
    ctx_lifo = cur_lifo;
  }
#endif

  /* Direct-out exclusivity invariant */
  if (direct_out != 0) {
    assert(ctx_lifo == 0 && slow_n == 0);
  }
  /* Conservation invariant */
  int held = (direct_out != 0 ? 1 : 0) + (ctx_lifo != 0 ? 1 : 0) + (dt - dt_orig);
  assert(held == (orig_lifo != 0 ? 1 : 0) + woken);
  dispatch_done = 1;
}

static void stealer_thread(void) {
  int h = dq_head;
  int t = dq_tail;
  __CPROVER_fence("RRfence", "RWfence"); /* ACQUIRE load of dt_p */
  if (t > h) {
    int item = dq_buf[h & (MAX_DQ - 1)];
    int won = 0;
    __CPROVER_atomic_begin();
    if (dq_head == h) {
      dq_head = h + 1;
      won = 1;
    }
    __CPROVER_atomic_end();
    if (won) {
      assert(item != 0);
    }
  }
}

/* --- Subprotocol A2: Steal Wakeup Gating --- */
static void check_steal_wakeup_gate(void) {
  int avail = nondet_int();
  int searching = nondet_int();
  __CPROVER_assume(avail >= 1 && avail <= 4);
  __CPROVER_assume(searching >= 0 && searching <= 2);

#if MUTANT == 3
  int wake = 1; /* BUG: unconditional wakeup even when avail == 1 */
#else
  int wake = (avail > 1 && searching == 0) ? 1 : 0;
#endif

  if (avail == 1) {
    assert(wake == 0);
  }
  if (avail > 1 && searching == 0) {
    assert(wake == 1);
  }
}

/* --- Subprotocol B: Fused Single-Barrier fk_pool Pop-Swap & Rollback --- */
static void check_pool_swap(void) {
  /* Initial state: pool has [old_fk=1 -> pool_nxt=2], plen=2, rxf=0, lifo=3 */
  int rxf = 0;
  int pool_head = 1;
  int pool_tail = 2;
  int plen = 2;

  int satb_active = nondet_int() ? 1 : 0;
  int lifo_nursery = nondet_int() ? 1 : 0;
  int tail_nursery = nondet_int() ? 1 : 0;
  int outcome = nondet_int();
  __CPROVER_assume(outcome >= 0 && outcome <= 3);

  /* Step 1: Write fk[1] = raw_k (nursery-proven fk -> SATB-only barrier) */
  int fk_in_nursery = 1;
  int satb_barrier_called = 0;
#if MUTANT == 7
  /* BUG: skip SATB barrier on fk[1] even when satb_active == 1 */
  satb_barrier_called = 0;
#else
  if (satb_active) satb_barrier_called = 1;
#endif
  if (satb_active) {
    assert(satb_barrier_called == 1);
  }
  assert(fk_in_nursery == 1);

  /* Step 2: CAS old_fk (1) into rxf with deferred pool pop */
  int old_fk = pool_head;
  int saved_pnxt = pool_tail;
  int saved_plen = plen;
  rxf = old_fk; /* CAS succeeded */

  if (outcome == 0 || outcome == 1) {
    /* ok_park == 1: execute FIBER_FK_SWAP_POOL_AND_TRY_ONESHOT_RETURN */
    int ffk_phead = saved_pnxt;
    int ffk_plen = saved_plen - 1;
    int recycled = (ffk_plen < 64 && lifo_nursery) ? 1 : 0;
    if (recycled) {
      if (ffk_phead != 0 && !tail_nursery) {
        ffk_phead = 0;
        ffk_plen = 0;
      }
      pool_head = 3; /* lifo0 */
      pool_tail = ffk_phead;
      plen = ffk_plen + 1;
    } else {
#if MUTANT == 5
      /* BUG: forget to commit deferred pop when lifo0 is mature! */
#else
      pool_head = ffk_phead;
      pool_tail = 0;
      plen = ffk_plen;
#endif
    }

    if (outcome == 1) {
      /* Oneshot return declined -> exact rollback */
      if (recycled) {
#if MUTANT == 4
        /* BUG: restore old_fk instead of ffk_phead! */
        pool_head = old_fk;
        pool_tail = ffk_phead;
        plen = ffk_plen + 1;
#else
        pool_head = ffk_phead;
        pool_tail = 0;
        plen = ffk_plen;
#endif
      }
    }
  } else {
    /* Dekker cancel race: commit deferred pop BEFORE exchange(rxf, 0) */
#if MUTANT == 6
    /* BUG: skip committing deferred pop on cancel race! */
#else
    pool_head = saved_pnxt;
    pool_tail = 0;
    plen = saved_plen - 1;
#endif
    /* outcome == 2: exchange got old_fk back (caller wakes with RETRY);
       outcome == 3: sender already claimed old_fk (rxf was 0) */
    rxf = (outcome == 2) ? 0 : 1; /* if sender claimed, old_fk is still owned by sender! */
  }

  /* Ownership invariant: parked/claimed old_fk (1) is NEVER aliased in pool */
  if (rxf != 0) {
    assert(pool_head != old_fk);
    assert(pool_tail != old_fk);
  }
  /* Exact length invariant */
  int exact_len = (pool_head == 0) ? 0 : ((pool_tail == 0) ? 1 : 2);
  assert(plen == exact_len);
}

/* --- Subprotocol C: UDP IPv4 Peer-Cache Fast Path --- */
static void check_udp_peer_cache(void) {
  int pkt_af = nondet_int() ? 4 : 6;
  int cache_af = nondet_int();
  __CPROVER_assume(cache_af == 0 || cache_af == 4 || cache_af == 6);
  int ip_eq = nondet_int() ? 1 : 0;

#if MUTANT == 8
  /* BUG: skip pkt_af == 4 check! */
  int hit = (cache_af == 4 && ip_eq) ? 1 : 0;
#else
  int hit = (pkt_af == 4 && cache_af == 4 && ip_eq) ? 1 : 0;
#endif

  if (hit) {
    assert(pkt_af == 4 && cache_af == 4 && ip_eq == 1);
  }
  if (pkt_af == 6) {
    assert(hit == 0);
  }
}

int main(void) {
  int want_direct = nondet_int() ? 1 : 0;
  int slow_n = nondet_int() ? 1 : 0;
  int orig_lifo = (want_direct) ? 0 : (nondet_int() ? 5 : 0);
  int nev = nondet_int();
  __CPROVER_assume(nev >= 1 && nev <= 3);

  ctx_lifo = orig_lifo;

  __CPROVER_ASYNC_1: stealer_thread();
  batch_producer(want_direct, slow_n, orig_lifo, nev);

  check_steal_wakeup_gate();
  check_pool_swap();
  check_udp_peer_cache();
  return 0;
}
