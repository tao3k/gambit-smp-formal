/*
 * protocol (runtime / runtime):
 * CBMC 6.11 PSO model (--mm pso --unwind 8) for:
 * (A) Deferred fk_pool pop + FIBER_FK_SWAP_POOL_AND_TRY_ONESHOT_RETURN across
 * %io-park-edge-and-pop-c! and %io-park-edge-c-sched! (io/reactor.scm, io/park.scm)
 * (B) Single-loop 2-channel select Dekker + deferred pool swap (select-ch4.scm)
 * (C) Fused CAS(state, 0->1) + in-place reg_slots rollback in %io-sel-reg-tcp4-c! (io/tcp.scm)
 *
 * Compile-time mutants (all 8 MUST be killed by CBMC):
 * MUTANT=1: In %io-park-edge-c-sched!, skip committing deferred pop when hr != 10
 * MUTANT=2: In %io-park-edge-and-pop-c!, skip committing deferred pop when next_fk == 0
 * MUTANT=3: In select-ch4.scm, skip Loop 1's per-channel tail/head Dekker check
 * MUTANT=4: In select-ch4.scm, blindly store entry_state = 1 instead of CAS(0->1)
 * MUTANT=5: In select-ch4.scm, skip committing deferred pop when parked with no lifo
 * MUTANT=6: In %io-sel-reg-tcp4-c!, skip in-place reg_slots rollback when CAS(0->1) fails
 * MUTANT=7: In %io-sel-reg-tcp4-c!, skip sealing state = 3 on fallback (rc == -1)
 * MUTANT=8: In select-ch4.scm, elide SATB barrier on fk[1] when satb_active == 1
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

static int atomic_cas_seq(volatile int *p, int expected, int desired) {
  int prev;
  __CPROVER_atomic_begin();
  prev = *p;
  if (prev == expected) *p = desired;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  return prev;
}

static void atomic_store_seq(volatile int *p, int val) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  *p = val;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static int atomic_load_seq(volatile int *p) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  int v = *p;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  return v;
}

/* --- Subprotocol A: Deferred I/O Park Pool-Swap --- */
static void check_io_park_deferred_pool(void) {
  /* Path 0 = %io-park-edge-c-sched!, Path 1 = %io-park-edge-and-pop-c! */
  int path = nondet_int() ? 1 : 0;
  int rxf = 1; /* fk=1 parked in slot[6/7] */
  int pool_head = 1, pool_tail = 2, plen = 2;
  int saved_pnxt = pool_tail, saved_plen = plen;
  int tail_nursery = nondet_int() ? 1 : 0;
  int nxt_nursery = nondet_int() ? 1 : 0;
  int decline = nondet_int() ? 1 : 0;

  if (path == 0) {
    int hr = nondet_int() ? 10 : 9;
    int nxt_is_fk = nondet_int() ? 1 : 0;
    if (hr == 10 && nxt_is_fk) {
      int ffk_phead = saved_pnxt;
      int ffk_plen = saved_plen - 1;
      int recycled = (ffk_plen < 64 && nxt_nursery) ? 1 : 0;
      if (recycled) {
        if (ffk_phead != 0 && !tail_nursery) { ffk_phead = 0; ffk_plen = 0; }
        pool_head = 3; pool_tail = ffk_phead; plen = ffk_plen + 1;
      } else {
        pool_head = ffk_phead; pool_tail = 0; plen = ffk_plen;
      }
      if (decline && recycled) {
        pool_head = ffk_phead; pool_tail = 0; plen = ffk_plen;
      }
    } else {
#if MUTANT == 1
      /* BUG: forget to commit deferred pop when hr != 10! */
#else
      pool_head = saved_pnxt; pool_tail = 0; plen = saved_plen - 1;
#endif
    }
  } else {
    int next_fk = nondet_int() ? 3 : 0;
    if (next_fk != 0) {
      int ffk_phead = saved_pnxt;
      int ffk_plen = saved_plen - 1;
      int recycled = (ffk_plen < 64 && nxt_nursery) ? 1 : 0;
      if (recycled) {
        if (ffk_phead != 0 && !tail_nursery) { ffk_phead = 0; ffk_plen = 0; }
        pool_head = 3; pool_tail = ffk_phead; plen = ffk_plen + 1;
      } else {
        pool_head = ffk_phead; pool_tail = 0; plen = ffk_plen;
      }
      if (decline && recycled) {
        pool_head = ffk_phead; pool_tail = 0; plen = ffk_plen;
      }
    } else {
#if MUTANT == 2
      /* BUG: forget to commit deferred pop when next_fk == 0! */
#else
      pool_head = saved_pnxt; pool_tail = 0; plen = saved_plen - 1;
#endif
    }
  }

  assert(pool_head != rxf);
  assert(pool_tail != rxf);
  int exact_len = (pool_head == 0) ? 0 : ((pool_tail == 0) ? 1 : 2);
  assert(plen == exact_len);
}

/* --- Subprotocol B: Concurrent Single-Loop 2-Channel Select Dekker --- */
static volatile int ch_tail[2] = {0, 0};
static volatile int ch_sel_rxf[2] = {0, 0};
static volatile int sel_state = 0; /* 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL */
static volatile int sel_wakes = 0;
static volatile int rx_parked = 0;
static volatile int rx_done = 0;
static volatile int tx_done = 0;

static void ch4_sender_thread(int idx) {
  /* Push item then check sel_rxf with seq_cst */
  atomic_store_seq(&ch_tail[idx], 1);
  if (atomic_load_seq(&ch_sel_rxf[idx]) == 1) {
    if (atomic_cas_seq(&ch_sel_rxf[idx], 1, 0) == 1) {
      for (int t = 0; t < 3; t++) {
        int cur = atomic_load_seq(&sel_state);
        if (cur == 1) {
          if (atomic_cas_seq(&sel_state, 1, 2) == 1) {
            __CPROVER_atomic_begin();
            sel_wakes = sel_wakes + 1;
            __CPROVER_atomic_end();
            break;
          }
        } else if (cur == 0) {
          if (atomic_cas_seq(&sel_state, 0, 3) == 0) break;
        } else {
          break;
        }
      }
    }
  }
  tx_done = 1;
}

static void ch4_receiver_run(void) {
  int pool_head = 1, pool_tail = 2, plen = 2;
  int saved_pnxt = pool_tail, saved_plen = plen;
  int satb_active = nondet_int() ? 1 : 0;
  int satb_called = 0;
#if MUTANT == 8
  satb_called = 0; /* BUG: skip SATB barrier on fk[1]! */
#else
  if (satb_active) satb_called = 1;
#endif
  if (satb_active) assert(satb_called == 1);

  int armed = 0, aborted = 0;
  for (int i = 0; i < 2; i++) {
    if (atomic_cas_seq(&ch_sel_rxf[i], 0, 1) != 0) { aborted = 1; break; }
    armed |= (1 << i);
#if MUTANT == 3
    /* BUG: skip Loop 1 per-channel Dekker check! */
#else
    if (atomic_load_seq(&ch_tail[i]) > 0) { aborted = 1; break; }
#endif
  }

  int parked = 0;
  if (!aborted) {
#if MUTANT == 4
    /* BUG: blindly overwrite sel_state = 1 instead of CAS(0 -> 1)! */
    atomic_store_seq(&sel_state, 1);
    parked = 1;
#else
    if (atomic_cas_seq(&sel_state, 0, 1) == 0) {
      parked = 1;
    } else {
      aborted = 1;
    }
#endif
  }

  if (!parked) {
    atomic_store_seq(&sel_state, 3);
    for (int i = 0; i < 2; i++) {
      if (armed & (1 << i)) {
        (void)atomic_cas_seq(&ch_sel_rxf[i], 1, 0);
      }
    }
    /* Deferred pop untouched on abort! */
    assert(pool_head == 1 && plen == 2);
  } else {
    int has_lifo = nondet_int() ? 1 : 0;
    if (has_lifo) {
      pool_head = 3; pool_tail = saved_pnxt; plen = saved_plen;
    } else {
#if MUTANT == 5
      /* BUG: forget to commit deferred pop when no lifo! */
#else
      pool_head = saved_pnxt; pool_tail = 0; plen = saved_plen - 1;
#endif
    }
    assert(pool_head != 1 && pool_tail != 1);
    rx_parked = 1;
  }
  rx_done = 1;
}

/* --- Subprotocol C: Fused tcp4 Commit & In-Place Rollback --- */
static void check_tcp4_fused_reg(void) {
  int slot8[2] = {0, 0};
  int reg_slots[2];
  int reg_cnt = 0;
  int entry_state = 0;
  int rc = 1;

  int ev = nondet_int();
  __CPROVER_assume(ev >= 0 && ev <= 3);
  /* ev=0: all ok; ev=1: early signal before commit; ev=2: arm1 gen advanced; ev=3: arm1 unarmed */
  for (int i = 0; i < 2; i++) {
    if (i == 1 && ev == 3) { rc = -1; break; }
    slot8[i] = 1;
    if (i == 1 && ev == 2) {
      slot8[i] = 0;
      rc = 0;
      break;
    }
    reg_slots[reg_cnt++] = i;
  }

  if (ev == 1) entry_state = 3; /* simulated concurrent reactor early signal */

  if (rc == 1) {
    if (entry_state == 0) {
      entry_state = 1;
    } else {
      rc = 0;
    }
  }

  if (rc != 1) {
#if MUTANT == 7
    if (rc == 0) entry_state = 3; /* BUG: skip sealing state=3 on rc==-1 fallback! */
#else
    entry_state = 3;
#endif
#if MUTANT == 6
    if (ev != 1) {
      for (int j = 0; j < reg_cnt; j++) slot8[reg_slots[j]] = 0;
    }
#else
    for (int j = 0; j < reg_cnt; j++) slot8[reg_slots[j]] = 0;
#endif
  }

  if (rc != 1) {
    assert(entry_state == 3);
    assert(slot8[0] == 0 && slot8[1] == 0);
  } else {
    assert(entry_state == 1 && slot8[0] == 1 && slot8[1] == 1);
  }
}

int main(void) {
  check_io_park_deferred_pool();
  check_tcp4_fused_reg();

  int send_idx = nondet_int() ? 1 : 0;
  __CPROVER_ASYNC_1: ch4_sender_thread(send_idx);
  ch4_receiver_run();

  /* Wait until both finished before checking final Dekker postcondition */
  __CPROVER_assume(rx_done == 1 && tx_done == 1);
  assert(sel_wakes <= 1);
  if (rx_parked) {
    /* If receiver parked while sender pushed, sender MUST have woken receiver! */
    assert(sel_wakes == 1);
  }
  return 0;
}
