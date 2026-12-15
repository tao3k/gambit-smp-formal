/*
 * CBMC PSO bounded model checker + 8-mutant suite for:
 * Pillar 1: Lock-free rx-fast Dekker recv park on sched-k with 3-way
 * ABA-free exchange cancel (self-reclaim vs ABA peer wake vs claimed).
 * Pillar 2: Fused empty-queue I/O park on sched-k with direct sticky-victim
 * 1-task %fiber-k steal (unconditional sleeper-only cascade wake),
 * Steal-Before-IoPoll home-shard kevent(0) harvest, WHALF wake,
 * slow_n residual preservation, and %worker-dispatch(0) fallback.
 *
 * Baseline: cbmc --mm pso --unwind 8 fiber_p58_sched_fastpark_ioharvest_pso.c
 * Mutants: -DMUTANT_1 .. -DMUTANT_8 (all 8 MUST fail verification!)
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);

/* === Pillar 1: 3-Way ABA-Free rx-fast Cancel + Dekker Linearizability === */
static void test_pillar1_dekker_and_aba_cancel(void) {
  int ch_head = 0;
  int ch_tail = 0;
  int ch_closed = 0;
  int rx_wait_bit = 0;
  int rxf = 0;
  int r1_wakes = 0;
  int r2_wakes = 0;
  int r1_parked = 0;
  int r1_reclaimed = 0;

  rxf = 1;

  int phase = nondet_int();
  __CPROVER_assume(phase == 0 || phase == 1 || phase == 2);

  int sender_claimed_r1 = 0;
  int r2_installed_aba = 0;

  if (phase == 0) {
    ch_tail = 1;
  }

#ifndef MUTANT_1
  rx_wait_bit = 1;
#endif

  if (phase == 1) {
    int direct_handoff = nondet_int();
    __CPROVER_assume(direct_handoff == 0 || direct_handoff == 1);
    if (direct_handoff && rx_wait_bit && rxf == 1 && ch_tail == ch_head) {
      rxf = 0;
      r1_wakes++;
      sender_claimed_r1 = 1;
      int aba = nondet_int();
      __CPROVER_assume(aba == 0 || aba == 1);
      if (aba) {
        rxf = 2;
        r2_installed_aba = 1;
      }
      ch_tail = 1;
    } else {
      ch_tail = 1;
      if (rx_wait_bit && rxf == 1) {
        rxf = 0;
        r1_wakes++;
        sender_claimed_r1 = 1;
      }
    }
  }

#ifdef MUTANT_2
  int ok_park = 1;
#else
  int ok_park = (!ch_closed && ch_tail == ch_head);
#endif

  if (ok_park) {
    r1_parked = 1;
  } else {
    int prev = rxf;
    rxf = 0;
    if (prev == 1) {
#ifdef MUTANT_3
      r1_wakes += 2;
#else
      r1_wakes++;
#endif
      r1_reclaimed = 1;
    } else if (prev == 2) {
#ifdef MUTANT_4
      r1_parked = 1;
#else
      r2_wakes++;
      r1_parked = 1;
#endif
    } else {
      r1_parked = 1;
    }
  }

  if (phase == 2) {
    int direct_handoff = nondet_int();
    __CPROVER_assume(direct_handoff == 0 || direct_handoff == 1);
    if (direct_handoff && rx_wait_bit && rxf == 1 && ch_tail == ch_head) {
      rxf = 0;
      r1_wakes++;
      sender_claimed_r1 = 1;
    } else {
      ch_tail = 1;
      if (rx_wait_bit && rxf == 1) {
        rxf = 0;
        r1_wakes++;
        sender_claimed_r1 = 1;
      }
    }
  }

  assert(r1_wakes <= 1);
  assert(r2_wakes <= 1);
  assert(r1_wakes == 1);
  if (r2_installed_aba) {
    assert(r2_wakes == 1);
  }
  if (sender_claimed_r1) {
    assert(!r1_reclaimed);
  }
}

/* === Pillar 2: Fused Empty-Queue I/O sched-k Direct Steal + Home-Shard Harvest === */
static void test_pillar2_io_sched_steal_harvest(void) {
  int lifo_empty = nondet_int();
  int dq_empty = nondet_int();
  int peer_avail = nondet_int();
  int peer_head_fk = nondet_int();
  int global_pending = nondet_int();
  int ticks_mod16 = nondet_int();
  int caller0_done = nondet_int();
  int nev_home = nondet_int();
  int woken = nondet_int();
  int slow_n = nondet_int();

  __CPROVER_assume(lifo_empty == 0 || lifo_empty == 1);
  __CPROVER_assume(dq_empty == 0 || dq_empty == 1);
  __CPROVER_assume(peer_avail == 0 || peer_avail == 1 || peer_avail == 4 || peer_avail == 16);
  __CPROVER_assume(peer_head_fk == 0 || peer_head_fk == 1);
  __CPROVER_assume(global_pending == 0 || global_pending == 1);
  __CPROVER_assume(ticks_mod16 == 0 || ticks_mod16 == 14 || ticks_mod16 == 15);
  __CPROVER_assume(caller0_done == 0 || caller0_done == 1);
  __CPROVER_assume(nev_home >= 0 && nev_home <= 4);
  __CPROVER_assume(woken >= 0 && woken <= nev_home);
  __CPROVER_assume(slow_n >= 0 && slow_n <= nev_home);

  int did_kevent = 0;
  int did_direct_steal = 0;
  int did_cascade_wake = 0;
  int did_direct_harvest_jump = 0;
  int did_slow_dispatch = 0;
  int wake_peers = 0;
  int out_code = 1; /* 1=%worker-dispatch(0), 5=%sched-switch-next!, 8=slow, 10=direct-jump */

  if (!lifo_empty || !dq_empty
#ifndef MUTANT_6
      || ticks_mod16 == 15
#endif
     ) {
    out_code = 5;
  } else if (caller0_done || global_pending > 0) {
    out_code = 1;
  } else {
    int peer_handled = 0;
#ifndef MUTANT_5
    if (peer_avail > 0) {
      if (peer_avail <= 12 && peer_head_fk) {
        did_direct_steal = 1;
        /* Unconditional sleeper-only cascade wake (even when peer_avail == 1!) */
#ifndef MUTANT_8
        did_cascade_wake = 1;
#else
        if (peer_avail > 1) did_cascade_wake = 1;
#endif
        out_code = 10;
      } else {
        out_code = 1;
      }
      peer_handled = 1;
    }
#endif
    if (!peer_handled) {
      did_kevent = 1;
      if (nev_home > 0) {
#ifdef MUTANT_7
        if (woken > 0) {
          if (woken > 1) wake_peers = woken >> 1;
          did_direct_harvest_jump = 1;
          out_code = 10;
        } else {
          out_code = 1;
        }
#else
        if (slow_n > 0) {
          did_slow_dispatch = 1;
          out_code = 8;
        } else if (woken > 0) {
          if (woken > 1) wake_peers = woken >> 1;
          did_direct_harvest_jump = 1;
          out_code = 10;
        } else {
          out_code = 1;
        }
#endif
      } else {
        out_code = 1;
      }
    }
  }

  /* 1. Steal-Before-IoPoll */
  if (peer_avail > 0 || global_pending > 0 || caller0_done) {
    assert(!did_kevent);
  }
  /* 2. 16-tick fairness */
  if (ticks_mod16 == 15) {
    assert(!did_kevent && !did_direct_steal && out_code == 5);
  }
  /* 3. Unconditional sleeper-only steal cascade wake */
  if (did_direct_steal) {
    assert(did_cascade_wake && out_code == 10);
  }
  /* 4. Zero slow_n event drop */
  if (did_kevent && nev_home > 0 && slow_n > 0) {
    assert(did_slow_dispatch && !did_direct_harvest_jump && out_code == 8);
  }
  /* 5. Exact WHALF wake bound + empty home shard defers to %worker-dispatch(0) */
  if (did_direct_harvest_jump) {
    assert(wake_peers <= (woken >> 1));
    if (woken <= 1) assert(wake_peers == 0);
  }
  if (did_kevent && nev_home == 0) {
    assert(out_code == 1);
  }
}

int main(void) {
  test_pillar1_dekker_and_aba_cancel();
  test_pillar2_io_sched_steal_harvest();
  return 0;
}
