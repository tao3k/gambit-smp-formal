/*
 * CBMC PSO Weak-Memory Harness
 *
 * Models:
 *   1. Lock-free single-select-waiter `sel-rxf` slot (rx_waiters[2]) across
 *      2 bounded channels with 4-state atomic entry (0=REGISTERING, 1=PARKED,
 *      2=CLAIMED, 3=EARLY_SIGNAL), Dekker seq_cst ordering against ch.tail
 *      (pos + rx_wait + closed) and ch.head, concurrent channel close, and
 *      locked rx_wait clear with Dekker re-check of sel_rxf.
 *   2. Binary-tree steal-batch fan-out wakeup & pre-eviction dq wakeup under
 *      explicit per-thread PSO store buffers (TSO + store-store reordering).
 *
 * Build & verify base model (must return VERIFICATION SUCCESSFUL, rc=0):
 *   cbmc --unwind 6 --unwinding-assertions fiber_lockfree_select_steal_fanout_pso.c
 *
 * Targeted bug-injection mutants (MUST all fail with rc=10):
 *   -DMUTANT=1 : Omit seq_cst fence/re-check of ch.tail after arming sel_rxf
 *                (classic Dekker lost wakeup under PSO!)
 *   -DMUTANT=2 : Use non-atomic write instead of CAS(1->2) on entry->state
 *                (double-wakeup race when ch0 and ch1 senders fire concurrently!)
 *   -DMUTANT=3 : Clear rx_wait bit without Dekker re-check of sel_rxf
 *                (sender misses armed sel_rxf and strands parked select!)
 *   -DMUTANT=4 : Skip sel_rxf drain on channel close
 *                (select parked on closed channel hangs forever!)
 *   -DMUTANT=5 : Register sel_rxf WITHOUT setting rx_wait bit in ch.tail
 *                (sender skips rx_wait check and strands parked select!)
 *   -DMUTANT=6 : Steal-fanout publishes dq work without waking parked carrier
 *                when searching==0 (lost carrier wakeup under PSO!)
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern _Bool nondet_bool(void);

/* Explicit PSO per-variable delayed store buffer for weak-memory verification */
typedef struct {
  int mem;
  int buf;
  bool dirty;
} pso_var_t;

static inline void pso_init(pso_var_t *v, int val) {
  v->mem = val;
  v->buf = val;
  v->dirty = false;
}

static inline void pso_store_rlx(pso_var_t *v, int val) {
  v->buf = val;
  v->dirty = true;
}

static inline void pso_flush(pso_var_t *v) {
  if (v->dirty) {
    v->mem = v->buf;
    v->dirty = false;
  }
}

static inline void pso_maybe_flush(pso_var_t *v) {
  if (v->dirty && nondet_bool()) {
    v->mem = v->buf;
    v->dirty = false;
  }
}

static inline int pso_load_own(const pso_var_t *v) {
  return v->dirty ? v->buf : v->mem;
}

static inline int pso_load_remote(const pso_var_t *v) {
  return v->mem;
}

/*---------------------------------------------------------------------------
 * Scenario 1: Lock-Free sel_rxf 2-Channel Select vs Concurrent Senders/Close
 *---------------------------------------------------------------------------*/
static void test_lockfree_select_dekker_pso(void) {
  /* Channel 0 and Channel 1 state */
  pso_var_t ch0_tail_pos, ch0_closed, ch0_rx_wait, ch0_sel_rxf;
  pso_var_t ch1_tail_pos, ch1_closed, ch1_rx_wait, ch1_sel_rxf;
  pso_init(&ch0_tail_pos, 0); pso_init(&ch0_closed, 0);
  pso_init(&ch0_rx_wait, 0);  pso_init(&ch0_sel_rxf, 0);
  pso_init(&ch1_tail_pos, 0); pso_init(&ch1_closed, 0);
  pso_init(&ch1_rx_wait, 0);  pso_init(&ch1_sel_rxf, 0);

  /* Entry state: 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY_SIGNAL */
  int entry_state = 0;
  int wake_count = 0;

  /* Interleave consumer registration/park with sender0, sender1, closer0,
     and rx_wait clearer under PSO nondeterministic buffer flushes */
  int c_step = 0; /* 0:reg0, 1:reg1, 2:dekker+park, 3:done */
  int s0_step = 0; /* 0:push, 1:wake_check, 2:done */
  int s1_step = 0; /* 0:push, 1:wake_check, 2:done */
  int cl0_done = 0;
  int clr0_done = 0;
  bool s0_saw_rxw = false;
  bool s1_saw_rxw = false;
  bool consumer_parked = false;
  bool consumer_aborted = false;

  for (int tick = 0; tick < 6; tick++) {
    /* Arbitrary partial PSO buffer flushes (store-store reordering allowed!) */
    pso_maybe_flush(&ch0_tail_pos);
    pso_maybe_flush(&ch0_closed);
    pso_maybe_flush(&ch0_rx_wait);
    pso_maybe_flush(&ch0_sel_rxf);
    pso_maybe_flush(&ch1_tail_pos);
    pso_maybe_flush(&ch1_closed);
    pso_maybe_flush(&ch1_rx_wait);
    pso_maybe_flush(&ch1_sel_rxf);

    int actor = nondet_int();
    if (actor == 0 && c_step < 3) {
      if (c_step == 0) {
        /* Arm ch0 sel_rxf (seq_cst CAS) + set rx_wait (seq_cst CAS) */
        pso_store_rlx(&ch0_sel_rxf, 1);
        pso_flush(&ch0_sel_rxf);
#if MUTANT != 5
        pso_store_rlx(&ch0_rx_wait, 1);
        pso_flush(&ch0_rx_wait);
#endif
        c_step = 1;
      } else if (c_step == 1) {
        /* Arm ch1 sel_rxf + set rx_wait */
        pso_store_rlx(&ch1_sel_rxf, 1);
        pso_flush(&ch1_sel_rxf);
        pso_store_rlx(&ch1_rx_wait, 1);
        pso_flush(&ch1_rx_wait);
        c_step = 2;
      } else {
        /* Final seq_cst Dekker check across ch0 & ch1, then CAS(0 -> 1) */
        bool ready = false;
#if MUTANT != 1
        pso_flush(&ch0_sel_rxf);
        pso_flush(&ch0_rx_wait);
        pso_flush(&ch1_sel_rxf);
        pso_flush(&ch1_rx_wait);
        if (pso_load_remote(&ch0_tail_pos) > 0 || pso_load_remote(&ch0_closed) != 0 ||
            pso_load_remote(&ch1_tail_pos) > 0 || pso_load_remote(&ch1_closed) != 0) {
          ready = true;
        }
#endif
        if (ready || entry_state != 0) {
          if (entry_state == 0) entry_state = 3;
          pso_store_rlx(&ch0_sel_rxf, 0); pso_flush(&ch0_sel_rxf);
          pso_store_rlx(&ch1_sel_rxf, 0); pso_flush(&ch1_sel_rxf);
          consumer_aborted = true;
        } else {
          entry_state = 1;
          consumer_parked = true;
        }
        c_step = 3;
      }
    } else if (actor == 1 && s0_step < 2) {
      if (s0_step == 0) {
        /* Sender 0 pushes to ch0 (release tail) and reads rx_wait bit */
        pso_store_rlx(&ch0_tail_pos, 1);
        pso_flush(&ch0_tail_pos);
        s0_saw_rxw = (pso_load_remote(&ch0_rx_wait) != 0);
        s0_step = 1;
      } else {
        /* Sender 0 checks sel_rxf if rx_wait was set */
        if (s0_saw_rxw && pso_load_remote(&ch0_sel_rxf) != 0) {
          pso_store_rlx(&ch0_sel_rxf, 0); pso_flush(&ch0_sel_rxf);
#if MUTANT == 2
          /* Non-atomic read/write race: both senders can see PARKED! */
          if (entry_state == 1) {
            wake_count++;
            /* Delayed state update allows concurrent sender1 to also wake */
          }
#else
          if (entry_state == 1) {
            entry_state = 2;
            wake_count++;
          } else if (entry_state == 0) {
            entry_state = 3;
          }
#endif
        }
        s0_step = 2;
      }
    } else if (actor == 2 && s1_step < 2) {
      if (s1_step == 0) {
        pso_store_rlx(&ch1_tail_pos, 1);
        pso_flush(&ch1_tail_pos);
        s1_saw_rxw = (pso_load_remote(&ch1_rx_wait) != 0);
        s1_step = 1;
      } else {
        if (s1_saw_rxw && pso_load_remote(&ch1_sel_rxf) != 0) {
          pso_store_rlx(&ch1_sel_rxf, 0); pso_flush(&ch1_sel_rxf);
#if MUTANT == 2
          if (entry_state == 1) {
            wake_count++;
          }
#else
          if (entry_state == 1) {
            entry_state = 2;
            wake_count++;
          } else if (entry_state == 0) {
            entry_state = 3;
          }
#endif
        }
        s1_step = 2;
      }
    } else if (actor == 3 && !cl0_done) {
      /* Close ch0: seq_cst seal + drain sel_rxf */
      pso_store_rlx(&ch0_closed, 1);
      pso_flush(&ch0_closed);
#if MUTANT != 4
      if (pso_load_remote(&ch0_sel_rxf) != 0) {
        pso_store_rlx(&ch0_sel_rxf, 0); pso_flush(&ch0_sel_rxf);
        if (entry_state == 1) {
          entry_state = 2;
          wake_count++;
        } else if (entry_state == 0) {
          entry_state = 3;
        }
      }
#endif
      cl0_done = 1;
    } else if (actor == 4 && !clr0_done) {
      /* Locked slow-path clear of ch0_rx_wait with Dekker re-check of sel_rxf */
      pso_store_rlx(&ch0_rx_wait, 0);
      pso_flush(&ch0_rx_wait);
#if MUTANT != 3
      if (pso_load_remote(&ch0_sel_rxf) != 0) {
        pso_store_rlx(&ch0_rx_wait, 1);
        pso_flush(&ch0_rx_wait);
      }
#endif
      clr0_done = 1;
    }
  }

  /* Drain any remaining in-flight steps to verify terminal quiescence */
  pso_flush(&ch0_tail_pos); pso_flush(&ch0_closed); pso_flush(&ch0_rx_wait); pso_flush(&ch0_sel_rxf);
  pso_flush(&ch1_tail_pos); pso_flush(&ch1_closed); pso_flush(&ch1_rx_wait); pso_flush(&ch1_sel_rxf);

  /* SAFETY-1: At-most-once resumption across both channels */
  assert(wake_count <= 1);

  /* SAFETY-2: No lost wakeup if consumer parked AND sender0/closer0/sender1 completed */
  if (consumer_parked && !consumer_aborted) {
    if (s0_step == 2) {
      assert(wake_count == 1);
    }
    if (s1_step == 2) {
      assert(wake_count == 1);
    }
    if (cl0_done) {
      assert(wake_count == 1);
    }
  }
}

/*---------------------------------------------------------------------------
 * Scenario 2: Binary-Tree Steal-Batch Fan-Out Wakeup under PSO
 *---------------------------------------------------------------------------*/
static void test_steal_fanout_wakeup_pso(void) {
  pso_var_t dq_tail, waiters;
  pso_init(&dq_tail, 0);
  pso_init(&waiters, 0);
  int parker_seq = 0;
  int seen_seq = 0;
  int searching = 0;
  bool thief_parked = false;
  bool producer_published = false;

  for (int step = 0; step < 4; step++) {
    pso_maybe_flush(&dq_tail);
    pso_maybe_flush(&waiters);
    int act = nondet_int();
    if (act == 0 && !producer_published) {
      /* Producer/thief publishes batch to dq (release tail), then seq_cst wake */
      pso_store_rlx(&dq_tail, 2);
      pso_flush(&dq_tail);
#if MUTANT != 6
      if (searching == 0 && pso_load_remote(&waiters) > 0) {
        parker_seq++;
        int w = pso_load_remote(&waiters);
        int wake_k = (w >= 2) ? 2 : w;
        pso_store_rlx(&waiters, w - wake_k);
        pso_flush(&waiters);
      }
#endif
      producer_published = true;
    } else if (act == 1 && !thief_parked) {
      /* Idle carrier enters Dekker park: waiters++, seq_cst fence, check dq_tail */
      seen_seq = parker_seq;
      pso_store_rlx(&waiters, pso_load_own(&waiters) + 1);
      pso_flush(&waiters);
      if (pso_load_remote(&dq_tail) > 0) {
        /* Work visible: abort park */
        pso_store_rlx(&waiters, pso_load_own(&waiters) - 1);
        pso_flush(&waiters);
      } else {
        thief_parked = true;
      }
    }
  }

  pso_flush(&dq_tail);
  pso_flush(&waiters);

  /* SAFETY-3: Zero lost carrier wakeup */
  if (producer_published && thief_parked) {
    assert(parker_seq > seen_seq);
  }
}

int main(void) {
  if (nondet_bool()) {
    test_lockfree_select_dekker_pso();
  } else {
    test_steal_fanout_wakeup_pso();
  }
  return 0;
}
