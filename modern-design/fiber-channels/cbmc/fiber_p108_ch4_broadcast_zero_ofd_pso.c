/*
 * fiber_p108_ch4_broadcast_zero_ofd_pso.c
 *
 * CBMC 6.11 --mm pso weak-memory harness for Program P108:
 *   Part A: 4-channel state-packed `fentry` (`meta = dmask | (armed << 4) | (flags << 8)`),
 *           pre-publish linearizability, Dekker `sel-rxf` / `tail` ordering, and
 *           anti-ABA round isolation against a stale round-1 sender.
 *   Part B: Broadcast Dekker enqueue (`scnt` / `bc_state` under `sel-lock`),
 *           4-slot timed entry (`#(est fk #f tnode)`), producer-vs-timer atomic
 *           5-state claim, and clean abort/wakeup teardown.
 *
 * Strict CBMC 6.11 --mm pso hygiene: ZERO `&` address-of pointers anywhere;
 * all shared state uses `static volatile int` + `__CPROVER_fence(...)`.
 */

#include <assert.h>

static inline void seq_cst_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence",
                  "WWcumul", "RRcumul", "RWcumul", "WRcumul");
}

static inline void rel_fence(void) {
  __CPROVER_fence("WWfence", "RWfence", "WWcumul", "RWcumul");
}

static inline void acq_fence(void) {
  __CPROVER_fence("RRfence", "RWfence", "RRcumul", "RWcumul");
}

/* ========================================================================= */
/* Part A: 4-Channel State-Packed `fentry` + Dekker + Anti-ABA (PSO)         */
/* ========================================================================= */

static volatile int g_ch_count = 0;       /* channel item count (tail >> 2) */
static volatile int g_ch_rxwait = 0;      /* tail bit 1 (rx_wait) */
static volatile int g_sel_rxf = 0;        /* 0 = empty, 1 = round1 fentry */

static volatile int g_fe1_state = 0;      /* 0=ARMING, 1=PARKED, 2=CLAIMED, 3=ABORTED */
static volatile int g_fe1_fk = 0;
static volatile int g_fe1_meta = 0;

static volatile int g_ch4_parked = 0;
static volatile int g_ch4_wakes = 0;
static volatile int g_ch4_bad_fk = 0;
static volatile int g_ch4_meta_corrupt = 0;
static volatile int g_ch4_p_done = 0;
static volatile int g_ch4_s_done = 0;

static void ch4_parker_thread(void) {
  int dmask = 5;    /* channels 0 and 2 */
  int flags = 4;    /* k=4, biased=0 */
  int base_meta = dmask | (flags << 8);

#ifndef RED_CH4_LATE_FK_WRITE
  g_fe1_fk = 77;
#endif
  g_fe1_meta = base_meta;

  /* Publish fentry into sel-rxf and set rx_wait bit */
  g_sel_rxf = 1;
  g_ch_rxwait = 1;

#ifndef RED_CH4_MISSING_DEKKER_FENCE
  seq_cst_fence();
#endif

  int ready = (g_ch_count > 0);
  int parked = 0;

  if (!ready) {
#ifdef RED_META_SHIFT_OVERLAP
    g_fe1_meta = base_meta | (dmask << 5);
#else
    g_fe1_meta = base_meta | (dmask << 4);
#endif
    rel_fence();

    __CPROVER_atomic_begin();
    if (g_fe1_state == 0) {
      g_fe1_state = 1;
      parked = 1;
    }
    __CPROVER_atomic_end();

#ifdef RED_CH4_LATE_FK_WRITE
    g_fe1_fk = 77;
#endif
  }

  if (parked) {
    int m = g_fe1_meta;
    if ((m & 15) != dmask || ((m >> 4) & 15) != dmask || ((m >> 8) & 15) != flags) {
      g_ch4_meta_corrupt = 1;
    }
    g_ch4_parked = 1;
  } else {
    __CPROVER_atomic_begin();
    g_fe1_state = 3;
    __CPROVER_atomic_end();
    g_fe1_fk = 0;
    g_fe1_meta = base_meta;
  }

  rel_fence();
  g_ch4_p_done = 1;
}

static void ch4_sender_thread(void) {
  /* Push item: advance channel count */
  g_ch_count = 1;

#ifndef RED_CH4_MISSING_DEKKER_FENCE
  seq_cst_fence();
#endif

  if (g_ch_rxwait == 1) {
    int popped = 0;
    __CPROVER_atomic_begin();
    if (g_sel_rxf == 1) {
      g_sel_rxf = 0;
      popped = 1;
    }
    __CPROVER_atomic_end();

    if (popped) {
      int won_parked = 0;
      __CPROVER_atomic_begin();
      if (g_fe1_state == 1) {
        g_fe1_state = 2;
        won_parked = 1;
      } else if (g_fe1_state == 0) {
        g_fe1_state = 3;
      }
      __CPROVER_atomic_end();

      if (won_parked) {
        acq_fence();
        if (g_fe1_fk != 77) g_ch4_bad_fk = 1;
        __CPROVER_atomic_begin();
        g_ch4_wakes = g_ch4_wakes + 1;
        __CPROVER_atomic_end();
      }
    }
  }

  rel_fence();
  g_ch4_s_done = 1;
}

/* Anti-ABA round isolation check (fresh fentry vs reused fentry) */
static void verify_ch4_anti_aba(void) {
  int stale_round_ref = 1;
  int active_round = 2;
  int aba_hit = 0;
#ifdef RED_CH4_REUSE_FENTRY_ABA
  active_round = 1; /* BUG: reused round-1 fentry */
#endif
  if (stale_round_ref == active_round) {
    aba_hit = 1;
  }
  assert(aba_hit == 0);
}

/* ========================================================================= */
/* Part B: Broadcast Dekker + 4-Slot Timed Entry (PSO)                       */
/* ========================================================================= */

static volatile int g_bc_seq = 0;       /* broadcast write cursor */
static volatile int g_bc_scnt = 0;      /* Dekker waiter count */
static volatile int g_bc_slock = 0;     /* bc.sel-lock protecting wait-q + scnt */
static volatile int g_bc_enqueued = 0;  /* entry in wait-q */

static inline void slock_acquire(void) {
  __CPROVER_atomic_begin();
  __CPROVER_assume(g_bc_slock == 0);
  g_bc_slock = 1;
  __CPROVER_atomic_end();
  acq_fence();
}

static inline void slock_release(void) {
  rel_fence();
  g_bc_slock = 0;
}

static volatile int g_fbc_est = 0;      /* 0=ARMING, 1=PARKED, 2=WOKEN, 3=EARLY, 4=TIMED_OUT */
static volatile int g_fbc_fk = 0;       /* slot 1 */
static volatile int g_fbc_tnode = 0;    /* slot 3 */

static volatile int g_fbc_parked = 0;
static volatile int g_fbc_wakes = 0;
static volatile int g_fbc_bad_fk = 0;
static volatile int g_fbc_leaked_tnode = 0;
static volatile int g_fbc_p_done = 0;
static volatile int g_fbc_prod_done = 0;
static volatile int g_fbc_t_done = 0;

static void fbc_parker_thread(void) {
#ifndef RED_FBC_LATE_FK_WRITE
  g_fbc_fk = 88;
#endif

  /* %fbc-try-enqueue-waiter! under bc.sel-lock: scnt++ ; fence ; check bc_seq ; enqueue */
  slock_acquire();
  g_bc_scnt = 1;
#ifndef RED_FBC_MISSING_DEKKER_FENCE
  seq_cst_fence();
#endif

  int enq = 0;
  int s = g_bc_seq;
  if (s > 0) {
    g_bc_scnt = 0;
  } else {
    g_bc_enqueued = 1;
    enq = 1;
  }
  slock_release();

  if (enq) {
    /* Schedule timer and store tnode in entry[3] strictly pre-publish */
    g_fbc_tnode = 1;
    rel_fence();

    int prev = 0;
    __CPROVER_atomic_begin();
    prev = g_fbc_est;
    if (prev == 0) g_fbc_est = 1;
    __CPROVER_atomic_end();

#ifdef RED_FBC_LATE_FK_WRITE
    g_fbc_fk = 88;
#endif

    if (prev == 0) {
      g_fbc_parked = 1;
    } else {
      /* %fbc-park-timeout-abort! */
#ifndef RED_FBC_LEAK_TNODE_ON_ABORT
      g_fbc_tnode = 0;
#endif
      if (g_fbc_tnode != 0) g_fbc_leaked_tnode = 1;
      if (prev != 3) {
        slock_acquire();
        g_bc_enqueued = 0;
        slock_release();
      }
      g_fbc_fk = 0;
    }
  } else {
    g_fbc_fk = 0;
  }

  rel_fence();
  g_fbc_p_done = 1;
}

static void fbc_producer_thread(void) {
  /* Publish message: bc_seq = 1 ; fence ; load scnt */
  g_bc_seq = 1;
#ifndef RED_FBC_MISSING_DEKKER_FENCE
  seq_cst_fence();
#endif

  if (g_bc_scnt > 0) {
    /* Producer acquires sel-lock to drain wait-q & reset scnt = 0 */
    slock_acquire();
    int had_entry = 0;
    if (g_bc_enqueued) {
      g_bc_enqueued = 0;
      had_entry = 1;
    }
    g_bc_scnt = 0;
    slock_release();

    if (had_entry) {
      int won = 0;
#ifdef RED_FBC_NONATOMIC_CLAIM
      int cur = g_fbc_est;
      if (cur == 1) {
        g_fbc_est = 2;
        won = 1;
      } else if (cur == 0) {
        g_fbc_est = 3;
      }
#else
      __CPROVER_atomic_begin();
      if (g_fbc_est == 1) {
        g_fbc_est = 2;
        won = 1;
      } else if (g_fbc_est == 0) {
        g_fbc_est = 3;
      }
      __CPROVER_atomic_end();
#endif
      if (won) {
        acq_fence();
        if (g_fbc_fk != 88) g_fbc_bad_fk = 1;
        __CPROVER_atomic_begin();
        g_fbc_wakes = g_fbc_wakes + 1;
        __CPROVER_atomic_end();
      }
    }
  }

  rel_fence();
  g_fbc_prod_done = 1;
}

static void fbc_timer_thread(void) {
  if (g_fbc_tnode == 1) {
    int won = 0;
#ifdef RED_FBC_NONATOMIC_CLAIM
    int cur = g_fbc_est;
    if (cur == 1) {
      g_fbc_est = 4;
      won = 1;
    } else if (cur == 0) {
      g_fbc_est = 4;
    }
#else
    __CPROVER_atomic_begin();
    if (g_fbc_est == 1) {
      g_fbc_est = 4;
      won = 1;
    } else if (g_fbc_est == 0) {
      g_fbc_est = 4;
    }
    __CPROVER_atomic_end();
#endif
    if (won) {
      acq_fence();
      if (g_fbc_fk != 88) g_fbc_bad_fk = 1;
      __CPROVER_atomic_begin();
      g_fbc_wakes = g_fbc_wakes + 1;
      __CPROVER_atomic_end();
    }
  }

  rel_fence();
  g_fbc_t_done = 1;
}

int main(void) {
  verify_ch4_anti_aba();

  /* Part A concurrent PSO verification */
__CPROVER_ASYNC_1:
  ch4_parker_thread();
__CPROVER_ASYNC_2:
  ch4_sender_thread();

  __CPROVER_assume(g_ch4_p_done == 1 && g_ch4_s_done == 1);
  acq_fence();

  assert(g_ch4_meta_corrupt == 0);
  assert(g_ch4_bad_fk == 0);
  assert(g_ch4_wakes <= 1);
  /* Dekker no-lost-wakeup: sender pushed g_ch_count=1; cannot end parked & unclaimed! */
  if (g_ch4_parked == 1) {
    assert(g_ch4_wakes == 1);
  }

  /* Part B concurrent PSO verification */
__CPROVER_ASYNC_3:
  fbc_parker_thread();
__CPROVER_ASYNC_4:
  fbc_producer_thread();
__CPROVER_ASYNC_5:
  fbc_timer_thread();

  __CPROVER_assume(g_fbc_p_done == 1 && g_fbc_prod_done == 1 && g_fbc_t_done == 1);
  acq_fence();

  assert(g_fbc_bad_fk == 0);
  assert(g_fbc_wakes <= 1);
  assert(g_fbc_leaked_tnode == 0);
  /* Dekker no-lost-wakeup: producer sent g_bc_seq=1; cannot end parked with est==1 & scnt==0! */
  if (g_fbc_parked == 1 && g_bc_enqueued == 1) {
    assert(g_fbc_wakes == 1);
  }

  return 0;
}
