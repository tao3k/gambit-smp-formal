/*
 * Stage M26 (Phase C79): CBMC --mm pso Bounded Concurrency Proof for
 * SPSC Frozen-Producer Inline Refill, Inline Wait-Bit Clear Dekker Safety,
 * Fused Direct Send-Recv Exchange, and Lazy Token-Bucket Rate Limiter.
 *
 * Baseline: 0 failed assertions under PSO weak memory ordering.
 * Negative mutants (4/4 caught):
 *   -DMUTANT_SPSC_WAKE_BEFORE_PUSH
 *   -DMUTANT_INLINE_CLEAR_NO_DEKKER
 *   -DMUTANT_EXCHANGE_DROP_PAYLOAD
 *   -DMUTANT_RL_OVER_GRANT
 */

#include <assert.h>
#include <stdbool.h>

extern void __CPROVER_fence(const char *, const char *, const char *,
                            const char *, const char *, const char *);

static inline void pso_seq_cst_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RRcumul");
}

static inline void pso_release_fence(void) {
  __CPROVER_fence("WWfence", "RWfence", "WWcumul", "", "", "");
}

static inline void pso_acquire_fence(void) {
  __CPROVER_fence("RRfence", "RWfence", "RRcumul", "", "", "");
}

/* Scenario 1: SPSC frozen-producer inline refill publishes buf + tail + cached_head BEFORE waking producer */
static int s1_buf = 0;
static int s1_tail = 1;
static int s1_cached_head = 0;
static int s1_prod_woken = 0;
static int s1_prod_saw_tail = 0;
static int s1_prod_saw_buf = 0;
static int s1_t1 = 0;
static int s1_t2 = 0;

static void s1_consumer_inline_refill(void) {
#ifdef MUTANT_SPSC_WAKE_BEFORE_PUSH
  /* BUG: wakes producer BEFORE publishing buf & tail! */
  s1_prod_woken = 1;
  s1_buf = 55;
  s1_tail = 2;
  s1_cached_head = 1;
#else
  s1_buf = 55;
  s1_cached_head = 1;
  pso_release_fence();
  s1_tail = 2;
  pso_release_fence();
  s1_prod_woken = 1;
#endif
  pso_seq_cst_fence();
  s1_t1 = 1;
}

static void s1_producer_resume(void) {
  __CPROVER_assume(s1_prod_woken == 1);
  pso_acquire_fence();
  s1_prod_saw_tail = s1_tail;
  s1_prod_saw_buf = s1_buf;
  pso_seq_cst_fence();
  s1_t2 = 1;
}

/* Scenario 2: Inline clear of tx_wait bit in ch.head + Dekker re-check vs concurrent sender park */
static int s2_head = 1; /* pos=0, tx_wait=1 */
static int s2_txf = 0;
static int s2_restored_bit = 0;
static int s2_sender_set_bit = 0;
static int s2_t1 = 0;
static int s2_t2 = 0;

static void s2_consumer_clear(void) {
  __CPROVER_atomic_begin();
  s2_head = s2_head & (~1);
  __CPROVER_atomic_end();
  pso_seq_cst_fence();
#ifndef MUTANT_INLINE_CLEAR_NO_DEKKER
  if (s2_txf == 1) {
    __CPROVER_atomic_begin();
    s2_head = s2_head | 1;
    __CPROVER_atomic_end();
    s2_restored_bit = 1;
  }
#endif
  pso_seq_cst_fence();
  s2_t1 = 1;
}

static void s2_sender_park(void) {
  s2_txf = 1;
  pso_seq_cst_fence();
  __CPROVER_atomic_begin();
  if ((s2_head & 1) == 0) {
    s2_head = s2_head | 1;
    s2_sender_set_bit = 1;
  }
  __CPROVER_atomic_end();
  pso_seq_cst_fence();
  s2_t2 = 1;
}

/* Scenario 3: Fused fiber-send-recv! direct handoff delivers payload & parks caller cleanly */
static int s3_c1_rxf = 1;     /* B parked on c1 */
static int s3_c1_payload = 0;
static int s3_c2_rxf = 0;
static int s3_b_got = 0;
static int s3_t1 = 0;
static int s3_t2 = 0;

static void s3_a_exchange(void) {
  int claimed = 0;
  __CPROVER_atomic_begin();
  if (s3_c1_rxf == 1) {
    s3_c1_rxf = 0;
    claimed = 1;
  }
  __CPROVER_atomic_end();
  if (claimed) {
#ifndef MUTANT_EXCHANGE_DROP_PAYLOAD
    s3_c1_payload = 88;
#endif
    pso_release_fence();
    __CPROVER_atomic_begin();
    s3_c2_rxf = 1; /* A parked on c2 */
    __CPROVER_atomic_end();
  }
  pso_seq_cst_fence();
  s3_t1 = 1;
}

static void s3_b_resume(void) {
  __CPROVER_assume(s3_c2_rxf == 1);
  pso_acquire_fence();
  s3_b_got = s3_c1_payload;
  pso_seq_cst_fence();
  s3_t2 = 1;
}

/* Scenario 4: Token-bucket rate limiter concurrent acquire under mutex (burst = 1) */
static int rl_lock = 0;
static int rl_tokens = 1;
static int rl_g1 = 0;
static int rl_g2 = 0;
static int s4_t1 = 0;
static int s4_t2 = 0;

static inline void rl_acquire_lock(void) {
  __CPROVER_atomic_begin();
  __CPROVER_assume(rl_lock == 0);
  rl_lock = 1;
  __CPROVER_atomic_end();
  pso_seq_cst_fence();
}

static inline void rl_release_lock(void) {
  pso_seq_cst_fence();
  __CPROVER_atomic_begin();
  rl_lock = 0;
  __CPROVER_atomic_end();
}

static void s4_worker1(void) {
#ifdef MUTANT_RL_OVER_GRANT
  if (rl_tokens >= 1) {
    rl_tokens--;
    rl_g1 = 1;
  }
#else
  rl_acquire_lock();
  if (rl_tokens >= 1) {
    rl_tokens--;
    rl_g1 = 1;
  }
  rl_release_lock();
#endif
  pso_seq_cst_fence();
  s4_t1 = 1;
}

static void s4_worker2(void) {
#ifdef MUTANT_RL_OVER_GRANT
  if (rl_tokens >= 1) {
    rl_tokens--;
    rl_g2 = 1;
  }
#else
  rl_acquire_lock();
  if (rl_tokens >= 1) {
    rl_tokens--;
    rl_g2 = 1;
  }
  rl_release_lock();
#endif
  pso_seq_cst_fence();
  s4_t2 = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  s1_consumer_inline_refill();
__CPROVER_ASYNC_2:
  s1_producer_resume();
  __CPROVER_assume(s1_t1 == 1 && s1_t2 == 1);
  assert(s1_prod_saw_tail == 2 && s1_prod_saw_buf == 55);

__CPROVER_ASYNC_3:
  s2_consumer_clear();
__CPROVER_ASYNC_4:
  s2_sender_park();
  __CPROVER_assume(s2_t1 == 1 && s2_t2 == 1);
  assert((s2_head & 1) == 1 && (s2_restored_bit == 1 || s2_sender_set_bit == 1));

__CPROVER_ASYNC_5:
  s3_a_exchange();
__CPROVER_ASYNC_6:
  s3_b_resume();
  __CPROVER_assume(s3_t1 == 1 && s3_t2 == 1);
  assert(s3_b_got == 88 && s3_c2_rxf == 1);

__CPROVER_ASYNC_7:
  s4_worker1();
__CPROVER_ASYNC_8:
  s4_worker2();
  __CPROVER_assume(s4_t1 == 1 && s4_t2 == 1);
  assert(rl_g1 + rl_g2 == 1 && rl_tokens == 0);
  return 0;
}
