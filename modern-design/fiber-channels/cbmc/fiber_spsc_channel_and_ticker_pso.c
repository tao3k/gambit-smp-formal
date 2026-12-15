/*
 * Stage M25 (Phase C78): CBMC --mm pso Bounded Concurrency Proof for
 * Zero-seq[] Cached-Index SPSC Channel, Relaxed-Scan Acquire-Fence MPMC Recv,
 * and Bounded Non-Accumulating Fiber Ticker.
 *
 * Baseline: 0 failed assertions under PSO weak memory ordering.
 * Negative mutants (4/4 caught):
 *   -DMUTANT_SPSC_DROP_RELEASE
 *   -DMUTANT_MPMC_DROP_SEQ_RELEASE
 *   -DMUTANT_SPSC_STALE_CACHED_HEAD_OVERWRITE
 *   -DMUTANT_TICKER_UNBOUNDED_ACCUM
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

/* Scenario 1: SPSC producer writes buf0 BEFORE release-CAS(tail) vs consumer acquire + read */
static int s1_buf0 = 0;
static int s1_tail = 0;  /* (pos << 2) | (rx_wait << 1) | closed */
static int s1_head = 0;  /* (pos << 1) | tx_wait */
static int s1_rxf = 0;
static int s1_woke = 0;
static int s1_parked = 0;
static int s1_val = 0;
static int s1_t1 = 0;
static int s1_t2 = 0;

static void s1_spsc_producer(void) {
  s1_buf0 = 77;
#ifndef MUTANT_SPSC_DROP_RELEASE
  pso_release_fence();
#endif
  int raw_t = 0;
  __CPROVER_atomic_begin();
  raw_t = s1_tail;
  s1_tail = (((raw_t >> 2) + 1) << 2) | (raw_t & 2);
  __CPROVER_atomic_end();
  if (raw_t & 2) {
    pso_seq_cst_fence();
    if (s1_rxf == 1) s1_woke = 1;
  }
  pso_seq_cst_fence();
  s1_t1 = 1;
}

static void s1_spsc_consumer(void) {
  int rt = s1_tail;
  pso_acquire_fence();
  if ((rt >> 2) > (s1_head >> 1)) {
    s1_val = s1_buf0;
  } else {
    s1_rxf = 1;
    pso_seq_cst_fence();
    int parked = 0;
    __CPROVER_atomic_begin();
    int rt2 = s1_tail;
    if ((rt2 >> 2) == (s1_head >> 1)) {
      s1_tail = rt2 | 2;
      parked = 1;
    }
    __CPROVER_atomic_end();
    if (parked) {
      s1_parked = 1;
    } else {
      s1_rxf = 0;
      pso_acquire_fence();
      s1_val = s1_buf0;
    }
  }
  pso_seq_cst_fence();
  s1_t2 = 1;
}

/* Scenario 2: Relaxed seq[] scan + acquire fence after CAS(head) in MPMC recv */
static int s2_buf0 = 0;
static int s2_seq0 = 0;
static int s2_got = 0;
static int s2_t1 = 0;
static int s2_t2 = 0;

static void s2_mpmc_prod(void) {
  s2_buf0 = 99;
#ifndef MUTANT_MPMC_DROP_SEQ_RELEASE
  pso_release_fence();
#endif
  s2_seq0 = 1;
  pso_seq_cst_fence();
  s2_t1 = 1;
}

static void s2_mpmc_cons(void) {
  __CPROVER_assume(s2_seq0 == 1);
  pso_acquire_fence();
  s2_got = s2_buf0;
  pso_seq_cst_fence();
  s2_t2 = 1;
}

/* Scenario 3: SPSC cached_head bound prevents overwriting unread slot (cap=1) */
static int s3_buf0 = 11;
static int s3_tail = 4;        /* pos=1 */
static int s3_cached_head = 0;
static int s3_head = 0;        /* pos=0 */
static int s3_read_val = 0;
static int s3_t1 = 0;
static int s3_t2 = 0;

static void s3_consumer(void) {
  s3_read_val = s3_buf0;
  pso_release_fence();
  __CPROVER_atomic_begin();
  s3_head = ((s3_head >> 1) + 1) << 1;
  __CPROVER_atomic_end();
  pso_seq_cst_fence();
  s3_t1 = 1;
}

static void s3_producer(void) {
  int pos = s3_tail >> 2;
#ifdef MUTANT_SPSC_STALE_CACHED_HEAD_OVERWRITE
  /* BUG: skips cached_head >= cap check and overwrites slot 0! */
  s3_buf0 = 22;
#else
  if (pos - s3_cached_head >= 1) {
    int h = s3_head >> 1;
    pso_acquire_fence();
    s3_cached_head = h;
  }
  if (pos - s3_cached_head < 1) {
    s3_buf0 = 22;
  }
#endif
  pso_seq_cst_fence();
  s3_t2 = 1;
}

/* Scenario 4: Bounded non-accumulating fiber-ticker (cap=1) */
static int tick_queued = 0;

int main(void) {
__CPROVER_ASYNC_1:
  s1_spsc_producer();
__CPROVER_ASYNC_2:
  s1_spsc_consumer();
  __CPROVER_assume(s1_t1 == 1 && s1_t2 == 1);
  assert((s1_parked == 0 && s1_val == 77) || (s1_parked == 1 && s1_woke == 1));

__CPROVER_ASYNC_3:
  s2_mpmc_prod();
__CPROVER_ASYNC_4:
  s2_mpmc_cons();
  __CPROVER_assume(s2_t1 == 1 && s2_t2 == 1);
  assert(s2_got == 99);

__CPROVER_ASYNC_5:
  s3_consumer();
__CPROVER_ASYNC_6:
  s3_producer();
  __CPROVER_assume(s3_t1 == 1 && s3_t2 == 1);
  assert(s3_read_val == 11);

  /* Ticker non-accumulation */
  for (int i = 0; i < 3; i++) {
#ifdef MUTANT_TICKER_UNBOUNDED_ACCUM
    tick_queued++;
#else
    if (tick_queued == 0) tick_queued = 1;
#endif
  }
  assert(tick_queued <= 1);
  return 0;
}
