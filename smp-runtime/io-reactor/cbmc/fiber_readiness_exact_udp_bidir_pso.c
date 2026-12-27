/*
 * protocol (runtime / runtime): CBMC PSO Concurrency Verification for
 * Unified Zero-EAGAIN Readiness & Byte-Credit Protocol Across `read-exact`,
 * `write-all`, `copy`, UDP Recv, and Armed-Gated Bidir Stall-Unblock Re-Check.
 *
 * Models 1-to-1 with packed 64-bit `r_state = (avail << 32) | (gen << 2) | (ready << 1) | waiter`
 * from `io/c-driver.scm` and callers in `io/ffi-fd.scm` and `io/ffi-net.scm`.
 *
 * Uses direct global atomics (no shared pointers) as required by CBMC --mm pso.
 *
 * Verify baseline (RC=0, VERIFICATION SUCCESSFUL) + 8/8 mutants (RC=10, VERIFICATION FAILED):
 * cbmc --mm pso --unwind 8 fiber_readiness_exact_udp_bidir_pso.c
 * for m in 1 2 3 4 5 6 7 8; do cbmc --mm pso --unwind 8 -DMUTANT=$m...; done
 */

#include <stdint.h>
#include <assert.h>

#ifndef MUTANT
#define MUTANT 0
#endif

#define AVAIL_UNKNOWN 0xFFFFFFFFU

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence",
                  "WWcumul", "RRcumul", "RWcumul", "WRcumul");
}

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence", "WWcumul", "RWcumul");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence", "RRcumul", "RWcumul");
}

/* Packed 64-bit state word: [63:32]=avail, [31:2]=gen, [1]=ready, [0]=waiter */
#define ST_GEN(s)   ((uint32_t)(((s) >> 2) & 0x3fffffffULL))
#define ST_READY(s) ((int)(((s) >> 1) & 1ULL))
#define ST_AVAIL(s) ((uint32_t)((s) >> 32))

#define ST_BUMP_AND_CLEAR_READ(v, new_avail, had_waiter_out) do {            \
  __CPROVER_atomic_begin();                                                  \
  uint64_t _cur = (v);                                                       \
  uint32_t _low = (uint32_t)_cur;                                            \
  (had_waiter_out) = (int)(_cur & 1ULL);                                     \
  uint32_t _nlow = ((_low + 4U) & ~1U) | 2U;                                 \
  (v) = (((uint64_t)(uint32_t)(new_avail)) << 32) | (uint64_t)_nlow;         \
  __CPROVER_atomic_end();                                                    \
  fence_seq_cst();                                                           \
} while (0)

#define ST_PEEK_READY_ACQ(v, armed_v, seen_out, rdy_out) do {                \
  uint64_t _s = (v);                                                         \
  fence_acquire();                                                           \
  (seen_out) = ST_GEN(_s);                                                   \
  int _arm = (armed_v);                                                      \
  fence_acquire();                                                           \
  (rdy_out) = (_arm == 0) ? 1 : ST_READY(_s);                                \
} while (0)

#define ST_CONSUME_READ(v, seen_val, n_bytes) do {                           \
  __CPROVER_atomic_begin();                                                  \
  uint64_t _cur = (v);                                                       \
  if (ST_GEN(_cur) == (seen_val)) {                                          \
    uint32_t _av = ST_AVAIL(_cur);                                           \
    if (_av != AVAIL_UNKNOWN && _av != 0U) {                                 \
      if ((uint32_t)(n_bytes) >= _av) {                                      \
        (v) = (_cur & 0xFFFFFFFFULL) & ~2ULL;                                \
      } else {                                                               \
        uint32_t _rem = _av - (uint32_t)(n_bytes);                           \
        (v) = (((uint64_t)_rem) << 32) | (_cur & 0xFFFFFFFFULL);             \
      }                                                                      \
    }                                                                        \
  }                                                                          \
  __CPROVER_atomic_end();                                                    \
  fence_release();                                                           \
} while (0)

#define ST_CLEAR_READY_AT(v, seen_val) do {                                  \
  __CPROVER_atomic_begin();                                                  \
  uint64_t _cur = (v);                                                       \
  if (ST_GEN(_cur) == (seen_val) && (_cur & 2ULL) != 0ULL) {                 \
    (v) = (_cur & 0xFFFFFFFFULL) & ~2ULL;                                    \
  }                                                                          \
  __CPROVER_atomic_end();                                                    \
  fence_release();                                                           \
} while (0)

#define ST_PARK_IF_GEN(v, seen_val, parked_out) do {                         \
  (parked_out) = 0;                                                          \
  __CPROVER_atomic_begin();                                                  \
  uint64_t _cur = (v);                                                       \
  if (ST_GEN(_cur) == (seen_val)) {                                          \
    (v) = _cur | 1ULL;                                                       \
    (parked_out) = 1;                                                        \
  }                                                                          \
  __CPROVER_atomic_end();                                                    \
  fence_seq_cst();                                                           \
} while (0)

/* ============================================================================
 * Test 1: `%io-c-fd-read-exact-gen-nb` `consume_read` vs Concurrent Reactor
 * Arrival (64B already queued -> worker reads 64B & calls consume_read;
 * concurrently reactor delivers second 64B OR EV_EOF!).
 * Verifies stale consume_read NEVER clobbers concurrent arrival AND EV_EOF
 * (AVAIL_UNKNOWN) is NEVER cleared by consume_read.
 * Mutants 1, 2 target this protocol.
 * ============================================================================ */
static int t1_rx_bytes = 64;
static int t1_eof = 0;
static uint64_t t1_r_state = ((uint64_t)64U << 32) | (1ULL << 2) | 2ULL;
static int t1_armed = 1;
static int t1_r_done = 0;
static int t1_w_done = 0;

static void t1_reactor(void) {
  /* Deliver EV_EOF (AVAIL_UNKNOWN) concurrently with worker consuming first 64B */
  t1_eof = 1;
  fence_release();
  int hw = 0;
#if MUTANT == 2
  /* MUTANT 2: Publish EV_EOF with avail=64 instead of AVAIL_UNKNOWN -> consume_read clears ready! */
  ST_BUMP_AND_CLEAR_READ(t1_r_state, 64U, hw);
#else
  ST_BUMP_AND_CLEAR_READ(t1_r_state, AVAIL_UNKNOWN, hw);
#endif
  (void)hw;
  fence_seq_cst();
  t1_r_done = 1;
}

static void t1_worker(void) {
  uint32_t seen = 0;
  int rdy = 0;
  ST_PEEK_READY_ACQ(t1_r_state, t1_armed, seen, rdy);
  if (rdy && t1_rx_bytes >= 64) {
    t1_rx_bytes -= 64;
#if MUTANT == 1
    /* MUTANT 1: Unconditional ready=0 after reading 64B without checking gen == seen! */
    __CPROVER_atomic_begin();
    t1_r_state = (t1_r_state & 0xFFFFFFFFULL) & ~2ULL;
    __CPROVER_atomic_end();
#else
    ST_CONSUME_READ(t1_r_state, seen, 64U);
#endif
  }
  fence_seq_cst();
  t1_w_done = 1;
}

static void run_test1(void) {
  __CPROVER_ASYNC_1: t1_reactor();
  t1_worker();
  __CPROVER_assume(t1_r_done == 1 && t1_w_done == 1);
  fence_seq_cst();
  /* EV_EOF was delivered; ready MUST remain 1 so worker calls read==0 and sees EOF! */
  if (t1_eof) {
    assert(ST_READY(t1_r_state) == 1);
  }
}

/* ============================================================================
 * Test 2: UDP `peek_ready_acq` + `recvfrom` + `clear_ready_at(seen)` vs
 * Concurrent Reactor (`64B + 0B` pair + `AVAIL_UNKNOWN`).
 * Mutants 3, 4 target this protocol.
 * ============================================================================ */
static int t2_q_norm = 0;
static int t2_q_zero = 0;
static uint64_t t2_r_state = ((uint64_t)AVAIL_UNKNOWN << 32) | (1ULL << 2) | 2ULL;
static int t2_armed = 1;
static int t2_parked = 0;
static int t2_woken = 0;
static int t2_r_done = 0;
static int t2_w_done = 0;

static void t2_reactor(void) {
  t2_q_norm = 1;
  t2_q_zero = 1;
  fence_release();
  int hw = 0;
  ST_BUMP_AND_CLEAR_READ(t2_r_state, AVAIL_UNKNOWN, hw);
  if (hw) t2_woken = 1;
  fence_seq_cst();
  t2_r_done = 1;
}

static void t2_worker(void) {
  uint32_t seen = 0;
  int rdy = 0;
  ST_PEEK_READY_ACQ(t2_r_state, t2_armed, seen, rdy);
  if (rdy) {
    if (t2_q_norm > 0) {
      t2_q_norm--;
#if MUTANT == 3
      /* MUTANT 3: Clear ready after reading 64B UDP datagram, stranding queued 0B datagram! */
      uint32_t g3 = ST_GEN(t2_r_state);
      ST_CLEAR_READY_AT(t2_r_state, g3);
#endif
    } else {
#if MUTANT == 4
      /* MUTANT 4: Unconditional ready=0 on EAGAIN without checking gen == seen! */
      __CPROVER_atomic_begin();
      t2_r_state &= ~2ULL;
      __CPROVER_atomic_end();
#else
      ST_CLEAR_READY_AT(t2_r_state, seen);
#endif
      int pk = 0;
      ST_PARK_IF_GEN(t2_r_state, seen, pk);
      if (pk) t2_parked = 1;
      else t2_woken = 1;
    }
  }
  fence_seq_cst();
  t2_w_done = 1;
}

static void run_test2(void) {
  __CPROVER_ASYNC_2: t2_reactor();
  t2_worker();
  __CPROVER_assume(t2_r_done == 1 && t2_w_done == 1);
  fence_seq_cst();
  if (t2_q_norm + t2_q_zero > 0) {
    assert(ST_READY(t2_r_state) == 1);
    assert(!t2_parked || t2_woken);
  }
}

/* ============================================================================
 * Test 3: `%io-c-fd-write-all-gen-nb` Zero-EAGAIN Skip Path vs Reactor Arrival
 * Mutants 5, 6 target this protocol.
 * ============================================================================ */
static int t3_writable = 0;
static uint64_t t3_w_state = (1ULL << 2); /* gen=1, ready=0, waiter=0 */
static int t3_armed = 1;
static int t3_parked = 0;
static int t3_woken = 0;
static int t3_r_done = 0;
static int t3_w_done = 0;

static void t3_reactor(void) {
  t3_writable = 1;
  fence_release();
  int hw = 0;
  ST_BUMP_AND_CLEAR_READ(t3_w_state, 0U, hw);
  if (hw) t3_woken = 1;
  fence_seq_cst();
  t3_r_done = 1;
}

static void t3_worker(void) {
  uint32_t seen = 0;
  int rdy = 0;
#if MUTANT == 5
  /* MUTANT 5: Torn read of ready then later gen! */
  rdy = ST_READY(t3_w_state);
  seen = ST_GEN(t3_w_state);
#else
  ST_PEEK_READY_ACQ(t3_w_state, t3_armed, seen, rdy);
#endif
  if (!rdy) {
#if MUTANT == 6
    /* MUTANT 6: Park without checking gen == seen! */
    __CPROVER_atomic_begin();
    t3_w_state |= 1ULL;
    __CPROVER_atomic_end();
    t3_parked = 1;
#else
    int pk = 0;
    ST_PARK_IF_GEN(t3_w_state, seen, pk);
    if (pk) t3_parked = 1;
    else t3_woken = 1;
#endif
  } else {
    t3_woken = 1;
  }
  fence_seq_cst();
  t3_w_done = 1;
}

static void run_test3(void) {
  __CPROVER_ASYNC_3: t3_reactor();
  t3_worker();
  __CPROVER_assume(t3_r_done == 1 && t3_w_done == 1);
  fence_seq_cst();
  if (t3_writable == 1) {
    assert(!t3_parked || t3_woken);
  }
}

/* ============================================================================
 * Test 4: `fiber_io_bidir_step_c` Armed-Gated Stall-Unblock Re-Check
 * Verifies: (a) unarmed EVFILT_WRITE NEVER causes spurious unblock (Mutant 7),
 * (b) armed stalled dir retains pre-EAGAIN seen guard (Mutant 8).
 * ============================================================================ */
static int t4_data = 0;
static uint64_t t4_ab_state = (1ULL << 2); /* gen=1, ready=0 */
static int t4_armed = 1;
static int t4_parked = 0;
static int t4_woken = 0;
static int t4_r_done = 0;
static int t4_w_done = 0;

static void t4_reactor(void) {
  t4_data = 1;
  fence_release();
  int hw = 0;
  ST_BUMP_AND_CLEAR_READ(t4_ab_state, AVAIL_UNKNOWN, hw);
  if (hw) t4_woken = 1;
  fence_seq_cst();
  t4_r_done = 1;
}

static void t4_worker(void) {
  /* Part A: Unarmed EVFILT_WRITE after first EAGAIN must NOT unblock */
  int unarmed = 0;
  uint64_t unarm_st = (1ULL << 2); /* ready=0, armed=0 -> peek returns 1! */
  uint32_t ns0 = 0;
  int rdy0 = 0;
  ST_PEEK_READY_ACQ(unarm_st, unarmed, ns0, rdy0);
  int ab_skip_unarmed = 1;
#if MUTANT == 7
  /* MUTANT 7: Missing (armed != 0) check causes spurious unblock on unarmed EVFILT_WRITE! */
  if (rdy0) ab_skip_unarmed = 0;
#else
  if (unarmed != 0 && rdy0) ab_skip_unarmed = 0;
#endif
  assert(ab_skip_unarmed == 1);

  /* Part B: Armed stalled dir vs concurrent reactor readiness flip */
  uint32_t ab_seen = 1U;
  uint32_t ns = 0;
  int rdy = 0;
  ST_PEEK_READY_ACQ(t4_ab_state, t4_armed, ns, rdy);
  if (t4_armed != 0 && rdy) {
    t4_woken = 1;
  } else {
#if MUTANT == 8
    /* MUTANT 8: Overwrite ab_seen with later gen even though rdy==0! */
    ab_seen = ST_GEN(t4_ab_state);
#endif
    int pk = 0;
    ST_PARK_IF_GEN(t4_ab_state, ab_seen, pk);
    if (pk) t4_parked = 1;
    else t4_woken = 1;
  }
  fence_seq_cst();
  t4_w_done = 1;
}

static void run_test4(void) {
  __CPROVER_ASYNC_4: t4_reactor();
  t4_worker();
  __CPROVER_assume(t4_r_done == 1 && t4_w_done == 1);
  fence_seq_cst();
  if (t4_data == 1) {
    assert(!t4_parked || t4_woken);
  }
}

int main(void) {
  run_test1();
  run_test2();
  run_test3();
  run_test4();
  return 0;
}
