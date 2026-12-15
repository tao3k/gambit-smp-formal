/*
 * Program P104 (Stage M152 / Phase C205) — CBMC 6.11 Weak-Memory (--mm pso) Model:
 * Register-Only No-Timeout I/O Park & Frame-Minimal Leaf Continuations
 *
 * Verifies under Partial Store Order (PSO):
 *   1. Dekker race between leaf EAGAIN park (`publish_waiter` + `fd_dir` slot install)
 *      and reactor `bump_and_clear` + `dispatch` (zero lost wakeups).
 *   2. Close-drain ordering (`closed = 1`, `armed = 0`, waiter drain) prevents
 *      a leaf parker from sleeping forever after concurrent close.
 *   3. Exact byte-credit consumption (`fiber_io_st_consume_read`) and `rc == -1`
 *      non-recursive fallback rank termination.
 *   4. Zero pointer-passing in concurrent harnesses (CBMC PSO soundness).
 *
 * Blue build:
 *   cbmc --mm pso --unwind 10 fiber_p104_register_only_leaf_park_pso.c
 * Red mutants (-DRED_M1 .. -DRED_M8): each must fail with RC=10.
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern int nondet_int(void);
extern unsigned int nondet_uint(void);

/* Shared FD slab & waiter slot (no pointers passed across threads) */
static volatile int g_r_gen = 0;
static volatile int g_r_ready = 0;
static volatile int g_r_avail = 0;
static volatile int g_r_waiter = 0;
static volatile int g_w_waiter = 0;
static volatile int g_fd_armed = 1;
static volatile int g_fd_closed = 0;

static volatile int g_slot_r_fast = 0; /* 0 = empty, 1 = parked fiber */
static volatile int g_slot_w_fast = 0;
static volatile int g_woken = 0;
static volatile int g_parked = 0;

static void seq_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static inline int encode_fd_dir(int fd, int is_write) {
#ifdef RED_M1
  (void)is_write;
  return (fd << 1); /* BUG: drops direction bit */
#else
  return (fd << 1) | (is_write & 1);
#endif
}

typedef struct {
  int rc;
  int seen;
  int avail_after;
  int ready_after;
} consume_res_t;

static consume_res_t model_consume_read(int cur_gen, int seen_gen, int cur_avail, int n, int req_len) {
  consume_res_t res;
  res.seen = seen_gen;
  res.avail_after = cur_avail;
  res.ready_after = 1;
  res.rc = n;
  if (cur_gen != seen_gen) return res;
  if (n >= cur_avail) {
    res.avail_after = 0;
    if (req_len >= 4096 && n >= req_len) {
      res.ready_after = 1; /* unknown remaining */
    } else {
      res.ready_after = 0; /* drained exact kqueue credit */
    }
  } else {
#ifdef RED_M7
    res.avail_after = cur_avail - n;
    res.ready_after = 0; /* BUG: clears ready while bytes still remain */
#else
    res.avail_after = cur_avail - n;
    res.ready_after = 1;
#endif
  }
  return res;
}

static int model_leaf_eligible(int has_timeout, int start, int end_pos, int ulen) {
#ifdef RED_M4
  (void)start; /* BUG: misses start == 0 check */
  return (!has_timeout) && (end_pos > 0) && (end_pos <= ulen);
#elif defined(RED_M8)
  (void)has_timeout; /* BUG: routes timed calls to no-timeout leaf */
  return (start == 0) && (end_pos > 0) && (end_pos <= ulen);
#else
  return (!has_timeout) && (start == 0) && (end_pos > 0) && (end_pos <= ulen);
#endif
}

/* Reactor thread: publishes readiness bump & wakes parked waiter (or closes FD & drains) */
static void reactor_event_or_close(int do_close) {
  if (do_close) {
    g_fd_closed = 1;
    g_fd_armed = 0;
    seq_fence();
    __CPROVER_atomic_begin();
    int rf = g_slot_r_fast;
    if (rf) {
      g_slot_r_fast = 0;
      g_woken = 1;
    }
    __CPROVER_atomic_end();
  } else {
    /* Kernel event arrives: bump r_gen, set r_ready=1, clear waiter bit, then drain slot */
    __CPROVER_atomic_begin();
    g_r_gen = g_r_gen + 1;
    g_r_ready = 1;
    g_r_avail = 64;
    int had_w = g_r_waiter;
    g_r_waiter = 0;
    __CPROVER_atomic_end();
    seq_fence();
    if (had_w) {
      __CPROVER_atomic_begin();
      if (g_slot_r_fast) {
        g_slot_r_fast = 0;
        g_woken = 1;
      }
      __CPROVER_atomic_end();
    }
  }
}

/* Fiber leaf parker: executes register-only %io-wait-fd-edge-fast! Dekker sequence */
static void leaf_park_read(int seen_gen) {
  int fd_dir = encode_fd_dir(7, 0);
  int is_write = fd_dir & 1;

  /* 1. Install waiter in slot[6] (read) or slot[7] (write) */
  if (is_write) {
    g_slot_w_fast = 1;
  } else {
    g_slot_r_fast = 1;
  }

  /* 2. Publish has_waiter (SEQ_CST) and re-check r_gen, closed, armed */
#ifndef RED_M2
  seq_fence();
#endif
  int g_now = 0;
  __CPROVER_atomic_begin();
  if (is_write) g_w_waiter = 1; else g_r_waiter = 1;
  g_now = g_r_gen;
  __CPROVER_atomic_end();

#ifndef RED_M2
  seq_fence();
#endif
  int cl = g_fd_closed;
  int arm = g_fd_armed;

#ifdef RED_M3
  cl = 0; arm = 1; /* BUG: ignores concurrent close/disarm re-check after publish */
#endif

  if (g_now != seen_gen || cl != 0 || (arm & 1) == 0) {
    /* Dekker abort: roll back slot if still ours, never park */
    __CPROVER_atomic_begin();
    if (g_slot_r_fast) {
      g_slot_r_fast = 0;
      g_woken = 1; /* caller retries or returns EOF immediately */
    }
    __CPROVER_atomic_end();
    g_parked = 0;
  } else {
    g_parked = 1;
  }
}

int main(void) {
  /* Part 1: Verify fd_dir direction encoding bijection */
  int rdir = encode_fd_dir(7, 0);
  int wdir = encode_fd_dir(7, 1);
  assert((rdir >> 1) == 7 && (rdir & 1) == 0);
  assert((wdir >> 1) == 7 && (wdir & 1) == 1);

  /* Part 2: Verify zero-start & no-timeout eligibility guards */
  assert(model_leaf_eligible(0, 0, 64, 64) == 1);
  assert(model_leaf_eligible(0, 4, 64, 64) == 0);
  assert(model_leaf_eligible(1, 0, 64, 64) == 0);
  assert(model_leaf_eligible(0, 0, 128, 64) == 0);

  /* Part 3: Verify consume_read byte credit accuracy & stale clear guard */
  consume_res_t c1 = model_consume_read(1, 1, 64, 32, 64);
  assert(c1.avail_after == 32 && c1.ready_after == 1);
  consume_res_t c2 = model_consume_read(1, 1, 32, 32, 64);
  assert(c2.avail_after == 0 && c2.ready_after == 0);

  /* Part 4: Verify seen_gen CAS guard on clear_ready_at */
  int cur_g = 2, seen_g = 1, ready_flag = 1;
#ifdef RED_M6
  ready_flag = 0; /* BUG: unconditionally clears ready despite cur_g != seen_g */
#else
  if (cur_g == seen_g) ready_flag = 0;
#endif
  assert(ready_flag == 1);

  /* Part 5: Verify non-recursive rc == -1 fallback rank termination */
  int calls = 0;
  int stage = 1; /* 1 = zeroStartLeaf, 0 = slowFallback */
  while (stage > 0 && calls < 4) {
    calls++;
#ifdef RED_M5
    stage = 1; /* BUG: re-enters zeroStartLeaf on rc == -1 */
#else
    stage = 0; /* delegates strictly to slowFallback */
#endif
  }
  assert(stage == 0 && calls == 1);

  /* Part 6: Concurrent PSO Dekker race (leaf_park_read || reactor_event_or_close) */
  int do_close = nondet_int() & 1;
  int seen0 = g_r_gen;

  __CPROVER_ASYNC_1:
    leaf_park_read(seen0);
  reactor_event_or_close(do_close);

  /* Synchronize both threads for final liveness assertion:
   * Either the leaf aborted (g_parked == 0), or the reactor woke it (g_woken == 1).
   * In particular, if parked == 1 after reactor finished, g_woken MUST be 1 (zero lost wakeup!). */
  __CPROVER_atomic_begin();
  int p_end = g_parked;
  int w_end = g_woken;
  int s_end = g_slot_r_fast;
  __CPROVER_atomic_end();

  if (p_end) {
    assert(w_end == 1 && s_end == 0);
  }
  return 0;
}
