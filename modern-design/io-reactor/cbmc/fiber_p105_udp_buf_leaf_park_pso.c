/*
 * Program P105 (Stage M153 / Phase C206): CBMC 6.11 --mm pso Weak-Memory Model
 * Register-Only Zero-OFD Leaf Park for UDP Sockets, Buffered Writer Flush,
 * and Fused Stream Copy.
 *
 * ZERO pointer passing in concurrent harness (CBMC PSO soundness).
 * Blue:     cbmc --mm pso --unwind 6 fiber_p105_udp_buf_leaf_park_pso.c         -> RC=0
 * Red 1..8: cbmc --mm pso --unwind 6 -DRED_MUTANT=k ...                         -> RC=10
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern int nondet_int(void);

#ifndef RED_MUTANT
#define RED_MUTANT 0
#endif

static void seq_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static void rel_fence(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static void acq_fence(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

/* Shared weak-memory globals (zero pointers passed across threads) */
static volatile int g_r_gen = 0;
static volatile int g_waiter_present = 0;
static volatile int g_closed = 0;
static volatile int g_worker_cur_gen = -1;
static volatile int g_worker_done = 0;
static volatile int g_reactor_saw_waiter = -1;
static volatile int g_reactor_done = 0;

/* Single-pointer immutable peer-cache model: slot publishes index into immutable entry */
static volatile int g_cache_slot = 0; /* 0 = empty, 1 = published */
static volatile int g_entry1_ip = 0;
static volatile int g_entry1_host = 0;

static inline int encode_fd_dir(int fd, int is_write) {
#if RED_MUTANT == 2
  (void)is_write;
  return (fd << 1); /* BUG: omitted write bit */
#else
  return (fd << 1) | (is_write ? 1 : 0);
#endif
}

static inline int encode_eagain_seen(int seen) {
  return -1000000 - (seen + 1);
}

static inline int decode_eagain_seen(int rc) {
#if RED_MUTANT == 6
  return -1000000 - rc; /* BUG: missing - 1 (off-by-one stale epoch) */
#else
  return (-1000000 - rc) - 1;
#endif
}

/* Reactor + peer-cache publisher thread under PSO */
static void reactor_and_peer_thread(void) {
  /* 1. Publish immutable peer cache entry */
#if RED_MUTANT == 5
  /* BUG: relaxed store without WWfence allows slot=1 visible before entry1 fields under PSO */
  g_entry1_ip = 42;
  g_entry1_host = 427;
  g_cache_slot = 1;
#else
  g_entry1_ip = 42;
  g_entry1_host = 427; /* canonical host = 42 * 10 + 7 */
  rel_fence();
  g_cache_slot = 1;
#endif

  /* 2. Reactor readiness bump + Dekker check on waiter_present */
  g_r_gen = 1;
#if RED_MUTANT == 1
  /* BUG: missing WRfence/seq_fence breaks Dekker under PSO (both sides miss each other!) */
#else
  seq_fence();
#endif
  int sw = g_waiter_present;
  g_reactor_saw_waiter = sw;
  rel_fence();
  g_reactor_done = 1;
}

static void check_close_race(void) {
  int cl = 1;
  int parked = 0;
#if RED_MUTANT == 7
  /* BUG: skips closed check before parking */
  (void)cl;
  parked = 1;
#else
  if (cl == 0) {
    parked = 1;
  }
#endif
  assert(!parked);
}

static void check_udp_zero_byte(void) {
  int rc = 0; /* valid 0-byte UDP datagram */
  int is_eof = 0;
  int is_dgram = 0;
#if RED_MUTANT == 3
  /* BUG: treating n == 0 as EOF */
  if (rc > 0) is_dgram = 1;
  else if (rc == 0 || rc == -999999) is_eof = 1;
#else
  if (rc >= 0) is_dgram = 1;
  else if (rc == -999999) is_eof = 1;
#endif
  assert(is_dgram == 1 && is_eof == 0);
}

static void check_buf_flush_leaf(void) {
  int orig_len = 4096;
  int bw_len = orig_len;
  int flushed = 0;

  /* Partial write of 1024 bytes */
  int first = 1024;
  flushed += first;
#if RED_MUTANT == 4
  /* BUG: forgot compaction, zeroed remaining bytes */
  bw_len = 0;
#else
  bw_len = orig_len - first;
#endif
  assert(flushed + bw_len == orig_len);
  assert(bw_len == 3072);

  /* Register-only write park direction bit must be 1 */
  int fd = 19;
  int fd_dir = encode_fd_dir(fd, 1);
  assert((fd_dir >> 1) == fd);
  assert((fd_dir & 1) == 1);

  /* If stream closes while bw_len > 0, must signal error (NOT silent success) */
  int stream_closed = 1;
  int returned_err = 0;
#if RED_MUTANT == 8
  /* BUG: silently ignores closed error with pending bytes */
  (void)stream_closed;
  returned_err = 0;
#else
  if (stream_closed && bw_len > 0) returned_err = 1;
#endif
  assert(returned_err == 1);
}

int main(void) {
  /* Spawn concurrent reactor + peer-cache publisher under PSO */
  __CPROVER_ASYNC_1: reactor_and_peer_thread();

  /* Worker 1: Acquire-load single-pointer immutable peer cache */
  int slot = g_cache_slot;
  acq_fence();
  if (slot == 1) {
    assert(g_entry1_ip == 42);
    assert(g_entry1_host == 427);
  }

  /* Worker 2: UDP EAGAIN leaf park with encoded seen_gen + Dekker publication */
  int seen0 = 0;
  int rc = encode_eagain_seen(seen0);
  int seen_dec = decode_eagain_seen(rc);
  assert(seen_dec == seen0);

  g_waiter_present = 1;
#if RED_MUTANT == 1
  /* BUG: missing seq_fence under PSO */
#else
  seq_fence();
#endif
  int cur_gen = g_r_gen;
  g_worker_cur_gen = cur_gen;
  rel_fence();
  g_worker_done = 1;

  /* Direct Dekker postcondition: when reactor has finished, it is IMPOSSIBLE
     for BOTH worker to miss g_r_gen==1 (cur_gen==0) AND reactor to miss
     g_waiter_present==1 (g_reactor_saw_waiter==0) -> zero lost wakeup! */
  int rdone = g_reactor_done;
  acq_fence();
  if (rdone == 1) {
    int r_saw = g_reactor_saw_waiter;
    assert(!(cur_gen == 0 && r_saw == 0));
  }

  check_close_race();
  check_udp_zero_byte();
  check_buf_flush_leaf();
  return 0;
}
