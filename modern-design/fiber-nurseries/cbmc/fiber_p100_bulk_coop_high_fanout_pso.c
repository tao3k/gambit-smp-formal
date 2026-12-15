/*
 * Program P100 CBMC PSO Weak-Memory Verification Harness (`--mm pso`)
 *
 * Verifies the exact C11/C23 atomic synchronization & routing invariants of:
 *   1. Per-FD Cooperative Bulk-Stream I/O Budget (`r_coop`/`w_coop`,
 *      `FIBER_IO_COOP_MIN_BYTES=4096`, `FIBER_IO_COOP_BUDGET=6`) across
 *      read/write/EAGAIN/disarm-recycle sequences.
 *   2. Overflow-Only High-Fanout Cluster-1 Widening (`FIBER_IO_HIGH_FANOUT_FDS=48`,
 *      `c0_no_idle`, preserving `inbox_count == 0 -> own` sticky affinity and
 *      waking idle Cluster-1 P-cores on genuine overflow with Dekker SEQ_CST
 *      zero-lost-wakeup under PSO store-buffer reordering).
 *
 * Blue build (`cbmc --mm pso`): 0 assertion failures (RC=0).
 * Red mutants (`-DRED_M1` .. `-DRED_M8`): every mutant MUST fail (`RC=10`).
 */

#include <assert.h>
#include <stdint.h>

#define FIBER_IO_COOP_MIN_BYTES  4096u
#ifdef RED_M2
#define FIBER_IO_COOP_BUDGET     12u /* > 8 chunks (128 KiB SO_SNDBUF) -> starves before EAGAIN */
#else
#define FIBER_IO_COOP_BUDGET     6u
#endif
#define FIBER_IO_HIGH_FANOUT_FDS 48
#define RC_COOP_BASE             200000000
#define RC_MAX_CHUNK             100000000
#define EFF_PC                   8
#define HALF_PC                  4

/* Global non-aliased variables (sound CBMC --mm pso concurrency encoding) */
static uint64_t g_r_state = 2ULL;
static uint64_t g_w_state = 2ULL;
static uint8_t  g_r_coop = 0u;
static uint8_t  g_w_coop = 0u;

static int      g_armed_count = 0;
static uint64_t g_p_bits = 0ULL;
static uint64_t g_io_driver_bits = 0ULL;
static int      g_inbox_w1 = 0;
static int      g_inbox_w4 = 0;
static int      g_woken_w4 = 0;
static int      g_c1_saw_inbox = 0;
static int      g_dispatched_tgt = -1;

static int sim_stream_read_chunk(int len, int got_eagain) {
  if (got_eagain) {
    g_r_coop = 0u;
    return -1000001;
  }
  int min_b =
#ifdef RED_M3
      0; /* Bug: omits 4096B threshold -> pollutes small 64B RPCs */
#else
      (int)FIBER_IO_COOP_MIN_BYTES;
#endif
  if (len >= min_b
#ifndef RED_M4
      && len < RC_MAX_CHUNK
#endif
  ) {
    uint8_t co = (uint8_t)(g_r_coop + 1u);
    if (co >= FIBER_IO_COOP_BUDGET) {
      g_r_coop = 0u;
      return RC_COOP_BASE + len;
    } else {
      g_r_coop = co;
      return len;
    }
  }
  return len;
}

static void sim_disarm_recycle(void) {
#ifndef RED_M5
  g_r_coop = 0u;
  g_w_coop = 0u;
#endif
  g_r_state |= 2ULL;
  g_w_state |= 2ULL;
}

static int compute_target_p(int is_bulk, int c0_no_idle, int armed_n, int nev) {
#ifdef RED_M6
  int c0_spill = 0; /* Bug: omits high-fanout overflow widening */
#elif defined(RED_M7)
  int c0_spill = (!is_bulk && c0_no_idle); /* Bug: omits >= 48 FD threshold */
#else
  int c0_spill = (!is_bulk && c0_no_idle && armed_n >= FIBER_IO_HIGH_FANOUT_FDS);
#endif
  return (is_bulk || c0_spill || nev >= 16 || (c0_no_idle && nev >= 4)) ? EFF_PC : HALF_PC;
}

static int popcount8(uint64_t m) {
  int c = 0;
  for (int i = 0; i < EFF_PC; i++) {
    if ((m & (1ULL << (unsigned int)i)) != 0ULL) c++;
  }
  return c;
}

static int ctz8(uint64_t m) {
  for (int i = 0; i < EFF_PC; i++) {
    if ((m & (1ULL << (unsigned int)i)) != 0ULL) return i;
  }
  return -1;
}

static int sim_route_sync(int wid, int own, int is_bulk, int nev,
                          uint64_t pm_all, uint64_t io_drv, int armed_n, int own_ib) {
  uint64_t self_bit = (1ULL << (unsigned int)wid);
  uint64_t pm_free = pm_all & ~self_bit;
  uint64_t away_mask = pm_free | io_drv;
  uint64_t pcore_mask = (1ULL << EFF_PC) - 1ULL;
  uint64_t c0_mask = (1ULL << HALF_PC) - 1ULL;
  uint64_t c1_mask = pcore_mask & ~c0_mask;
  int c0_no_idle = ((pm_all & c0_mask) == 0ULL);
  int tp = compute_target_p(is_bulk, c0_no_idle, armed_n, nev);
  int active_p = EFF_PC - popcount8((pm_all | io_drv) & pcore_mask);
  if (active_p < 1) active_p = 1;
  int own_ok = (own >= 0 && own < EFF_PC && own != wid);
#ifdef RED_M1
  int c0_spill = (!is_bulk && c0_no_idle && armed_n >= FIBER_IO_HIGH_FANOUT_FDS);
  if (own_ok && (away_mask & (1ULL << (unsigned int)own)) == 0ULL && own_ib == 0 &&
      !(c0_spill && own < HALF_PC && (pm_free & c1_mask) != 0ULL)) {
    return own;
  }
#else
  if (own_ok && (away_mask & (1ULL << (unsigned int)own)) == 0ULL && own_ib == 0) {
    return own;
  }
#endif
  else if (active_p < tp && pm_free != 0ULL) {
    return (own_ok && (pm_free & (1ULL << (unsigned int)own)) != 0ULL)
           ? own : ctz8(pm_free);
  } else if (own_ok && (away_mask & (1ULL << (unsigned int)own)) == 0ULL && own_ib < 2) {
    return own;
  }
  return -1;
}

/* Concurrent worker-4 park vs poller-0 overflow dispatch under PSO */
static int g_th1_done = 0;
static int g_th2_done = 0;

static void c1_parker_thread(void) {
  /* Worker 4 publishes parked bit 4 (SEQ_CST), then checks inbox (SEQ_CST) */
  g_p_bits = g_p_bits | (1ULL << 4);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  if (g_inbox_w4 > 0) {
    g_c1_saw_inbox = 1;
  }
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  g_th1_done = 1;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  if (g_th2_done && g_dispatched_tgt == 4) {
    assert(g_c1_saw_inbox == 1 || g_woken_w4 == 1);
  }
}

static void poller_dispatch_thread(void) {
  uint64_t pm_all = g_p_bits;
  uint64_t io_drv = g_io_driver_bits;
  int armed_n = g_armed_count;
  int own_ib = g_inbox_w4;
  int c0_no_idle = ((pm_all & ((1ULL << HALF_PC) - 1ULL)) == 0ULL);
  int tp = compute_target_p(0, c0_no_idle, armed_n, 2);
  assert(tp == EFF_PC);
  /* Poller-0 dispatches event whose sticky owner is worker 4 while worker 4 races to park */
  int tgt = sim_route_sync(0, 4, 0, 2, pm_all, io_drv, armed_n, own_ib);
  g_dispatched_tgt = tgt;
  if (tgt == 4) {
    /* Publish task to worker 4 inbox, full fence, then Dekker-check p_bits */
    g_inbox_w4 = 1;
#ifndef RED_M8
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
    if ((g_p_bits & (1ULL << 4)) != 0ULL) {
      g_woken_w4 = 1;
    }
  }
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  g_th2_done = 1;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  if (g_th1_done && g_dispatched_tgt == 4) {
    assert(g_c1_saw_inbox == 1 || g_woken_w4 == 1);
  }
}

int main(void) {
  /* 1. Bulk stream 8-chunk burst (128 KiB SO_SNDBUF) MUST yield >= 1 time before EAGAIN */
  g_r_coop = 0u;
  int yields = 0;
  for (int i = 0; i < 8; i++) {
    int rc = sim_stream_read_chunk(16384, 0);
    if (rc >= RC_COOP_BASE) {
      assert(rc < 300000000);
      assert(rc - RC_COOP_BASE == 16384);
      yields++;
    } else {
      assert(rc == 16384);
    }
    assert(g_r_coop < FIBER_IO_COOP_BUDGET);
  }
  assert(yields >= 1);

  /* 2. Small 64B RPCs MUST incur ZERO cooperative yields */
  g_r_coop = 0u;
  int rpc_yields = 0;
  for (int i = 0; i < 8; i++) {
    int rc = sim_stream_read_chunk(64, 0);
    assert(rc == 64);
    if (rc >= RC_COOP_BASE) rpc_yields++;
  }
  assert(rpc_yields == 0);

  /* 3. Oversized transfer guard: n = 100_000_000 MUST NOT collide with >= 300M range */
  {
    g_r_coop = FIBER_IO_COOP_BUDGET - 1;
    int rc = sim_stream_read_chunk(100000000, 0);
    assert(rc < 300000000);
  }

  /* 4. Disarm + FD recycle MUST reset r_coop so 1st chunk on recycled FD does not spuriously yield */
  {
    g_r_coop = FIBER_IO_COOP_BUDGET - 1;
    sim_disarm_recycle();
    int rc = sim_stream_read_chunk(16384, 0);
    assert(rc == 16384);
  }

  /* 5. Routing safety across low-fanout, non-overloaded, and high-fanout overflow regimes */
  {
    /* (a) Non-overloaded awake owner (inbox == 0) MUST stay on own (zero thrashing) */
    int t1 = sim_route_sync(0, 1, 0, 2, 0xF0ULL, 0ULL, 65, 0);
    assert(t1 == 1);

    /* (b) Low-fanout small batch (armed = 33, nev = 2) MUST keep target_p == HALF_PC */
    int tp_low = compute_target_p(0, 1, 33, 2);
    assert(tp_low == HALF_PC);

    /* (c) High-fanout overflow (armed = 65, nev = 2, own_inbox = 1, c0_no_idle) MUST wake C1 */
    int tp_hi = compute_target_p(0, 1, 65, 2);
    int t2 = sim_route_sync(0, 1, 0, 2, 0xF0ULL, 0ULL, 65, 1);
    assert(tp_hi == EFF_PC && t2 >= HALF_PC);
  }

  /* 6. Concurrent PSO Dekker zero-lost-wakeup test between poller-0 overflow and worker-4 park */
  {
    g_armed_count = 65;
    g_p_bits = 0xE0ULL; /* w5..w7 parked, w4 racing to park */
    g_io_driver_bits = 0ULL;
    g_inbox_w1 = 1; /* w1 overloaded -> spills to free C1 core */
    g_inbox_w4 = 0;
    g_woken_w4 = 0;
    g_c1_saw_inbox = 0;
    g_dispatched_tgt = -1;
    g_th1_done = 0;
    g_th2_done = 0;

    __CPROVER_ASYNC_0: c1_parker_thread();
    __CPROVER_ASYNC_1: poller_dispatch_thread();
  }
  return 0;
}
