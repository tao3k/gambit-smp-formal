/*
 * CBMC PSO Verification Harness (`cbmc --mm pso --unwind 8`) for:
 * 1) `io_driver_bits` bit conservation across acquire (`mark_sleeping`),
 * normal exit (`clear_sleeping`), and abort (`%io-c-abort-driver!`).
 * 2) Exact `active_p = pc - popcount((p_bits | io_driver_bits) & pmask)`.
 * 3) Zero-stranding `away_mask = pm_free | io_driver_bits` in batch dispatch
 * and per-worker `io_driver_bits` check in `%wake-fk-affinity!`.
 * 4) Dekker SEQ_CST zero-lost-wakeup for concurrent `io_driver_bits` entry
 * in both batch dispatch and `%wake-fk-affinity!`.
 * 5) Demand-proportional fanout surplus wake (`0 / 1 / 2 / 3`).
 *
 * Includes 8 compile-time mutation flags (`-DMUTANT_1` .. `-DMUTANT_8`).
 */
#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);

#define NUM_PCORES 4

static int popcount4(uint32_t m) {
  int c = 0;
  for (int i = 0; i < NUM_PCORES; i++) {
    if (m & (1u << (unsigned int)i)) c++;
  }
  return c;
}

static int compute_active_p(int pc, uint32_t p_bits, uint32_t io_drv) {
  uint32_t pmask = (1u << (unsigned int)pc) - 1u;
#if defined(MUTANT_1)
  /* Mutant 1: omit io_driver_bits from active_p (legacy bug) */
  return pc - popcount4(p_bits & pmask);
#else
  return pc - popcount4((p_bits | io_drv) & pmask);
#endif
}

static int can_route_awake_owner(int own, int wid, int pc, uint32_t p_bits, uint32_t io_drv, int inbox_cnt) {
  if (own < 0 || own >= pc || own == wid || inbox_cnt != 0) return 0;
  uint32_t obit = (1u << (unsigned int)own);
#if defined(MUTANT_2)
  /* Mutant 2: ignore io_driver_bits in away_mask -> strands fiber in kevent driver inbox */
  uint32_t away = p_bits;
#else
  uint32_t away = p_bits | io_drv;
#endif
  return (away & obit) == 0u;
}

static int compute_fanout_surplus(int woken) {
#if defined(MUTANT_3)
  /* Mutant 3: cap surplus at 1 even for large fanout >= 16 */
  return (woken >= 3) ? 1 : 0;
#elif defined(MUTANT_4)
  /* Mutant 4: over-wake 2 sleepers on small-RPC woken == 3 */
  return (woken >= 3) ? 2 : 0;
#else
  return (woken >= 16) ? 3 : ((woken >= 8) ? 2 : ((woken >= 3) ? 1 : 0));
#endif
}

/* ---- Dekker PSO state for batch-dispatch vs worker entering kevent ---- */
static volatile int g_inbox_1 = 0;
static volatile uint32_t g_io_drv_bits = 0;
static volatile int g_woke_io_1 = 0;
static volatile int g_slept_forever_1 = 0;

static void seq_fence(void) {
#if defined(MUTANT_5)
  /* Mutant 5: drop SEQ_CST fence in Dekker handshake */
#else
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
}

/* ---- Dekker PSO state for `%wake-fk-affinity!` vs worker entering kevent ---- */
static volatile int g_inbox_2 = 0;
static volatile uint32_t g_io_drv_bits_2 = 0;
static volatile int g_woke_io_2 = 0;
static volatile int g_slept_forever_2 = 0;

int main(void) {
  /* 1. Verify bit conservation across acquire + normal/abort release */
  int w = nondet_int();
  int abort_path = nondet_int();
  __CPROVER_assume(w >= 0 && w < NUM_PCORES);
  __CPROVER_assume(abort_path == 0 || abort_path == 1);
  uint32_t drv_bits = 0u;
  int sh_wid = w;
  drv_bits |= (1u << (unsigned int)w);
  assert((drv_bits & (1u << (unsigned int)w)) != 0u);
  if (abort_path) {
#if defined(MUTANT_6)
    /* Mutant 6: leak io_driver_bits on abort path */
#else
    if (sh_wid >= 0) drv_bits &= ~(1u << (unsigned int)sh_wid);
    sh_wid = -1;
#endif
  } else {
    if (sh_wid >= 0) drv_bits &= ~(1u << (unsigned int)sh_wid);
    sh_wid = -1;
  }
  assert(drv_bits == 0u);

  /* 2. Verify exact active_p excludes kevent-sleeping P-cores */
  uint32_t pb = (1u << 2) | (1u << 3); /* 2 P-cores parked in p_bits */
  uint32_t id = (1u << 1);             /* 1 P-core sleeping in kevent */
  assert(compute_active_p(NUM_PCORES, pb, id) == 1);

  /* 3. Verify away_mask never routes awake-owner event onto kevent-sleeping peer */
  assert(can_route_awake_owner(1, 0, NUM_PCORES, pb, id, 0) == 0);
  /* Awake non-driver peer (wid=1 not in pb or id2) IS routable even while wid=2 sleeps in kevent */
  uint32_t id2 = (1u << 2);
  assert(can_route_awake_owner(1, 0, NUM_PCORES, 0u, id2, 0) == 1);

  /* 4. Verify fanout surplus tiers & small-RPC invariance */
  assert(compute_fanout_surplus(0) == 0);
  assert(compute_fanout_surplus(2) == 0);
  assert(compute_fanout_surplus(3) == 1);
  assert(compute_fanout_surplus(7) == 1);
  assert(compute_fanout_surplus(8) == 2);
  assert(compute_fanout_surplus(15) == 2);
  assert(compute_fanout_surplus(16) == 3);
  assert(compute_fanout_surplus(64) == 3);

  /* 5. Verify Dekker PSO zero-lost-wakeup for batch dispatch vs kevent entry */
  g_inbox_1 = 0;
  g_io_drv_bits = 0;
  g_woke_io_1 = 0;
  g_slept_forever_1 = 0;

  __CPROVER_ASYNC_1: {
    /* Worker 1 marks io_driver_bits[1] (SEQ_CST), then checks inbox_count */
    g_io_drv_bits |= (1u << 1);
    seq_fence();
    if (g_inbox_1 == 0) {
      g_slept_forever_1 = 1;
    } else {
      g_io_drv_bits &= ~(1u << 1);
    }
  }
  {
    /* Worker 0 pushes to worker 1 inbox (SEQ_CST), then checks routed_mask & io_driver_bits */
    g_inbox_1 = 1;
    seq_fence();
#if defined(MUTANT_7)
    /* Mutant 7: omit end-of-batch routed_mask & io_driver_bits check */
#else
    if ((g_io_drv_bits & (1u << 1)) != 0u) {
      g_woke_io_1 = 1;
    }
#endif
  }
  assert(!(g_slept_forever_1 == 1 && g_woke_io_1 == 0 && (g_io_drv_bits & (1u << 1)) != 0u));

  /* 6. Verify Dekker PSO zero-lost-wakeup for `%wake-fk-affinity!` vs kevent entry */
  g_inbox_2 = 0;
  g_io_drv_bits_2 = 0;
  g_woke_io_2 = 0;
  g_slept_forever_2 = 0;

  __CPROVER_ASYNC_2: {
    g_io_drv_bits_2 |= (1u << 1);
    seq_fence();
    if (g_inbox_2 == 0) {
      g_slept_forever_2 = 1;
    } else {
      g_io_drv_bits_2 &= ~(1u << 1);
    }
  }
  {
    g_inbox_2 = 1;
    seq_fence();
#if defined(MUTANT_8)
    /* Mutant 8: omit per-worker io_driver_bits SEQ_CST check in %wake-fk-affinity! */
#else
    if ((g_io_drv_bits_2 & (1u << 1)) != 0u) {
      g_woke_io_2 = 1;
    }
#endif
  }
  assert(!(g_slept_forever_2 == 1 && g_woke_io_2 == 0 && (g_io_drv_bits_2 & (1u << 1)) != 0u));

  return 0;
}
