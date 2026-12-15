/*
 * Program P103 (Stage M151 / Phase C204) — CBMC 6.11 --mm pso Weak-Memory Harness:
 * High-Fanout Full-P-Core Dispatch Parity, Affinity-Preserving Empty-Inbox
 * Overflow Fan-Out, P-Core-Only Tiered Surplus Wakeup, and PSO Dekker
 * Direct-Inbox Publication / Lost-Wakeup Freedom.
 *
 * Blue build (no RED_M*):
 *   cbmc --mm pso --unwind 10 fiber_p103_high_fanout_inbox_wake_pso.c  -> RC=0
 *
 * Red mutants (each must fail with RC=10):
 *   -DRED_M1 : legacy c0_no_idle gate collapses Cluster-1 at armed=256, nev=8
 *   -DRED_M2 : Prototype A spread_p=high_fanout hijacks active idle-inbox own affinity
 *   -DRED_M3 : Prototype A best_ic=4 traps fiber in non-empty peer inbox
 *   -DRED_M4 : %io-poll-ready! wakes e_bits (E-core) when p_bits == 0
 *   -DRED_M5 : missing SEQ_CST fence before post-route p_bits load -> PSO lost wakeup
 *   -DRED_M6 : relaxed inbox slot publication -> PSO stale payload read
 *   -DRED_M7 : missing armed >= 48 guard widens low-fanout (armed=12) out of Cluster-0
 *   -DRED_M8 : dropping surplus wakeup tiering under-wakes on surplus >= 8
 */

#include <assert.h>
#include <stdint.h>

#define FIBER_IO_HIGH_FANOUT_FDS 48
#define EFF_PC 8
#define HALF_P 4

#define FULL_FENCE() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")
#define REL_FENCE()  __CPROVER_fence("WWfence", "RWfence")
#define ACQ_FENCE()  __CPROVER_fence("RRfence", "RWfence")

/* --- 1. Exact dispatch routing policy model --- */
static int compute_target_p(int is_bulk, int c0_no_idle, int armed, int nev) {
#ifdef RED_M1
  int high_fanout = (!is_bulk && c0_no_idle && armed >= FIBER_IO_HIGH_FANOUT_FDS);
#elif defined(RED_M7)
  int high_fanout = (!is_bulk);
#else
  int high_fanout = (!is_bulk && armed >= FIBER_IO_HIGH_FANOUT_FDS);
#endif
  return (is_bulk || high_fanout || nev >= 16 || (c0_no_idle && nev >= 4)) ? EFF_PC : HALF_P;
}

static int compute_poller_route_all(int is_bulk, int c0_no_idle, int armed, int nev, int wid) {
  int ecore_poller = (wid >= EFF_PC && EFF_PC > 0);
  int tp = compute_target_p(is_bulk, c0_no_idle, armed, nev);
  return ecore_poller || (!is_bulk && tp == HALF_P && wid >= HALF_P && EFF_PC > HALF_P);
}

/* Returns: 1=bulk_spread, 2=owner_affinity, 3=wake_parked, 4=overflow_peer, 5=local_dq */
static int choose_route(int is_bulk, int armed, int own_ok, int own_active, int own_ic,
                        int has_pfree, int active_lt_target, int peer_min_ic) {
  int high_fanout = (!is_bulk && armed >= FIBER_IO_HIGH_FANOUT_FDS);
#ifdef RED_M2
  int spread_p = (is_bulk || high_fanout);
#else
  int spread_p = is_bulk;
#endif
#ifdef RED_M3
  int best_ic = is_bulk ? 2 : 4;
#else
  int best_ic = is_bulk ? 2 : 1;
#endif
  if (spread_p && active_lt_target && has_pfree) return 1;
  if (own_ok && own_active && own_ic == 0) return 2;
  if (active_lt_target && has_pfree) return 3;
  if ((is_bulk || high_fanout) && peer_min_ic < best_ic) return 4;
  return 5;
}

static int poll_surplus_wake_count(int surplus) {
#ifdef RED_M8
  return (surplus > 0) ? 1 : 0;
#else
  return (surplus >= 8) ? 3 : ((surplus >= 4) ? 2 : ((surplus > 0) ? 1 : 0));
#endif
}

typedef struct {
  int p_woken;
  int e_woken;
} wake_res_t;

static wake_res_t poll_ready_wake_pcore_only(uint32_t p_bits, uint32_t e_bits, int surplus) {
  int want = poll_surplus_wake_count(surplus);
  int pw = 0, ew = 0;
  for (int i = 0; i < EFF_PC && pw < want; i++) {
    uint32_t b = 1u << (unsigned)i;
    if ((p_bits & b) != 0u) {
      p_bits &= ~b;
      pw++;
    }
  }
#ifdef RED_M4
  if (pw < want && e_bits != 0u) {
    e_bits &= ~1u;
    ew++;
  }
#else
  (void)e_bits;
#endif
  wake_res_t r = { pw, ew };
  return r;
}

/* --- 2. Concurrent PSO Dekker Direct-Inbox Publication & Lost-Wakeup Protocol --- */
static int g_payload = 0;
static int g_inbox_slot = 0;      /* 0 = empty, 1 = occupied */
static int g_p_bit_parked = 0;    /* 1 = target P-core parked in p_bits */
static int g_woken_os = 0;        /* 1 = poller signaled target P-core OS futex/ulock */
static int g_consumer_saw_val = 0;
static int g_consumer_slept_forever = 0;
static int g_t1_done = 0;
static int g_t2_done = 0;

/* Producer: fiber_io_dispatch_batch_inline direct-inbox push + post-route SEQ_CST p_bits wake */
static void poller_route_thread(void) {
  g_payload = 42;
#ifndef RED_M6
  REL_FENCE();
#endif
  g_inbox_slot = 1;
#ifndef RED_M5
  FULL_FENCE(); /* SEQ_CST before checking p_bits (io/reactor.scm:495) */
#endif
  if (g_p_bit_parked) {
    g_woken_os = 1;
  }
  FULL_FENCE();
  g_t1_done = 1;
}

/* Consumer: target P-core sets p_bits (SEQ_CST), re-checks inbox_count before OS park */
static void target_pcore_thread(void) {
  g_p_bit_parked = 1;
  FULL_FENCE(); /* SEQ_CST publish in p_bits before final inbox re-check */
  if (g_inbox_slot) {
#ifndef RED_M6
    ACQ_FENCE();
#endif
    g_consumer_saw_val = g_payload;
    g_p_bit_parked = 0;
  } else {
    /* Consumer decided to sleep: safe iff producer sets g_woken_os == 1 */
    g_consumer_slept_forever = 1;
  }
  FULL_FENCE();
  g_t2_done = 1;
}

int main(void) {
  /* Part A: Deterministic & symbolic policy contracts */
  assert(compute_target_p(0, 0, 256, 8) == EFF_PC);
  assert(compute_poller_route_all(0, 0, 256, 8, 5) == 0);
  assert(compute_target_p(0, 0, 12, 4) == HALF_P);
  assert(compute_poller_route_all(0, 0, 12, 4, 5) == 1);
  assert(compute_poller_route_all(0, 0, 256, 32, 9) == 1);

  /* Active idle-inbox own affinity preserved even under high fanout + parked peer */
  assert(choose_route(0, 256, 1, 1, 0, 1, 1, 0) == 2);
  /* High-fanout overflow only pushes into empty peer inbox (peer_min_ic == 0) */
  assert(choose_route(0, 256, 0, 0, 0, 0, 0, 0) == 4);
  assert(choose_route(0, 256, 0, 0, 0, 0, 0, 1) == 5);
  assert(choose_route(0, 256, 0, 0, 0, 0, 0, 3) == 5);

  /* Tiered P-core-only surplus wakeup */
  wake_res_t w1 = poll_ready_wake_pcore_only(0x0Fu, 0x0Fu, 12);
  assert(w1.p_woken == 3 && w1.e_woken == 0);

  wake_res_t w2 = poll_ready_wake_pcore_only(0u, 0x0Fu, 6);
  assert(w2.p_woken == 0 && w2.e_woken == 0);

  /* Part B: Concurrent PSO Dekker direct-inbox publication & lost-wakeup freedom */
__CPROVER_ASYNC_1:
  poller_route_thread();
__CPROVER_ASYNC_2:
  target_pcore_thread();

  __CPROVER_assume(g_t1_done && g_t2_done);
  FULL_FENCE();

  /* If consumer saw the inbox entry, payload must be 42 (no stale PSO read) */
  if (!g_consumer_slept_forever) {
    assert(g_consumer_saw_val == 42);
  }
  /* Lost-wakeup freedom: consumer cannot sleep forever without producer signaling OS */
  assert(!(g_consumer_slept_forever && !g_woken_os));

  return 0;
}
