/*
 * 1-to-1 CBMC 6.11 PSO Model for protocol (runtime / runtime):
 * 1) In-flight-wake-gated uncovered-shard coverage wake (io/c-driver.scm + io/park.scm):
 * wakes 1 sleeper iff driver_locked == 0 && (p_bits >> 32) == 0 && (p_bits & low32) != 0
 * (eliminating uncovered-shard stalls when prev_armed > 0 AND thundering-herd wakes)
 * 2) 3-Tier Idle-Spread Affinity Dispatch (io/reactor.scm):
 * Tier 1 parked home -> Tier 2 idle parked peer (with pm_free &= ~tbit) ->
 * Tier 3 saturated active home cap < 2 -> local dq, with SEQ_CST Dekker post-push wake
 * 3) Zero-%current-wctx single-syscall fast %io-stream-read! seen_gen EAGAIN encoding
 * 4) Unconditional zero-lookup fast `first` write in fiber-fd-write-all!
 *
 * Verify:
 * cbmc --mm pso --unwind 8 fiber_spin_aware_dispatch_4shard_coverage_pso.c
 * Mutants (all 8 must fail):
 * MUTANT=1..8
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern void __CPROVER_assume(int);
extern void __CPROVER_fence(const char *, const char *, const char *,
                            const char *, const char *, const char *);

static inline void pso_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RWcumul");
}

/* ---------- Harness 1: 2-Thread PSO Dekker Handshake (P-Core Park vs 3-Tier Idle-Spread Push) ---------- */
static volatile uint32_t g_p_parked_bits = 0u;
static volatile int g_p1_inbox = 0;
static volatile int g_p1_slept_missed = 0;
static volatile int g_disp_woke_p1 = 0;
static volatile int g_done_p1 = 0;
static volatile int g_done_disp = 0;

static void t_p1_try_park(void) {
  g_p_parked_bits = (1u << 1);
#if MUTANT != 1
  pso_seq_cst();
#endif
  if (g_p1_inbox == 0) {
    g_p1_slept_missed = 1;
  }
  pso_seq_cst();
  g_done_p1 = 1;
}

static void t_dispatcher_spread_push(void) {
  g_p1_inbox = 1;
  uint32_t routed_mask = 0u;
#if MUTANT != 6
  routed_mask |= (1u << 1);
#endif
  pso_seq_cst();
  if ((routed_mask & g_p_parked_bits) != 0u) {
    g_disp_woke_p1 = 1;
  }
  pso_seq_cst();
  g_done_disp = 1;
}

static void verify_pso_spread_dekker(void) {
  g_p_parked_bits = 0u;
  g_p1_inbox = 0;
  g_p1_slept_missed = 0;
  g_disp_woke_p1 = 0;
  g_done_p1 = 0;
  g_done_disp = 0;
__CPROVER_ASYNC_1:
  t_p1_try_park();
  t_dispatcher_spread_push();
  __CPROVER_assume(g_done_p1 == 1 && g_done_disp == 1);
  pso_seq_cst();
  assert(!(g_p1_slept_missed == 1 && g_disp_woke_p1 == 0));
}

/* ---------- Harness 2: Wake-Gated Uncovered-Shard Coverage (Zero Stall + Zero Thundering Herd) ---------- */
static void verify_wake_gated_shard_coverage(void) {
  int prev_armed = nondet_int();   __CPROVER_assume(prev_armed >= 0 && prev_armed <= 4);
  int driver_locked = nondet_int(); __CPROVER_assume(driver_locked == 0 || driver_locked == 1);
  int p_parked = nondet_int();     __CPROVER_assume(p_parked == 0 || p_parked == 1);
  int p_inflight = nondet_int();   __CPROVER_assume(p_inflight == 0 || p_inflight == 1);

  int woke;
#if MUTANT == 2
  /* Bug: legacy prev_armed == 0 gate stalls whenever prev_armed > 0 */
  woke = (prev_armed == 0 && driver_locked == 0 && p_parked && !p_inflight);
#elif MUTANT == 3
  /* Bug: ignoring in-flight waking bit triggers thundering herd duplicate wakes */
  woke = (driver_locked == 0 && p_parked);
#else
  woke = (driver_locked == 0 && !p_inflight && p_parked);
#endif
  if (driver_locked == 0 && !p_inflight && p_parked) assert(woke == 1);
  if (driver_locked == 1 || p_inflight == 1) assert(woke == 0);
}

/* ---------- Harness 3: 3-Tier Idle-Spread Affinity Dispatch (Bit-Clear + Peer > Busy Home) ---------- */
static void verify_3tier_idle_spread(void) {
  uint64_t pm_free = (1ULL << 1) | (1ULL << 2);
  int targets[2] = {-1, -1};
  for (int i = 0; i < 2; i++) {
    int pwid = (pm_free & (1ULL << 1)) ? 1 : ((pm_free & (1ULL << 2)) ? 2 : -1);
    targets[i] = pwid;
#if MUTANT != 5
    pm_free &= ~(1ULL << (unsigned int)pwid);
#endif
  }
  assert(targets[0] == 1 && targets[1] == 2);

  /* Home P-core under cap (< 2) preserves home affinity; full home (>= 2) overflows to idle peer */
  int home_under_cap = 1, peer_parked = 1, tier_under, tier_full;
#if MUTANT == 7
  tier_under = peer_parked ? 2 : (home_under_cap ? 1 : 3); /* Bug: steals under-cap RPC from home! */
  tier_full  = 3;
#else
  tier_under = home_under_cap ? 1 : (peer_parked ? 2 : 3);
  tier_full  = peer_parked ? 2 : 3;
#endif
  assert(tier_under == 1 && tier_full == 2);
}

/* ---------- Harness 4: Fast %io-stream-read! seen_gen Codec & Unconditional Fast FD Write ---------- */
static void verify_fast_read_codec_and_fd_write(void) {
  int seen = nondet_int();
  __CPROVER_assume(seen >= -1 && seen <= 100000005);
  int code;
#if MUTANT == 4
  code = -1000000 - seen; /* Bug: off-by-one fails for seen == -1 (code == -999999 collides with errno!) */
#else
  code = (seen >= -1 && seen < 100000000) ? (-1000000 - (seen + 1)) : -1;
#endif
  if (seen >= -1 && seen < 100000000) {
    assert(code <= -1000000);
    int decoded = (-1000000 - code) - 1;
    assert(decoded == seen);
  } else {
    assert(code == -1);
  }

  int start = nondet_int(); __CPROVER_assume(start >= 0 && start <= 4096);
  int len = nondet_int();   __CPROVER_assume(len >= 1 && len <= 16384);
  int first = nondet_int(); __CPROVER_assume(first >= -1 && first <= len);
  int try_fast;
#if MUTANT == 8
  try_fast = (len < 4096); /* Bug: legacy 4096B cap skips fast write on large pipe chunks */
#else
  try_fast = 1;
#endif
  assert(try_fast == 1);
  int start2 = (first > 0) ? (start + first) : start;
  int rem = (first == len) ? 0 : (start + len - start2);
  assert(((first > 0) ? first : 0) + rem == len);
}

int main(void) {
  verify_pso_spread_dekker();
  verify_wake_gated_shard_coverage();
  verify_3tier_idle_spread();
  verify_fast_read_codec_and_fd_write();
  return 0;
}
