/* protocol (runtime / runtime):
 * CBMC 6.11 PSO Weak-Memory Verification for Unified Elastic Cluster-0 I/O Wakeup
 * & Two-Tier (Cluster-1 + E-Core) Steal-Abstention Discipline.
 *
 * Base Proofs (all MUST return RC=0):
 * PROOF=1: Live I/O micro-backlog (< 8) with active_p >= half_p suppresses Cluster-1 & E-core wakes
 * PROOF=2: Live I/O backlog >= 8 elastically wakes Cluster-1; backlog >= 16 wakes E-core when p_bits == 0
 * PROOF=3: Cluster-1 small-steal abstention (< 6) wakes parked Cluster-0 & falls back deadlock-free when active_c0 == 0
 * PROOF=4: E-core small-steal abstention (< 16) wakes parked P-core & falls back deadlock-free when active_p == 0
 * PROOF=5: Non-I/O (armed_count == 0) preserves full P+E waking and zero steal abstention
 * PROOF=6: PSO Dekker race between Cluster-0 parking and push+elastic-wake (zero lost wakeup)
 *
 * Fault-Injection Mutants (all MUST FAIL RC=10):
 * MUTANT=1: Wake e_bits unconditionally on backlog == 1 during live I/O (old leak)
 * MUTANT=2: Cluster-1 skips steal even when active_c0 == 0 and parked_c0 == 0 (deadlock!)
 * MUTANT=3: E-core skips steal even when active_p == 0 and parked_p == 0 (deadlock!)
 * MUTANT=4: Use static io_installed != 0 instead of live armed_count > 0 (starves non-I/O E-cores!)
 * MUTANT=5: Omit Cluster-0 wake when Cluster-1 skips with parked_c0 != 0 (lost work!)
 * MUTANT=6: Missing Dekker seq_cst fence between push and p_bits load under PSO (lost wakeup!)
 */

#include <assert.h>
#include <stdint.h>

#ifndef PROOF
#define PROOF 0
#endif
#ifndef MUTANT
#define MUTANT 0
#endif

static inline void seq_fence(void) { __atomic_thread_fence(__ATOMIC_SEQ_CST); }

#define NW 6       /* 0,1 = C0 (half_p=2); 2,3 = C1 (eff_pc=4); 4,5 = E-core */
#define HALF_P 2
#define EFF_PC 4

static int io_installed;
static int io_armed_count;
static int p_bits;      /* bitmask of parked P-cores [0..3] */
static int e_bits;      /* bitmask of parked E-cores [4..5] */
static int io_drv_bits; /* bitmask of worker in kevent */
static int woke_wid;

/* PSO Dekker globals for PROOF=6 / MUTANT=6 */
static int dq_published;
static int c0_parked;
static int woken_by_prod;
static int seen_by_cons;
static int prod_done;

static int popcnt4(int m) {
  int c = 0;
  for (int i = 0; i < 4; i++) if ((m >> i) & 1) c++;
  return c;
}

static int ctz6(int m) {
  for (int i = 0; i < 6; i++) if ((m >> i) & 1) return i;
  return -1;
}

static int io_armed_live(void) {
#if MUTANT == 4
  return io_installed != 0;
#else
  return io_armed_count > 0;
#endif
}

static void elastic_wake(int backlog) {
  woke_wid = -1;
  if (backlog <= 0) return;
  int pmask = (1 << EFF_PC) - 1;
  int active_p = EFF_PC - popcnt4((p_bits | io_drv_bits) & pmask);
  if (io_armed_live()) {
#if MUTANT == 1
    /* Old leaky wake: wakes p_bits then unconditionally falls back to e_bits */
    if (p_bits) { int w = ctz6(p_bits); p_bits &= ~(1 << w); woke_wid = w; return; }
    if (e_bits) { int w = ctz6(e_bits); e_bits &= ~(1 << w); woke_wid = w; return; }
    return;
#else
    if (backlog < 8 && active_p >= HALF_P) return;
    if (p_bits) { int w = ctz6(p_bits); p_bits &= ~(1 << w); woke_wid = w; return; }
    if (active_p <= 0 || backlog >= 16) {
      if (e_bits) { int w = ctz6(e_bits); e_bits &= ~(1 << w); woke_wid = w; return; }
    }
    return;
#endif
  } else {
    if (p_bits) { int w = ctz6(p_bits); p_bits &= ~(1 << w); woke_wid = w; return; }
    if (e_bits) { int w = ctz6(e_bits); e_bits &= ~(1 << w); woke_wid = w; return; }
  }
}

static int io_steal_skip(int wid, int avail) {
  woke_wid = -1;
  if (!io_armed_live()) return 0;
  int pmask = (1 << EFF_PC) - 1;
  int c0mask = (1 << HALF_P) - 1;
  int active_p = EFF_PC - popcnt4((p_bits | io_drv_bits) & pmask);
  int active_c0 = HALF_P - popcnt4((p_bits | io_drv_bits) & c0mask);
  if (wid >= EFF_PC) {
    if (avail >= 16) return 0;
    if (p_bits & pmask) { int w = ctz6(p_bits & pmask); p_bits &= ~(1 << w); woke_wid = w; return 1; }
#if MUTANT == 3
    return 1; /* Fault: skip even when active_p == 0 -> deadlock! */
#else
    return active_p > 0;
#endif
  }
  if (wid >= HALF_P) {
    if (avail >= 6) return 0;
    if (p_bits & c0mask) {
#if MUTANT == 5
      return 1; /* Fault: skip without waking parked C0! */
#else
      int w = ctz6(p_bits & c0mask); p_bits &= ~(1 << w); woke_wid = w; return 1;
#endif
    }
#if MUTANT == 2
    return 1; /* Fault: skip even when active_c0 == 0 -> deadlock! */
#else
    return active_c0 > 0;
#endif
  }
  return 0;
}

static void pso_producer(void) {
  dq_published = 1;
#if MUTANT == 6
  /* Fault: missing seq_cst fence under PSO */
#else
  seq_fence();
#endif
  if (c0_parked) woken_by_prod = 1;
  seq_fence();
  prod_done = 1;
}

static void pso_consumer_c0(void) {
  c0_parked = 1;
#if MUTANT == 6
  /* Fault: missing seq_cst fence under PSO */
#else
  seq_fence();
#endif
  if (dq_published) seen_by_cons = 1;
}

int main(void) {
#if PROOF == 1 || MUTANT == 1
  /* Cluster-0 active (0,1), Cluster-1 parked (2,3), E-cores parked (4,5); live I/O backlog=2 */
  io_installed = 1; io_armed_count = 1;
  p_bits = (1 << 2) | (1 << 3);
  e_bits = (1 << 4) | (1 << 5);
  io_drv_bits = 0;
  elastic_wake(2);
  assert(woke_wid == -1);
  /* Even if all P-cores busy (p_bits == 0), backlog=4 must NOT wake E-cores */
  p_bits = 0;
  elastic_wake(4);
  assert(woke_wid == -1);

#elif PROOF == 2
  /* Burst backlog=8 wakes Cluster-1; burst backlog=16 with p_bits==0 wakes E-core */
  io_installed = 1; io_armed_count = 1;
  p_bits = (1 << 2) | (1 << 3);
  e_bits = (1 << 4) | (1 << 5);
  io_drv_bits = 0;
  elastic_wake(8);
  assert(woke_wid == 2);
  p_bits = 0;
  elastic_wake(16);
  assert(woke_wid == 4);

#elif PROOF == 3 || MUTANT == 2 || MUTANT == 5
  /* Case A: Cluster-1 sees parked C0 (bit 1) -> wakes C0 and skips */
  io_installed = 1; io_armed_count = 1;
  p_bits = (1 << 1); e_bits = 0; io_drv_bits = (1 << 0);
  int sk1 = io_steal_skip(2, 3);
  assert(sk1 == 1 && woke_wid == 1);
  /* Case B: All C0 blocked in kevent (active_c0 == 0, parked_c0 == 0) -> MUST NOT skip! */
  p_bits = 0; io_drv_bits = (1 << 0) | (1 << 1);
  int sk2 = io_steal_skip(2, 3);
  assert(sk2 == 0);

#elif PROOF == 4 || MUTANT == 3
  /* Case A: E-core sees active P-core -> skips avail < 16 */
  io_installed = 1; io_armed_count = 1;
  p_bits = 0; e_bits = 0; io_drv_bits = (1 << 2);
  int sk1 = io_steal_skip(4, 8);
  assert(sk1 == 1);
  /* Case B: All P-cores in kevent (active_p == 0, parked_p == 0) -> MUST NOT skip! */
  io_drv_bits = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3);
  int sk2 = io_steal_skip(4, 8);
  assert(sk2 == 0);

#elif PROOF == 5 || MUTANT == 4
  /* Persistent runtime after I/O finishes: io_installed=1, io_armed_count=0 -> E-cores MUST wake & steal! */
  io_installed = 1; io_armed_count = 0;
  p_bits = 0; e_bits = (1 << 4); io_drv_bits = 0;
  elastic_wake(1);
  assert(woke_wid == 4);
  assert(io_steal_skip(4, 1) == 0);
  assert(io_steal_skip(2, 1) == 0);

#elif PROOF == 6 || MUTANT == 6
  dq_published = 0; c0_parked = 0; woken_by_prod = 0; seen_by_cons = 0; prod_done = 0;
  __CPROVER_ASYNC_1: pso_producer();
  pso_consumer_c0();
  __CPROVER_assume(prod_done == 1);
  seq_fence();
  assert(woken_by_prod == 1 || seen_by_cons == 1);
#endif
  return 0;
}
