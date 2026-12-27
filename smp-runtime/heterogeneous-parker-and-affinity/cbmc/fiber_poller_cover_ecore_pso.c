/* protocol (runtime / runtime):
 * CBMC 6.11 PSO Weak-Memory Verification for:
 * 1. Exact target-shard cover handoff (cov -> target_shard) & abort-wait recovery
 * 2. Cluster-1 poller inbox routing + Dekker p_bits wakeup soundness under PSO
 * 3. Live-armed E-core I/O quiescence & deadlock-free active_p == 0 fallback
 * 4. Bulk-I/O E-core cover allowance when all P-cores busy
 * 5. Non-I/O (armed_count == 0) full P+E wake preservation on persistent runtimes
 *
 * Run base proofs (all MUST return RC=0):
 * cbmc --mm pso --unwind 24 -DPROOF=1..6 fiber_poller_cover_ecore_pso.c
 * Run fault-injection mutants (all MUST fail RC=10):
 * cbmc --mm pso --unwind 24 -DMUTANT=1..8 fiber_poller_cover_ecore_pso.c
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

#define NW 4      /* 0,1 = P-Cluster 0 (half_p=2); 2 = P-Cluster 1 (pc=3); 3 = E-core */
#define HALF_P 2
#define PCORES 3
#define NS 2

typedef struct {
  uint32_t armed_count;
  uint32_t waiters_count;
  uint32_t driver_locked;
  uint32_t cover_waking;
} shard_t;

typedef struct {
  uint64_t p_bits;
  uint64_t e_bits;
  uint64_t io_driver_bits;
  int32_t  cover_shard[NW];
  int32_t  inbox[NW];
  int32_t  inbox_count[NW];
  uint32_t seq[NW];
  shard_t  shards[NS];
  int      io_installed;
} state_t;

static state_t g;

static inline int io_armed_live(void) {
#if MUTANT == 7
  /* Fault: check static ior != NULL instead of live armed_count > 0 */
  return g.io_installed != 0;
#else
  for (int i = 0; i < NS; i++) {
    if (__atomic_load_n(&g.shards[i].armed_count, __ATOMIC_RELAXED) > 0u) return 1;
  }
  return 0;
#endif
}

static inline int leave_wait(int tier, int wid) {
  uint64_t *bp = tier ? &g.e_bits : &g.p_bits;
  uint64_t both = (1ULL << wid) | (1ULL << (wid + 32));
  __atomic_fetch_and(bp, ~both, __ATOMIC_SEQ_CST);
  int32_t cs = __atomic_exchange_n(&g.cover_shard[wid], 0, __ATOMIC_SEQ_CST);
#if MUTANT != 2
  if (cs > 0) {
    int si = cs - 1;
    uint32_t exp = (uint32_t)(wid + 2);
    (void)__atomic_compare_exchange_n(&g.shards[si].cover_waking, &exp, 0u, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
  }
#endif
  return (int)cs;
}

static inline int ensure_shard_covered(int si, int allow_e) {
  shard_t *sh = &g.shards[si];
  if (__atomic_load_n(&sh->waiters_count, __ATOMIC_SEQ_CST) == 0u ||
      __atomic_load_n(&sh->driver_locked, __ATOMIC_SEQ_CST) != 0u) return 0;
  uint32_t exp = 0u;
  if (!__atomic_compare_exchange_n(&sh->cover_waking, &exp, 1u, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) return 0;
  int wid = -1;
  uint64_t *bp = &g.p_bits;
  uint64_t cur = __atomic_load_n(bp, __ATOMIC_SEQ_CST);
  uint32_t pm = (uint32_t)cur;
  if (pm != 0u) {
    wid = (pm & 1u) ? 0 : ((pm & 2u) ? 1 : 2);
    uint64_t bit = 1ULL << wid;
    uint64_t des = (cur & ~bit) | (bit << 32);
    if (!__atomic_compare_exchange_n(bp, &cur, des, 0, __ATOMIC_SEQ_CST, __ATOMIC_ACQUIRE)) wid = -1;
  } else if (allow_e) {
    bp = &g.e_bits;
    cur = __atomic_load_n(bp, __ATOMIC_SEQ_CST);
    pm = (uint32_t)cur;
    if (pm != 0u) {
      wid = 3;
      uint64_t bit = 1ULL << wid;
      uint64_t des = (cur & ~bit) | (bit << 32);
      if (!__atomic_compare_exchange_n(bp, &cur, des, 0, __ATOMIC_SEQ_CST, __ATOMIC_ACQUIRE)) wid = -1;
    }
  }
  if (wid < 0) {
    uint32_t e1 = 1u;
    (void)__atomic_compare_exchange_n(&sh->cover_waking, &e1, 0u, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
    return 0;
  }
  int32_t cs0 = 0;
  if (__atomic_compare_exchange_n(&g.cover_shard[wid], &cs0, si + 1, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
    __atomic_store_n(&sh->cover_waking, (uint32_t)(wid + 2), __ATOMIC_SEQ_CST);
    __atomic_fetch_add(&g.seq[wid], 1u, __ATOMIC_SEQ_CST);
    return 1;
  }
  uint32_t e1 = 1u;
  (void)__atomic_compare_exchange_n(&sh->cover_waking, &e1, 0u, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
  return 0;
}

static inline int acquire_shard(int wid, int target_shard) {
#if MUTANT == 1
  /* Fault ( bug): ignore target_shard and probe wid % NS first */
  (void)target_shard;
  int start = wid % NS;
#else
  int start = (target_shard >= 0 && target_shard < NS) ? target_shard : (wid % NS);
#endif
  for (int k = 0; k < NS; k++) {
    int si = (start + k) % NS;
    shard_t *sh = &g.shards[si];
    if (__atomic_load_n(&sh->armed_count, __ATOMIC_ACQUIRE) == 0u) continue;
    uint32_t exp = 0u;
    if (__atomic_compare_exchange_n(&sh->driver_locked, &exp, 1u, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
      __atomic_store_n(&sh->cover_waking, 0u, __ATOMIC_RELEASE);
      return si;
    }
  }
  return -1;
}

/* ==================== P1: Target-Shard Handoff ==================== */
#if PROOF == 1 || MUTANT == 1
int main(void) {
  g.shards[0].armed_count = 1; g.shards[0].waiters_count = 0; g.shards[0].driver_locked = 0;
  g.shards[1].armed_count = 1; g.shards[1].waiters_count = 1; g.shards[1].driver_locked = 0;
  /* Even worker wid=0 is parked; woken specifically to cover shard 1! */
  g.p_bits = 1ULL;
  int woken = ensure_shard_covered(1, 0);
  assert(woken == 1);
  int cov = leave_wait(0, 0);
  assert(cov == 2);
  int acq = acquire_shard(0, cov - 1);
  assert(acq == 1);
  assert(g.shards[1].driver_locked == 1u);
  assert(g.shards[1].cover_waking == 0u);
  return 0;
}
#endif

/* ==================== P2: Abort-Wait Cover Recovery ==================== */
#if PROOF == 2 || MUTANT == 2
int main(void) {
  g.shards[1].armed_count = 1; g.shards[1].waiters_count = 1; g.shards[1].driver_locked = 0;
  /* Both wid=0 and wid=1 parked; wid=0 claimed for shard 1, then aborts wait due to work */
  g.p_bits = 3ULL;
  assert(ensure_shard_covered(1, 0) == 1);
  int cov = leave_wait(0, 0);
  assert(cov == 2);
  /* wid=0 took another task and re-calls ensure_shard_covered(1) -> must wake wid=1! */
  int rewoken = ensure_shard_covered(1, 0);
  assert(rewoken == 1);
  assert(g.cover_shard[1] == 2);
  return 0;
}
#endif

/* ==================== P3: Poller Inbox Route & Dekker Wake under PSO ==================== */
#if PROOF == 3 || MUTANT == 3 || MUTANT == 8
static volatile uint64_t p3_p_bits = 0ULL;
static volatile int p3_inbox = 0;
static volatile int p3_inbox_count = 0;
static volatile int p3_seq = 0;
static volatile int t0_woken = 0;
static volatile int t0_ran_task = 0;
static volatile int poller_local_task = 0;
static volatile int t0_done = 0;
static volatile int t1_done = 0;

static void worker0_park_thread(void) {
  /* Worker 0 publishes p_bits bit 0, fences, then checks inbox_count */
  p3_p_bits = 1ULL;
  seq_fence();
  int cnt = p3_inbox_count;
  if (cnt > 0) {
    p3_p_bits = 0ULL;
    int got = 0;
    __CPROVER_atomic_begin();
    if (p3_inbox == 1) { p3_inbox = 0; p3_inbox_count = 0; got = 1; }
    __CPROVER_atomic_end();
    if (got) t0_ran_task = 1;
  } else {
    seq_fence();
    if (p3_seq > 0) {
      t0_woken = 1;
      int got = 0;
      __CPROVER_atomic_begin();
      if (p3_inbox == 1) { p3_inbox = 0; p3_inbox_count = 0; got = 1; }
      __CPROVER_atomic_end();
      if (got) t0_ran_task = 1;
    }
  }
  seq_fence();
  t0_done = 1;
}

static void poller2_route_thread(void) {
  /* Poller wid=2 routes micro-RPC event directly to Cluster-0 worker 0 */
  int routed = 0;
#if MUTANT == 3
  /* Fault: plain relaxed stores without seq_cst fence before p_bits load under PSO */
  p3_inbox = 1;
  p3_inbox_count = 1;
  routed = 1;
#else
  __CPROVER_atomic_begin();
  if (p3_inbox == 0) { p3_inbox = 1; p3_inbox_count = 1; routed = 1; }
  __CPROVER_atomic_end();
  seq_fence();
#endif
#if MUTANT == 8
  /* Fault: duplicate execution — also keep task locally after routing */
  poller_local_task = 1;
#else
  if (!routed) poller_local_task = 1;
#endif
  if (routed) {
    uint64_t pm = p3_p_bits;
    if (pm & 1ULL) {
      __CPROVER_atomic_begin(); p3_seq++; __CPROVER_atomic_end();
      t0_woken = 1;
    }
  }
  seq_fence();
  t1_done = 1;
}

int main(void) {
  __CPROVER_ASYNC_1: worker0_park_thread();
  poller2_route_thread();
  __CPROVER_assume(t0_done == 1);
  __CPROVER_assume(t1_done == 1);
  seq_fence();
  int woke_or_ran = (t0_ran_task || t0_woken);
  assert(woke_or_ran || poller_local_task);
  assert(!(t0_ran_task && poller_local_task));
  assert(!poller_local_task);
  return 0;
}
#endif

/* ==================== P4: E-Core Steal Guard Liveness ==================== */
#if PROOF == 4 || MUTANT == 4 || MUTANT == 5
static int ecore_steal_decision(int backlog, int *woke_p_out) {
  *woke_p_out = 0;
  if (!io_armed_live()) return 1;
  uint64_t pm = (uint64_t)(uint32_t)__atomic_load_n(&g.p_bits, __ATOMIC_ACQUIRE);
  uint64_t drv = __atomic_load_n(&g.io_driver_bits, __ATOMIC_ACQUIRE);
  uint64_t pmask = (1ULL << PCORES) - 1ULL;
  int active_p = PCORES - __builtin_popcountll((pm | drv) & pmask);
  if (pm != 0ULL) {
#if MUTANT != 5
    /* Wake an idle P-core to take the task instead of running it on E-core */
    *woke_p_out = 1;
#endif
    return 0;
  }
#if MUTANT == 4
  /* Fault: refuse steal even when all P-cores are parked in io_driver_bits (active_p == 0)! */
  if (backlog < 8) return 0;
#else
  if (active_p > 0 && backlog < 8) return 0;
#endif
  return 1;
}

int main(void) {
  g.shards[0].armed_count = 1;
  int woke_p = 0;
  /* Case A: 1 idle P-core, small backlog -> E-core MUST decline AND wake P-core */
  g.p_bits = 1ULL; g.io_driver_bits = 0ULL;
  int steal_a = ecore_steal_decision(2, &woke_p);
  assert(steal_a == 0 && woke_p == 1);
  /* Case B: All P-cores stuck in blocking kevent (p_bits=0, drv=all 3 P-cores, active_p=0) -> E-core MUST steal! */
  g.p_bits = 0ULL; g.io_driver_bits = 7ULL;
  int steal_b = ecore_steal_decision(1, &woke_p);
  assert(steal_b == 1);
  /* Case C: All P-cores busy with deep backlog >= 8 -> E-core helps! */
  g.p_bits = 0ULL; g.io_driver_bits = 0ULL;
  int steal_c = ecore_steal_decision(8, &woke_p);
  assert(steal_c == 1);
  return 0;
}
#endif

/* ==================== P5: Bulk I/O E-Core Cover when All P-Cores Busy ==================== */
#if PROOF == 5 || MUTANT == 6
int main(void) {
  g.shards[0].armed_count = 1;
  g.shards[0].waiters_count = 2;
  g.shards[0].driver_locked = 0;
  /* All P-cores busy (p_bits = 0), E-core wid=3 parked in e_bits */
  g.p_bits = 0ULL;
  g.e_bits = (1ULL << 3);
  int has_bulk = 1;
#if MUTANT == 6
  /* Fault ( bug): skip ensure_covered whenever p_bits == 0, even for bulk I/O */
  int woke = ((uint32_t)g.p_bits != 0u) ? ensure_shard_covered(0, 0) : 0;
#else
  int woke = (((uint32_t)g.p_bits != 0u) || has_bulk) ? ensure_shard_covered(0, has_bulk) : 0;
#endif
  assert(woke == 1);
  assert(g.cover_shard[3] == 1);
  return 0;
}
#endif

/* ==================== P6: Post-I/O Persistent Runtime Non-I/O Full Wake ==================== */
#if PROOF == 6 || MUTANT == 7
int main(void) {
  /* Persistent runtime had I/O earlier (io_installed = 1), now all FDs closed (armed_count = 0) */
  g.io_installed = 1;
  g.shards[0].armed_count = 0;
  g.shards[1].armed_count = 0;
  int allow_e_spawn = !io_armed_live();
  assert(allow_e_spawn == 1);
  return 0;
}
#endif
