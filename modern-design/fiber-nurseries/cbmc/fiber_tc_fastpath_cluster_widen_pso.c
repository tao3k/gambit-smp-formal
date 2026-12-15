/*
 * fiber_p99_tc_fastpath_cluster_widen_pso.c
 *
 * CBMC 6.11 PSO weak-memory verification model for:
 *   1. Unified `tc`-aware zero-hop C fast paths (`fiber_set_tc_inline`,
 *      Detach-Before-Publish, Dekker Reclaim-Win-Only-Restore, and
 *      Freelist-Clear + Mount-After-Oneshot-Win) under concurrent
 *      parker + dispatcher + GC SATB Mark-Start.
 *   2. Saturation-aware Cluster-1 I/O widening (`fiber_io_wake_sleeper_elastic`,
 *      `fiber_io_steal_skip`, `fiber_io_dispatch_batch_inline`).
 *
 * Blue build (all guards = 1):
 *   cbmc --mm pso --bounds-check --signed-overflow-check --unsigned-overflow-check \
 *        fiber_p99_tc_fastpath_cluster_widen_pso.c
 *   -> VERIFICATION SUCCESSFUL (RC=0)
 *
 * Red mutants (each MUST FAIL with RC=10 under --mm pso):
 *   -DMUTANT_PUBLISH_BEFORE_DETACH=1   : publishes fk before detaching cur_tc (dual mount!)
 *   -DMUTANT_RESTORE_ON_RECLAIM_LOSE=1 : restores cur_tc even when reclaim CAS fails (dual mount!)
 *   -DMUTANT_NO_SUSPEND_DIRTY=1        : omits ___TC_SUSPEND_DIRTY before detach (minor GC leak!)
 *   -DMUTANT_NO_MOUNT_BARRIER=1        : omits ___TC_MOUNT_BARRIER on oneshot return (SATB leak!)
 *   -DMUTANT_NO_FREELIST_CLEAR=1       : leaves fk.tc non-zero when recycling fk (zombie tc!)
 *   -DMUTANT_NO_C0_SAT_WIDEN=1         : legacy Cluster-0 trap (starves C1 when C0 saturated!)
 *   -DMUTANT_SPURIOUS_LIGHT_WIDEN=1    : widens C1 even when C0 has spare capacity (locality break!)
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT_PUBLISH_BEFORE_DETACH
#define MUTANT_PUBLISH_BEFORE_DETACH 0
#endif
#ifndef MUTANT_RESTORE_ON_RECLAIM_LOSE
#define MUTANT_RESTORE_ON_RECLAIM_LOSE 0
#endif
#ifndef MUTANT_NO_SUSPEND_DIRTY
#define MUTANT_NO_SUSPEND_DIRTY 0
#endif
#ifndef MUTANT_NO_MOUNT_BARRIER
#define MUTANT_NO_MOUNT_BARRIER 0
#endif
#ifndef MUTANT_NO_FREELIST_CLEAR
#define MUTANT_NO_FREELIST_CLEAR 0
#endif
#ifndef MUTANT_NO_C0_SAT_WIDEN
#define MUTANT_NO_C0_SAT_WIDEN 0
#endif
#ifndef MUTANT_SPURIOUS_LIGHT_WIDEN
#define MUTANT_SPURIOUS_LIGHT_WIDEN 0
#endif
#ifndef MUTANT_THROTTLE_IDLE
#define MUTANT_THROTTLE_IDLE 0
#endif
#ifndef MUTANT_NO_RESET_NONEMPTY
#define MUTANT_NO_RESET_NONEMPTY 0
#endif
#ifndef MUTANT_EVICT_C1_WHEN_SAT
#define MUTANT_EVICT_C1_WHEN_SAT 0
#endif

extern int nondet_int(void);
extern unsigned int nondet_uint(void);

#define FENCE_SEQ_CST() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")
#define FENCE_RELEASE() __CPROVER_fence("WWfence", "RWfence")
#define FENCE_ACQUIRE() __CPROVER_fence("RRfence", "RWfence")

/* Direct-global atomic macros (zero pointer indirection for sound CBMC --mm pso) */
#define CAS_SEQ(var, expected, desired, out_ok) do { \
  __CPROVER_atomic_begin(); \
  FENCE_SEQ_CST(); \
  if ((var) == (expected)) { (var) = (desired); (out_ok) = 1; } else { (out_ok) = 0; } \
  FENCE_SEQ_CST(); \
  __CPROVER_atomic_end(); \
} while (0)

#define FETCH_ADD_SEQ(var, delta, out_old) do { \
  __CPROVER_atomic_begin(); \
  FENCE_SEQ_CST(); \
  (out_old) = (var); \
  (var) = (out_old) + (delta); \
  FENCE_SEQ_CST(); \
  __CPROVER_atomic_end(); \
} while (0)

/* ---- Shared State for Concurrent tc Handoff & GC SATB ---- */
static int tc1_shaded_epoch;
static int tc1_dirty_card;
static int tc1_active_mounts; /* MUST ALWAYS BE 0 or 1! */

static int fk1_raw_k;
static int fk1_tc_id;   /* 0 = #f, 1 = &tc1 */
static int fk1_val;

static int g_satb_active;
static int g_gc_epoch;
static int g_fd_slot;     /* 0 = empty, 1 = fk1 */
static int g_fd_gen;      /* monotonic edge epoch */
static int g_carrier0_tc;
static int g_carrier1_tc;
static int g_fk_in_pool;
static int g_pool_zombie_seen;

static inline void tc_suspend_dirty(int tid) {
  if (tid == 1) {
#if !MUTANT_NO_SUSPEND_DIRTY
    tc1_dirty_card = 1;
    FENCE_RELEASE();
#endif
  }
}

static inline void tc_mount_barrier(int tid) {
  if (tid == 1) {
#if !MUTANT_NO_MOUNT_BARRIER
    int satb = g_satb_active;
    FENCE_ACQUIRE();
    if (satb != 0) {
      int ep = g_gc_epoch;
      FENCE_ACQUIRE();
      tc1_shaded_epoch = ep;
      FENCE_RELEASE();
    }
#endif
  }
}

static inline void fiber_set_tc_c0(int new_tc) {
  int old_tc = g_carrier0_tc;
  if (old_tc != new_tc) {
    if (old_tc == 1) {
      tc_suspend_dirty(1);
      int prev;
      FETCH_ADD_SEQ(tc1_active_mounts, -1, prev);
      assert(prev == 1);
    }
    FENCE_RELEASE();
    g_carrier0_tc = new_tc;
    if (new_tc == 1) {
      int prev;
      FETCH_ADD_SEQ(tc1_active_mounts, 1, prev);
      assert(prev == 0); /* Exclusive single-carrier ownership! */
      tc_mount_barrier(1);
    }
  }
}

static inline void fiber_set_tc_c1(int new_tc) {
  int old_tc = g_carrier1_tc;
  if (old_tc != new_tc) {
    if (old_tc == 1) {
      tc_suspend_dirty(1);
      int prev;
      FETCH_ADD_SEQ(tc1_active_mounts, -1, prev);
      assert(prev == 1);
    }
    FENCE_RELEASE();
    g_carrier1_tc = new_tc;
    if (new_tc == 1) {
      int prev;
      FETCH_ADD_SEQ(tc1_active_mounts, 1, prev);
      assert(prev == 0); /* Exclusive single-carrier ownership! */
      tc_mount_barrier(1);
    }
  }
}

/* Carrier 0: fiber_io_try_park_fast_inline with cur_tc = 1 */
static void carrier0_parker(void) {
  int seen_gen = g_fd_gen;
  FENCE_ACQUIRE();
  int cur_tc = g_carrier0_tc;
  assert(cur_tc == 1);

  /* Step 1: Detach-Before-Publish */
#if !MUTANT_PUBLISH_BEFORE_DETACH
  fiber_set_tc_c0(0);
#endif

  /* Populate fk1 */
  fk1_raw_k = 101;
  fk1_tc_id = cur_tc;
  fk1_val = 0;

  /* Publish fk1 into fd_slot (SEQ_CST CAS) */
  int pub_ok = 0;
  CAS_SEQ(g_fd_slot, 0, 1, pub_ok);
  assert(pub_ok == 1);

#if MUTANT_PUBLISH_BEFORE_DETACH
  /* BUG: Carrier 1 can already claim & mount tc1 before Carrier 0 detaches! */
  fiber_set_tc_c0(0);
#endif

  /* Dekker re-check */
  FENCE_SEQ_CST();
  int g_now = g_fd_gen;
  if (g_now != seen_gen) {
    int rec_ok = 0;
    CAS_SEQ(g_fd_slot, 1, 0, rec_ok);
    if (rec_ok) {
      /* Won reclaim CAS: safe to clear fk1 and restore cur_tc */
      fk1_raw_k = 0;
      fk1_tc_id = 0;
      FENCE_RELEASE();
      g_fk_in_pool = 1;
      fiber_set_tc_c0(cur_tc);
      int satb = g_satb_active;
      FENCE_ACQUIRE();
      if (satb) {
        assert(tc1_shaded_epoch == g_gc_epoch);
      }
      fiber_set_tc_c0(0);
    } else {
      /* Lost reclaim CAS: peer owns fk1 and cur_tc! */
#if MUTANT_RESTORE_ON_RECLAIM_LOSE
      fiber_set_tc_c0(cur_tc); /* BUG: dual-mounts tc1! */
#endif
      assert(g_carrier0_tc == 0);
    }
  }
}

/* Carrier 1: edge bump + fiber_io_dispatch_batch_inline + FIBER_FK_RECYCLE_AND_TRY_ONESHOT_RETURN */
static void carrier1_dispatcher(void) {
  int old_g;
  FETCH_ADD_SEQ(g_fd_gen, 1, old_g);
  (void)old_g;

  int cl_ok = 0;
  CAS_SEQ(g_fd_slot, 1, 0, cl_ok);
  if (cl_ok) {
    /* Suspended young card MUST already be dirty before peer observes fk1 */
    FENCE_ACQUIRE();
    assert(tc1_dirty_card == 1);

    int nk = fk1_raw_k;
    int ntc = fk1_tc_id;
    assert(nk == 101 && ntc == 1);

    /* Recycle fk1: clear fields BEFORE pushing to pool */
    fk1_raw_k = 0;
#if !MUTANT_NO_FREELIST_CLEAR
    fk1_tc_id = 0;
#endif
    FENCE_RELEASE();
    g_fk_in_pool = 1;
    if (fk1_tc_id != 0) {
      g_pool_zombie_seen = 1;
    }

    /* Direct oneshot return succeeded -> mount ntc via fiber_set_tc_inline */
    fiber_set_tc_c1(ntc);

    /* Verify Yuasa SATB invariant while mounted */
    int satb = g_satb_active;
    FENCE_ACQUIRE();
    if (satb) {
      assert(tc1_shaded_epoch == g_gc_epoch);
    }

    /* Detach cleanly */
    fiber_set_tc_c1(0);
  }
  assert(g_pool_zombie_seen == 0);
}

/* ---- Part 2: Pure C Cluster-1 Saturation Widening Verification ---- */
static inline int c0_sat(uint64_t pm, uint64_t dr, uint64_t c0mask) {
  (void)dr;
  return (pm & c0mask) == 0ULL;
}

static inline int c_widen_c1_wake(int bulk, int backlog, uint64_t pm, uint64_t dr, uint64_t c0mask) {
#if MUTANT_NO_C0_SAT_WIDEN
  (void)pm; (void)dr; (void)c0mask;
  return bulk || (backlog >= 8);
#elif MUTANT_SPURIOUS_LIGHT_WIDEN
  (void)pm; (void)dr; (void)c0mask;
  return bulk || (backlog >= 2);
#else
  return bulk || (backlog >= 8) || (c0_sat(pm, dr, c0mask) && backlog >= 2);
#endif
}

static inline int c_c1_steal_skip(int armed, int bulk, int avail, uint64_t pm, uint64_t dr,
                                  int half_p, uint64_t c0mask) {
  if (!armed) return 0;
  if (bulk || avail >= 6) return 0;
#if !MUTANT_NO_C0_SAT_WIDEN
#if MUTANT_SPURIOUS_LIGHT_WIDEN
  if (avail >= 2) return 0;
#else
  if (c0_sat(pm, dr, c0mask) && avail >= 2) return 0;
#endif
#endif
  if ((pm & c0mask) != 0ULL) return 1;
  int inactive = 0;
  for (int i = 0; i < half_p; i++) {
    if (((pm | dr) & (1ULL << (unsigned int)i)) != 0ULL) inactive++;
  }
  return (half_p - inactive > 0) ? 1 : 0;
}

static inline int c_dispatch_target_p(int bulk, int nev, uint64_t pm, uint64_t dr,
                                      int half_p, int eff_p, uint64_t c0mask) {
#if MUTANT_NO_C0_SAT_WIDEN
  (void)pm; (void)dr; (void)c0mask;
  return (bulk || nev >= 16) ? eff_p : half_p;
#elif MUTANT_SPURIOUS_LIGHT_WIDEN
  (void)pm; (void)dr; (void)c0mask;
  return (bulk || nev >= 4) ? eff_p : half_p;
#else
  return (bulk || nev >= 16 || (c0_sat(pm, dr, c0mask) && nev >= 4)) ? eff_p : half_p;
#endif
}

static inline int c_poller_route_all_c1(int bulk, int tgt, uint64_t pm, uint64_t dr,
                                        int half_p, int eff_p, uint64_t c0mask) {
  (void)pm; (void)dr; (void)c0mask;
#if MUTANT_EVICT_C1_WHEN_SAT
  return !bulk && (eff_p > half_p);
#else
  return !bulk && (tgt == half_p) && (eff_p > half_p);
#endif
}

static inline int c_yield_io_needs_sched(int waiters, uint32_t drv, uint32_t nw,
                                         uint64_t last_e, uint64_t now_u, uint64_t throttle_us) {
  if (waiters > 0 && drv == 0u && nw == 0u) {
    if (throttle_us == 0ULL || last_e == 0ULL) return 1;
    if (now_u >= last_e && (now_u - last_e) >= throttle_us) return 1;
  }
  return 0;
}

static inline int c_idle_io_must_poll(int waiters, uint32_t drv, uint32_t nw,
                                      uint64_t last_e, uint64_t now_u) {
#if MUTANT_THROTTLE_IDLE
  return c_yield_io_needs_sched(waiters, drv, nw, last_e, now_u, 10ULL);
#else
  (void)last_e; (void)now_u;
  return (waiters > 0 && drv == 0u && nw == 0u) ? 1 : 0;
#endif
}

static void verify_cluster_widening(void) {
  int half_p = 4, eff_p = 8;
  uint64_t c0mask = 0xFULL;
  unsigned int pm_u = nondet_uint() & 0xFFu;
  unsigned int dr_u = nondet_uint() & 0xFFu;
  int bulk = nondet_int() & 1;
  int backlog = nondet_int();
  int nev = nondet_int();
  if (backlog < 0 || backlog > 32) return;
  if (nev < 0 || nev > 32) return;
  uint64_t pm = (uint64_t)pm_u;
  uint64_t dr = (uint64_t)dr_u;

  int sat = c0_sat(pm, dr, c0mask);
  int w = c_widen_c1_wake(bulk, backlog, pm, dr, c0mask);
  int sk = c_c1_steal_skip(1, bulk, backlog, pm, dr, half_p, c0mask);
  int tgt = c_dispatch_target_p(bulk, nev, pm, dr, half_p, eff_p, c0mask);
  int evict = c_poller_route_all_c1(bulk, tgt, pm, dr, half_p, eff_p, c0mask);

  if (sat && backlog >= 2) {
    assert(w == 1);
    assert(sk == 0);
  }
  if (sat && nev >= 4) {
    assert(tgt == eff_p);
    assert(evict == 0);
  }
  if (!bulk && !sat && backlog < 6 && nev < 16) {
    assert(w == 0);
    assert(tgt == half_p);
  }

  /* Verify Part 3: yield empty-poll throttle & unthrottled idle poll */
  int waiters = nondet_int();
  if (waiters < 0 || waiters > 32) return;
  uint32_t drv_lk = nondet_uint() & 1u;
  uint32_t nw_lk = nondet_uint() & 1u;
  int n_ev = nondet_int();
  if (n_ev < 0 || n_ev > 16) return;
  uint64_t t0 = 1000ULL;
  uint64_t dt = (uint64_t)(nondet_uint() & 31u);
  uint64_t last_e;
#if MUTANT_NO_RESET_NONEMPTY
  last_e = t0; /* BUG: fails to clear last_empty_us when n_ev > 0 */
#else
  last_e = (n_ev == 0) ? t0 : 0ULL;
#endif
  uint64_t now_u = t0 + dt;

  if (waiters > 0 && drv_lk == 0u && nw_lk == 0u) {
    assert(c_idle_io_must_poll(waiters, drv_lk, nw_lk, last_e, now_u) == 1);
    if (n_ev > 0) {
      assert(c_yield_io_needs_sched(waiters, drv_lk, nw_lk, last_e, now_u, 10ULL) == 1);
    }
    if (dt >= 10ULL) {
      assert(c_yield_io_needs_sched(waiters, drv_lk, nw_lk, last_e, now_u, 10ULL) == 1);
    }
  }
  if (waiters == 0) {
    assert(c_yield_io_needs_sched(waiters, drv_lk, nw_lk, last_e, now_u, 10ULL) == 0);
  }
}

int main(void) {
  int satb_on = nondet_int() & 1;
  g_satb_active = satb_on;
  g_gc_epoch = satb_on ? 2 : 1;
  g_fd_slot = 0;
  g_fd_gen = 1;
  g_carrier0_tc = 1;
  g_carrier1_tc = 0;
  g_fk_in_pool = 0;
  g_pool_zombie_seen = 0;

  tc1_shaded_epoch = 1;
  tc1_dirty_card = 0;
  tc1_active_mounts = 1;
  fk1_raw_k = 0;
  fk1_tc_id = 0;
  fk1_val = 0;

  __CPROVER_ASYNC_0: carrier0_parker();
  __CPROVER_ASYNC_1: carrier1_dispatcher();

  verify_cluster_widening();
  return 0;
}
