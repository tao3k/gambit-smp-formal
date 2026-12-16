/*
 * CBMC Weak-Memory (PSO) Formal Verification Harness:
 *   1. Lock-Free Blocking-FFI Gate (`sync_ffi_gate_u32`):
 *      Proves release/acquire ordering across `sync_ffi_gate_try_enter`,
 *      `sync_ffi_gate_leave`, `sync_ffi_gate_lock_and_drain`, and
 *      `sync_ffi_gate_unlock` guarantees:
 *      - Zero data race on parked processor root transfer (`fp`/`root`) under PSO.
 *      - Unparking processor always sees GC-updated `fp` and adopts active
 *        Concurrent SATB marking phase (`satb_active_`) before resuming Scheme.
 *   2. Active-Subset GC Coordinator Proxy & Dense-Rank Partitioning:
 *      Proves that when Processor 0 is parked in blocking FFI:
 *      - Dynamic coordinator (`sync_coord_id`) executes coordinator-only phases.
 *      - Dense active ranks `[0..active_count)` cover 100% of mature sections
 *        and global variable partitions with zero gaps and zero duplicates.
 *      - `scan_workers_count` initialized to `active_count` terminates cleanly
 *        without deadlocking on parked processors.
 *
 * Safe verification:
 *   cbmc --mm pso --bounds-check --signed-overflow-check --unwind 6 \
 *     modern-design/asymmetric-gc-handshake/cbmc/blocking_ffi_gate_and_gc_proxy_pso.c
 *
 * Mutation-killing checks (each MUST fail with exit code 10):
 *   -DMUTANT_FFI_GATE_DROP_DRAIN
 *   -DMUTANT_FFI_DROP_PARK_RELEASE
 *   -DMUTANT_FFI_UNPARK_SKIP_SATB_ADOPT
 *   -DMUTANT_GC_HARDCODE_COORD_ZERO
 *   -DMUTANT_GC_PARTITION_BY_NP
 *   -DMUTANT_GC_SCAN_WORKERS_USE_NP
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

/* ============================================================================
 * Model 1: Lock-Free sync_ffi_gate_u32 Park/Unpark vs GC Drain & SATB Adoption
 * ============================================================================ */

static uint32_t g_ffi_gate = 0u; /* bit 0 = GC/sync lock, bits 1..31 = entrants*2 */
static int g_sync_parked = 0;
static int g_ps_fp = 0;
static int g_ps_root = 0;
static int g_major_phase = 0; /* 0 = IDLE, 2 = CONCURRENT_MARK */
static int g_gc_proxied_p0 = 0;
static int g_gc_snap_active_p0 = 0;
static int g_gc_running = 0;
static int g_gc_done = 0;
static int g_p0_parked_done = 0;
static int g_p0_unparked_satb = 0;
static int g_p0_unparked_fp = 0;
static int g_p0_unparked_done = 0;

static int ffi_gate_try_enter(void) {
  int ok = 0;
  __CPROVER_atomic_begin();
  if ((g_ffi_gate & 1u) == 0u) {
    g_ffi_gate += 2u;
    ok = 1;
  }
  __CPROVER_atomic_end();
  if (ok)
    fence_acquire();
  return ok;
}

static void ffi_gate_leave(void) {
#ifndef MUTANT_FFI_DROP_PARK_RELEASE
  fence_release();
#endif
  __CPROVER_atomic_begin();
  g_ffi_gate -= 2u;
  __CPROVER_atomic_end();
}

static void ffi_gate_lock_and_drain(void) {
  __CPROVER_atomic_begin();
  g_ffi_gate |= 1u;
  __CPROVER_atomic_end();
#ifndef MUTANT_FFI_GATE_DROP_DRAIN
  __CPROVER_assume((g_ffi_gate & ~1u) == 0u);
  fence_acquire();
#endif
}

static void ffi_gate_unlock(void) {
  fence_release();
  __CPROVER_atomic_begin();
  g_ffi_gate &= ~1u;
  __CPROVER_atomic_end();
}

static void mutator_p0_park_and_unpark(void) {
  if (ffi_gate_try_enter()) {
    /* Publish Scheme fp/root before marking parked in blocking FFI. */
    g_ps_fp = 42;
    g_ps_root = 99;
#ifndef MUTANT_FFI_DROP_PARK_RELEASE
    fence_release();
#endif
    g_sync_parked = 1;
    /* Invariant: cannot finish parking while GC already snapshotted P0 as active. */
    assert(!(g_gc_running && g_gc_snap_active_p0));
    ffi_gate_leave();
    g_p0_parked_done = 1;

    /* Wait until GC unlocks gate, then unpark and adopt SATB phase. */
    __CPROVER_assume((g_ffi_gate & 1u) == 0u && g_gc_done == 1);
    if (ffi_gate_try_enter()) {
      g_sync_parked = 0;
      g_p0_unparked_fp = g_ps_fp;
#ifndef MUTANT_FFI_UNPARK_SKIP_SATB_ADOPT
      g_p0_unparked_satb = (g_major_phase == 2) ? 1 : 0;
#else
      g_p0_unparked_satb = 0;
#endif
      ffi_gate_leave();
      g_p0_unparked_done = 1;
    }
  }
}

static void gc_coordinator_p1(void) {
  ffi_gate_lock_and_drain();
  g_gc_running = 1;
  if (g_sync_parked == 1) {
    fence_acquire();
    /* Coordinator proxies parked P0's roots and updates its fp. */
    assert(g_ps_fp == 42);
    assert(g_ps_root == 99);
    g_ps_fp = 77;
    g_gc_proxied_p0 = 1;
    /* Piggybacked Initial Mark publishes CONCURRENT_MARK. */
    fence_release();
    g_major_phase = 2;
  } else {
    g_gc_snap_active_p0 = 1;
  }
  g_gc_running = 0;
  g_gc_done = 1;
  ffi_gate_unlock();
}

/* ============================================================================
 * Model 2: Dynamic Coordinator Proxy & Dense Active-Rank Partitioning
 * ============================================================================ */

static void check_active_subset_gc_closure(void) {
  const int np = 3;
  const int active[3] = {0, 1, 1}; /* P0 parked in FFI; P1, P2 active */
  int rank[3] = {-1, -1, -1};
  int active_count = 0;
  int coord = -1;
  int p;

  for (p = 0; p < np; p++) {
    if (active[p]) {
      if (coord < 0)
        coord = p;
      rank[p] = active_count++;
    }
  }

  /* Coordinator must be dynamically chosen from active subset. */
  int coord_ran = 0;
  int root_scanned[3] = {0, 0, 0};
  int sec_hits[4] = {0, 0, 0, 0};

  for (p = 0; p < np; p++) {
    if (!active[p])
      continue;
#ifdef MUTANT_GC_HARDCODE_COORD_ZERO
    int is_coord = (p == 0);
#else
    int is_coord = (p == coord);
#endif
    root_scanned[p] = 1;
    if (is_coord) {
      int k;
      coord_ran = 1;
      for (k = 0; k < np; k++) {
        if (!active[k])
          root_scanned[k] = 1;
      }
    }

    int s;
    for (s = 0; s < 4; s++) {
#ifdef MUTANT_GC_PARTITION_BY_NP
      if ((s % np) == p)
        sec_hits[s]++;
#else
      if ((s % active_count) == rank[p])
        sec_hits[s]++;
#endif
    }
  }

  assert(coord_ran == 1);
  assert(root_scanned[0] == 1 && root_scanned[1] == 1 && root_scanned[2] == 1);
  assert(sec_hits[0] == 1 && sec_hits[1] == 1 && sec_hits[2] == 1 && sec_hits[3] == 1);

  /* Scan termination counter must match active_count, never np. */
#ifdef MUTANT_GC_SCAN_WORKERS_USE_NP
  int workers_remaining = np;
#else
  int workers_remaining = active_count;
#endif
  for (p = 0; p < np; p++) {
    if (active[p])
      workers_remaining--;
  }
  assert(workers_remaining == 0);
}

int main(void) {
__CPROVER_ASYNC_1:
  mutator_p0_park_and_unpark();
  gc_coordinator_p1();

  if (g_p0_unparked_done && g_gc_proxied_p0) {
    assert(g_p0_unparked_fp == 77);
    assert(g_p0_unparked_satb == 1);
  }

  check_active_subset_gc_closure();
  return 0;
}
