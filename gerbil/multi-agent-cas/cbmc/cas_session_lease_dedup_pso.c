/*
 * cas_session_lease_dedup_pso.c
 *
 * CBMC --mm pso weak-memory verification harness for Round 11 CAS & make.ss
 * robustness hardening:
 *   1. ProjectionSession flock-merged delta flush (`projection.ss`):
 *      Concurrent agents building disjoint packages into a shared `libdir` reload
 *      `cas-projection.sexp` under `with-projection-lock` and merge ONLY dirty
 *      `(pkg, mod-id)` deltas (zero lost updates).
 *   2. GC Birth-Grace on Deduplicated Old Blobs (`store.ss`):
 *      A freshly published young manifest deduplicating onto an older blob refreshes
 *      the blob mtime AND GC transitively pins blobs of young manifests before Step 2.
 *   3. Append-Only OS Lease Self-Heal (`store.ss`):
 *      `cas-lease-pin-many!` never creates a headerless `.lease` file; if the file
 *      disappeared, it rewrites the full header + all pinned keys atomically.
 *   4. Two-Level C-FFI Depfile Missing-Header Gate & `gxtest` `(spec: ...)` Closure
 *      (`stat-index.ss`, `test-cache.ss`):
 *      Vanished headers abort depfile publication; filtered `.ssi` imports track
 *      transitive providers.
 *   5. Worker-Pool Cancellation Cleanup (`make.ss`):
 *      Spawning a `gxc`/`gsc` worker concurrently with `state.failed? = #t`
 *      explicitly terminates & reaps the child before raising cancellation.
 */

#include <assert.h>

/* --- 1. ProjectionSession flock-merged delta flush --- */
static int proj_flock         = 0;
static int disk_proj_mask     = 0; /* bit 0 = pkgA/m1, bit 1 = pkgB/m2 */
static int proj_a_done        = 0;
static int proj_b_done        = 0;

/* --- 2. GC birth-grace on deduplicated old blob --- */
static int clock_now          = 100;
static int gc_min_age         = 60;
static int old_blob_present   = 1;
static int old_blob_mtime     = 10;  /* aged: 100 - 10 = 90 >= 60 */
static int young_man_present  = 0;
static int young_man_mtime    = 0;
static int pub_dedup_done     = 0;
static int gc_dedup_done      = 0;

/* --- 3. Append-only OS lease self-heal --- */
static int lease_file_header  = 0; /* fault removed file before pin */
static int lease_file_pins    = 0;
static int lease_done         = 0;

/* --- 4. C-FFI missing-header gate & gxtest spec closure --- */
static int hdr_present        = 0; /* vanished mid-compile */
static int ffi_published      = 0;
static int spec_provider_ver  = 2; /* changed v1 -> v2 */
static int gxtest_hit_stale   = 0;
static int closure_done       = 0;

/* --- 5. Worker-pool spawn vs cancellation --- */
static int build_failed       = 1;
static int orphan_children    = 0;
static int worker_done        = 0;

static void acquire_proj_flock(void) {
#ifndef MUTANT_PROJECTION_BLIND_OVERWRITE
  __CPROVER_atomic_begin();
  __CPROVER_assume(proj_flock == 0);
  proj_flock = 1;
  __CPROVER_atomic_end();
#endif
}

static void release_proj_flock(void) {
#ifndef MUTANT_PROJECTION_BLIND_OVERWRITE
  __CPROVER_atomic_begin();
  proj_flock = 0;
  __CPROVER_atomic_end();
#endif
}

static void proj_flush_worker(int pkg_bit, int *done_flag) {
  acquire_proj_flock();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#ifdef MUTANT_PROJECTION_BLIND_OVERWRITE
  /* BUG R11-2: Writes stale session snapshot without reloading disk table! */
  disk_proj_mask = pkg_bit;
#else
  int cur = disk_proj_mask;
  disk_proj_mask = cur | pkg_bit;
#endif
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  release_proj_flock();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  *done_flag = 1;
}

static void proj_flush_a(void) { proj_flush_worker(1, &proj_a_done); }
static void proj_flush_b(void) { proj_flush_worker(2, &proj_b_done); }

static void pub_young_dedup_worker(void) {
#ifndef MUTANT_GC_DEDUP_YOUNG_MAN
  old_blob_mtime = clock_now;
#endif
  young_man_mtime = clock_now;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  young_man_present = 1;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  pub_dedup_done = 1;
}

static void gc_young_dedup_worker(void) {
  __CPROVER_assume(young_man_present == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  int blob_aged = (clock_now - old_blob_mtime) >= gc_min_age;
  int man_young = (clock_now - young_man_mtime) < gc_min_age;
#ifdef MUTANT_GC_DEDUP_YOUNG_MAN
  /* BUG R11-3: Deletes old deduplicated blob without checking young manifests! */
  if (blob_aged) {
    old_blob_present = 0;
  }
#else
  if (blob_aged && !man_young) {
    old_blob_present = 0;
  }
#endif
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  gc_dedup_done = 1;
}

static void lease_selfheal_worker(void) {
#ifdef MUTANT_HEADERLESS_LEASE_APPEND
  /* BUG R11-4: Appends `(pin ...)` with create: 'maybe on missing lease -> headerless! */
  lease_file_pins |= 2;
#else
  if (!lease_file_header) {
    /* Self-heal: atomic rewrite of full header + all in-memory pins */
    lease_file_header = 1;
    lease_file_pins = 1 | 2;
  } else {
    lease_file_pins |= 2;
  }
#endif
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  lease_done = 1;
}

static void closure_soundness_worker(void) {
  /* C-FFI depfile with missing header */
#ifdef MUTANT_DEPFILE_OR_SPEC_DROP
  /* BUG R11-7 / R11-6: Ignores vanished header & drops `(spec: (:provider) ...)` */
  ffi_published = 1;
  gxtest_hit_stale = (spec_provider_ver != 1);
#else
  if (hdr_present) {
    ffi_published = 1;
  }
  /* Transitive `(spec: (:provider) ...)` tracked -> v1 cache misses on v2 */
  gxtest_hit_stale = 0;
#endif
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  closure_done = 1;
}

static void worker_cancel_cleanup(void) {
  int spawned = 1;
  if (build_failed) {
#ifdef MUTANT_CANCELLED_WORKER_LEAK
    /* BUG R11-5: Sets proc = #f without terminating/reaping spawned child! */
    orphan_children += spawned;
#else
    /* Cleanly close stdin, SIGTERM, reap child */
    spawned = 0;
#endif
  }
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  worker_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1: proj_flush_a();
__CPROVER_ASYNC_2: proj_flush_b();
__CPROVER_ASYNC_3: pub_young_dedup_worker();
__CPROVER_ASYNC_4: gc_young_dedup_worker();
__CPROVER_ASYNC_5: lease_selfheal_worker();
__CPROVER_ASYNC_6: closure_soundness_worker();
__CPROVER_ASYNC_7: worker_cancel_cleanup();

  __CPROVER_assume(proj_a_done && proj_b_done && pub_dedup_done &&
                   gc_dedup_done && lease_done && closure_done && worker_done);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  /* 1. ProjectionSession delta-merge preserves both packages */
  assert(disk_proj_mask == 3);

  /* 2. Young manifest's deduplicated blob survives concurrent GC */
  assert(!young_man_present || old_blob_present == 1);

  /* 3. Live OS lease self-heals with valid header + all pins */
  assert(lease_file_header == 1 && lease_file_pins == 3);

  /* 4. Vanished FFI header aborts publish; gxtest tracks `(spec: ...)` cleanly */
  assert(ffi_published == 0 && gxtest_hit_stale == 0);

  /* 5. Cancelled worker checkout leaks zero orphan processes */
  assert(orphan_children == 0);

  return 0;
}
