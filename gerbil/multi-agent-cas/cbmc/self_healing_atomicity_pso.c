/*
 * self_healing_atomicity_pso.c
 *
 * CBMC --mm pso weak-memory verification harness for Gerbil CAS self-healing
 * and atomicity fixes (`src/std/make/cas/store.ss` + `projection.ss` + `sharding.ss`):
 *   1. Transitive Worktree-Manifest Blob Pinning under Concurrent GC
 *      (`cas-prune-dead-worktree-roots!` + `cas-gc-incremental!`):
 *      - A worktree root pinning manifest M transitively pins all non-inline
 *        output blobs of M so concurrent GC never unlinks live blobs out from
 *        under a pinned manifest.
 *   2. L2 Toolchain Scope Escalation Monotonicity & Epoch-Before-Quarantine
 *      (`cas-quarantine-toolchain-scope!`):
 *      - Per-toolchain `flock` serializes concurrent escalations so `epoch`
 *        strictly increments with zero lost updates or regressions.
 *      - `epoch` is published atomically BEFORE `pch`/`thinlto` quarantine
 *        moves, so no peer publishes a manifest tagged with the stale epoch
 *        against half-quarantined toolchain state.
 *   3. Two-Phase Pre-Verify Multi-File Materialization (`cas-verify-manifest-entries!`):
 *      - All manifest output blobs are verified BEFORE mutating `libdir`;
 *        mid-manifest blob corruption leaves `libdir` untouched (all-or-nothing)
 *        while quarantining the suspect blob & manifest.
 *   4. Dead-PID Crash-Artifact Reclamation (`cas-prune-dead-tmp!`):
 *      - Reaping orphaned `tmp/` files probes PID liveness (`ffi-cas-pid-alive`)
 *        and never unlinks a live agent's in-flight staging file.
 */

#include <assert.h>

extern int nondet_int(void);

/* --- 1. Transitive Worktree-Manifest Blob Pinning --- */
static int blob1_present     = 1;
static int blob2_present     = 1;
static int man1_present      = 1;
static int man1_pinned_by_wt = 1;
static int gc_done           = 0;

/* --- 2. L2 Toolchain Scope Escalation (flock + epoch-first-then-quarantine) --- */
static int tc_flock          = 0;
static int tc_epoch          = 1;
static int tc_pch_valid_ep   = 1;
static int l2_a_done         = 0;
static int l2_b_done         = 0;
static int peer_pub_poisoned = 0;

/* --- 3. Two-Phase Pre-Verify Multi-File Materialization --- */
static int mat_blob1_intact  = 1;
static int mat_blob2_intact  = 0; /* injected corruption on 2nd output blob! */
static int ws_file1_ver      = 1;
static int ws_file2_ver      = 1;
static int mat_done          = 0;

/* --- 4. Dead-PID Crash-Artifact Reclamation --- */
static int pid_live_alive    = 1;
static int pid_dead_alive    = 0;
static int tmp_live_present  = 1;
static int tmp_dead_present  = 1;
static int reap_done         = 0;

static void acquire_tc_flock(void) {
#ifndef MUTANT_UNLOCKED_L2_EPOCH_RMW
  __CPROVER_atomic_begin();
  __CPROVER_assume(tc_flock == 0);
  tc_flock = 1;
  __CPROVER_atomic_end();
#endif
}

static void release_tc_flock(void) {
#ifndef MUTANT_UNLOCKED_L2_EPOCH_RMW
  __CPROVER_atomic_begin();
  tc_flock = 0;
  __CPROVER_atomic_end();
#endif
}

/* Worker 1: Generational GC sweeping unpinned blobs */
static void gc_worker(void) {
  int pin_blob1 = 0;
  int pin_blob2 = 0;

#ifndef MUTANT_GC_SKIP_TRANSITIVE_BLOB_PIN
  /* Transitively resolve pinned worktree manifest outputs into pinned_blobs */
  if (man1_pinned_by_wt && man1_present) {
    pin_blob1 = 1;
    pin_blob2 = 1;
  }
#endif

  if (!pin_blob1) blob1_present = 0;
  if (!pin_blob2) blob2_present = 0;

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  gc_done = 1;
}

/* Worker 2 & 3: Concurrent L2 Toolchain Scope Escalations */
static void l2_escalate_worker(int *done_flag) {
  acquire_tc_flock();

#ifdef MUTANT_L2_QUARANTINE_BEFORE_EPOCH
  /* BUG: Quarantines PCH BEFORE advancing epoch! */
  int cur_ep = tc_epoch;
  tc_pch_valid_ep = cur_ep + 1;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  /* Concurrent peer observes quarantined PCH while epoch is still `cur_ep`! */
  if (tc_pch_valid_ep > tc_epoch) {
    peer_pub_poisoned = 1;
  }
  tc_epoch = cur_ep + 1;
#else
  /* SAFE: Advance epoch FIRST, publish with release fence, THEN quarantine PCH. */
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  int cur_ep = tc_epoch;
  int next_ep = cur_ep + 1;
  tc_epoch = next_ep;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  tc_pch_valid_ep = next_ep;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif

  release_tc_flock();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  *done_flag = 1;
}

static void l2_a_worker(void) { l2_escalate_worker(&l2_a_done); }
static void l2_b_worker(void) { l2_escalate_worker(&l2_b_done); }

/* Worker 4: Multi-File Stage-0 Materialization with Injected 2nd-Blob Corruption */
static void materialize_worker(void) {
  int new_ver = 2;

#ifdef MUTANT_PARTIAL_MATERIALIZE_TORN_WORKSPACE
  /* BUG: Materializes file 1 before verifying blob 2 -> torn workspace on corruption! */
  if (mat_blob1_intact) {
    ws_file1_ver = new_ver;
  }
  if (mat_blob2_intact) {
    ws_file2_ver = new_ver;
  }
#else
  /* SAFE: Two-phase pre-verify ALL blobs before touching libdir! */
  if (mat_blob1_intact && mat_blob2_intact) {
    ws_file1_ver = new_ver;
    ws_file2_ver = new_ver;
  }
#endif

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  mat_done = 1;
}

/* Worker 5: Dead-PID Orphaned Temp-File Reclamation */
static void reap_tmp_worker(void) {
#ifdef MUTANT_REAP_LIVE_PID_TMP
  /* BUG: Reaps tmp/ blindly without checking PID liveness! */
  tmp_live_present = 0;
  tmp_dead_present = 0;
#else
  if (!pid_live_alive) tmp_live_present = 0;
  if (!pid_dead_alive) tmp_dead_present = 0;
#endif
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  reap_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1: gc_worker();
__CPROVER_ASYNC_2: l2_a_worker();
__CPROVER_ASYNC_3: l2_b_worker();
__CPROVER_ASYNC_4: materialize_worker();
__CPROVER_ASYNC_5: reap_tmp_worker();

  __CPROVER_assume(gc_done && l2_a_done && l2_b_done && mat_done && reap_done);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  /* 1. Pinned worktree manifest blobs MUST survive concurrent GC */
  assert(blob1_present == 1 && blob2_present == 1);

  /* 2. Two concurrent L2 escalations MUST advance epoch 1 -> 3 (zero lost updates)
   *    and NEVER expose quarantined PCH under a stale epoch */
  assert(tc_epoch == 3);
  assert(tc_pch_valid_ep == tc_epoch);
  assert(peer_pub_poisoned == 0);

  /* 3. Mid-manifest blob corruption MUST leave workspace untorn (all-or-nothing) */
  assert(ws_file1_ver == ws_file2_ver);

  /* 4. Dead-PID crash debris reaped, live-PID staging file preserved */
  assert(tmp_dead_present == 0);
  assert(tmp_live_present == 1);

  return 0;
}
