/*
 * multi_agent_projection_epoch_pso.c
 *
 * CBMC --mm pso weak-memory verification harness for 3 concurrent AI agents
 * operating on ONE shared Gerbil v0.19.1 worktree:
 *   - Agent 1: Full or single-module compiler worker with Pre-Snapshot Capture
 *              and Post-Compile Snapshot Gate (`pre_ver == post_ver`).
 *   - Agent 2: High-frequency concurrent source editor (injecting mid-flight edits
 *              and optional git conflict markers) + Partial `gxtest` builder.
 *   - Agent 3: Concurrent CAS & workspace projection observer verifying:
 *              (a) Zero torn mid-flight CAS poisoning (`cas_compiled_ver[v] == v`),
 *              (b) Zero git conflict-marker admission into CAS or projection,
 *              (c) Partial `gxtest` build preserves healthy sibling `Mod 0`
 *                  (`src_exists[0] == 1`),
 *              (d) Deleted orphan `Mod 2` (`src_exists[2] == 0`) self-cleans
 *                  automatically without `gerbil clean`.
 */

#include <assert.h>

extern int nondet_int(void);

/* Shared worktree modules:
 *   Mod 0: extant healthy sibling (`src_exists = 1`, already projected)
 *   Mod 1: hotly edited active target (`src_exists = 1`, ver 1 -> 2 mid-flight)
 *   Mod 2: deleted/renamed orphan (`src_exists = 0`, stale projection present)
 */
static int src_exists[3]       = { 1, 1, 0 };
static int src_ver[3]          = { 1, 1, 1 };
static int ver_conflicted[3]   = { 0, 0, 0 }; /* indexed by content version 0..2 */

static int proj_present[3]     = { 1, 0, 1 };
static int proj_ver[3]         = { 1, 0, 1 };

/* CAS manifest table indexed by content version 0..2 */
static int cas_admitted[3]     = { 0, 1, 0 };
static int cas_compiled_ver[3] = { 0, 1, 0 };

/* Cooperative blocking build epoch mutex (`call-with-build-lock`) */
static int build_epoch_lock = 0;

static int a1_done = 0;
static int a2_done = 0;
static int a3_done = 0;

static void acquire_build_epoch(void) {
  int got = 0;
  __CPROVER_atomic_begin();
  if (build_epoch_lock == 0) {
    build_epoch_lock = 1;
    got = 1;
  }
  __CPROVER_atomic_end();
  __CPROVER_assume(got == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static void release_build_epoch(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  __CPROVER_atomic_begin();
  build_epoch_lock = 0;
  __CPROVER_atomic_end();
}

/* Source-bound orphan pruning (`cas-projection-reconcile-buildspec!`):
 * During normal/partial builds, prunes non-scope modules ONLY when their `.ss`
 * source file no longer exists on disk! */
static void reconcile_worktree_orphans(int built_mod, int partial_build) {
  for (int k = 0; k < 3; k++) {
    if (k != built_mod) {
#ifdef MUTANT_PARTIAL_BUILD_UNLINKS_SIBLINGS
      if (partial_build) {
        proj_present[k] = 0;
        proj_ver[k] = 0;
      }
#else
      (void)partial_build;
      if (!src_exists[k]) {
        proj_present[k] = 0;
        proj_ver[k] = 0;
      }
#endif
    }
  }
}

/* Agent 1: Compiles Mod 1 while Agent 2 may edit Mod 1 mid-flight */
static void agent1_builder(void) {
  acquire_build_epoch();

  int pre_v = src_ver[1];
  int pre_conf = ver_conflicted[pre_v];

#ifdef MUTANT_ADMIT_CONFLICTED_SOURCE
  int allow_start = src_exists[1];
#else
  int allow_start = src_exists[1] && !pre_conf;
#endif

  if (allow_start) {
    /* Compiler reads Mod 1 at `pre_v` and produces binary artifact for `pre_v` */
    int compiled_from_v = pre_v;

    /* Post-compile snapshot verification before CAS admission */
    __CPROVER_fence("RRfence", "RWfence");
    int post_v = src_ver[1];
    int post_conf = ver_conflicted[post_v];

#ifdef MUTANT_POST_HASH_CAS_COMMIT
    /* BUG: Re-hashes post_v after compile, poisoning CAS key `post_v` with `pre_v` output! */
    cas_compiled_ver[post_v] = compiled_from_v;
    __CPROVER_fence("WWfence", "RWfence");
    cas_admitted[post_v] = 1;
    proj_ver[1] = post_v;
    proj_present[1] = 1;
#elif defined(MUTANT_ADMIT_CONFLICTED_SOURCE)
    if (post_v == pre_v) {
      cas_compiled_ver[post_v] = compiled_from_v;
      __CPROVER_fence("WWfence", "RWfence");
      cas_admitted[post_v] = 1;
      proj_ver[1] = post_v;
      proj_present[1] = 1;
    }
#else
    if (src_exists[1] && !post_conf && (post_v == pre_v)) {
      cas_compiled_ver[pre_v] = compiled_from_v;
      __CPROVER_fence("WWfence", "RWfence");
      cas_admitted[pre_v] = 1;
      proj_ver[1] = pre_v;
      proj_present[1] = 1;
    }
#endif
  }

  reconcile_worktree_orphans(1, 0);
  release_build_epoch();

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  a1_done = 1;
}

/* Agent 2: Edits Mod 1 without holding build lock (realistic editor / LLM agent!),
 * then runs a partial single-module `gxtest` build on Mod 1. */
static void agent2_editor_and_partial_tester(void) {
  int inject_conflict = nondet_int() ? 1 : 0;
  ver_conflicted[2] = inject_conflict;
  __CPROVER_fence("WWfence", "RWfence");
  src_ver[1] = 2; /* Mid-flight edit to version 2! */

  /* Now Agent 2 runs partial `gxtest` build on Mod 1 only (scope = {1}) */
  acquire_build_epoch();
  int v2 = src_ver[1];
#ifdef MUTANT_ADMIT_CONFLICTED_SOURCE
  int ok2 = src_exists[1];
#else
  int ok2 = src_exists[1] && !ver_conflicted[v2];
#endif
  if (ok2) {
    cas_compiled_ver[v2] = v2;
    __CPROVER_fence("WWfence", "RWfence");
    cas_admitted[v2] = 1;
    proj_ver[1] = v2;
    proj_present[1] = 1;
  }
  reconcile_worktree_orphans(1, 1 /* partial_build */);
  release_build_epoch();

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  a2_done = 1;
}

/* Agent 3: Lockless CAS consumer checking every admitted version under PSO */
static void agent3_observer(void) {
  for (int v = 1; v <= 2; v++) {
    if (cas_admitted[v]) {
      __CPROVER_fence("RRfence", "RWfence");
      /* 1. Zero torn CAS poisoning */
      assert(cas_compiled_ver[v] == v);
      /* 2. Zero conflict-marker admission */
      assert(ver_conflicted[v] == 0);
    }
  }
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  a3_done = 1;
}

int main(void) {
  __CPROVER_ASYNC_1: agent1_builder();
  __CPROVER_ASYNC_2: agent2_editor_and_partial_tester();
  __CPROVER_ASYNC_3: agent3_observer();

  __CPROVER_assume(a1_done == 1 && a2_done == 1 && a3_done == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  /* Re-verify final CAS & worktree projection convergence */
  for (int v = 1; v <= 2; v++) {
    if (cas_admitted[v]) {
      assert(cas_compiled_ver[v] == v);
      assert(ver_conflicted[v] == 0);
    }
  }
  /* Healthy sibling Mod 0 (`src_exists[0] == 1`) MUST survive Agent 2's partial build */
  assert(proj_present[0] == 1);
  /* Deleted orphan Mod 2 (`src_exists[2] == 0`) MUST be automatically pruned */
  assert(proj_present[2] == 0);
  return 0;
}
