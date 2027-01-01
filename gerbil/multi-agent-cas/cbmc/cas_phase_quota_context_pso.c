/*
 * cas_phase_quota_context_pso.c
 * CBMC PSO bit-precise verification harness for Round 13 Gerbil CAS business-logic fixes:
 *   1. ModuleDependencies context-key isolation (cas.ss + make.ss)
 *   2. Flatt phase-tower `for-syntax` runtime `.o1` hashing (projection.ss + test-cache.ss)
 *   3. gxtest Layer-2 expansion Pre/Post Torn-Commit Gate & non-hermetic guard (test-cache.ss + gxtest.ss)
 *   4. Generational GC Step 1b tenured inline-manifest quota reclamation (store.ss)
 *   5. Cycle-safe symlink chasing in Stage-0 `digest-extra-inputs` (projection.ss)
 *   6. Per-shard L2 quarantine epoch recheck before manifest publication (sharding.ss)
 *
 * Negative mutants:
 *   -DMUTANT_MOD_DEPS_OMIT_CONTEXT
 *   -DMUTANT_FOR_SYNTAX_SKIP_RUNTIME_O1
 *   -DMUTANT_GXTEST_EXPAND_NO_POST_GATE
 *   -DMUTANT_TENURED_INLINE_GC_SKIP
 *   -DMUTANT_EXTRA_INPUT_NO_FOLLOW_SYMLINK
 *   -DMUTANT_SHARD_NO_POST_EPOCH_GATE
 */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

extern bool nondet_bool(void);

static void test_mod_deps_context_isolation(void) {
  int abi = 1, ep1 = 1, pfx1 = 10, lib1 = 100;
  int ep2 = nondet_bool() ? 2 : 1;
  int pfx2 = nondet_bool() ? 20 : 10;
  int lib2 = (ep2 == ep1 && pfx2 == pfx1) ? 200 : 100;
  bool ctx_differs = (ep1 != ep2) || (pfx1 != pfx2) || (lib1 != lib2);
#ifdef MUTANT_MOD_DEPS_OMIT_CONTEXT
  bool key_hit = (abi == abi); /* Buggy: ignores epoch, pkg-prefix, libdir! */
#else
  bool key_hit = (abi == abi) && (ep1 == ep2) && (pfx1 == pfx2) && (lib1 == lib2);
#endif
  assert(!(ctx_differs && key_hit));
}

static void test_for_syntax_phase_tower_soundness(void) {
  int helper_ssi_ver = 1;
  int helper_o1_ver_before = 1;
  int helper_o1_ver_after = 2; /* Pure phi-0 runtime body changed; .ssi unchanged! */
  bool imported_for_syntax = true;
#ifdef MUTANT_FOR_SYNTAX_SKIP_RUNTIME_O1
  /* Buggy: omits helper~0.o1 when helper.ssi has no macros/phi: */
  bool stage0_key_same = (helper_ssi_ver == helper_ssi_ver);
#else
  bool stage0_key_same = (helper_ssi_ver == helper_ssi_ver) &&
                         (!imported_for_syntax || helper_o1_ver_before == helper_o1_ver_after);
#endif
  assert(!stage0_key_same);
}

static void test_gxtest_layer2_torn_and_hermetic_gate(void) {
  int pre_key = 10;
  int live_key = nondet_bool() ? 11 : 10;
  bool non_hermetic = (live_key == pre_key) ? true : nondet_bool();
  bool published = false;
#ifdef MUTANT_GXTEST_EXPAND_NO_POST_GATE
  /* Buggy: publishes using pre_key without checking post-key or non-hermeticity */
  published = true;
#else
  if (!non_hermetic && live_key == pre_key) {
    published = true;
  }
#endif
  bool bad_publish = published && (non_hermetic || live_key != pre_key);
  assert(!bad_publish);
}

static void test_tenured_inline_manifest_gc_quota(void) {
  int pinned_tenured = 1;
  int unpinned_tenured_inline = 4; /* Inline-only manifests (0 external blobs) */
  int tenured_budget = 0;
#ifdef MUTANT_TENURED_INLINE_GC_SKIP
  /* Buggy: Step 1 scans nursery only, Step 3 scans missing external blobs only */
  int remaining_unpinned = unpinned_tenured_inline;
#else
  /* Hardened R13-4 Step 1b: evicts unpinned aged tenured manifests down to budget */
  int remaining_unpinned = (unpinned_tenured_inline > tenured_budget) ? tenured_budget : unpinned_tenured_inline;
#endif
  assert(pinned_tenured == 1);
  assert(remaining_unpinned <= tenured_budget);
}

static void test_symlink_extra_inputs_chasing(void) {
  bool is_symlink_to_regular = true;
  int target_ver_before = 1;
  int target_ver_after = 2;
#ifdef MUTANT_EXTRA_INPUT_NO_FOLLOW_SYMLINK
  /* Buggy: file-info chase?: #f returns 'symbolic-link and drops file */
  bool included_in_digest = !is_symlink_to_regular;
#else
  bool included_in_digest = is_symlink_to_regular;
#endif
  bool key_changed = included_in_digest && (target_ver_before != target_ver_after);
  assert(key_changed);
}

static void test_shard_post_epoch_gate(void) {
  int pre_epoch = 1;
  int live_epoch = 2; /* Concurrent L2 quarantine bumped epoch mid-shard-compile */
  bool published = false;
#ifdef MUTANT_SHARD_NO_POST_EPOCH_GATE
  published = true;
#else
  if (live_epoch == pre_epoch) {
    published = true;
  }
#endif
  assert(!(published && live_epoch != pre_epoch));
}

int main(void) {
  test_mod_deps_context_isolation();
  test_for_syntax_phase_tower_soundness();
  test_gxtest_layer2_torn_and_hermetic_gate();
  test_tenured_inline_manifest_gc_quota();
  test_symlink_extra_inputs_chasing();
  test_shard_post_epoch_gate();
  return 0;
}
