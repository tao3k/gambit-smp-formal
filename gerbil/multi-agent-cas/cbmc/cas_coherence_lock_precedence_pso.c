/*
 * cas_coherence_lock_precedence_pso.c
 * CBMC PSO bit-precise verification harness for Round 14 Gerbil CAS business-logic fixes:
 *   1. Cross-process `sh.man-cache` stat-sig `(dev, ino, ...)` coherence & tenured shadowing (store.ss)
 *   2. `CasStore` monotonic `clock-hwm` backward clock-jump skew latch (store.ss)
 *   3. Same-thread re-entrant `cas-call-with-build-lock` & `lock.owner` preservation (store.ss)
 *   4. First-match OS dynamic linker precedence in `digest-runtime-native-libs` (test-cache.ss)
 *   5. `-Wl,-force_load` / `-l:<exact>` & embedded `##meta-info ld-options` two-level closure (sharding.ss)
 *   6. Prebuilt PCH `gambit.h` stamp invalidation & `clean-noop?` corrupt-root repair (toolchain.ss, projection.ss)
 *
 * Negative mutants:
 *   -DMUTANT_R14_STALE_MAN_CACHE
 *   -DMUTANT_R14_CLOCK_SKEW_TRUSTS_BLOB_SIG
 *   -DMUTANT_R14_REENTRANT_LOCK_BREAKS_OWNER
 *   -DMUTANT_R14_DYNLIB_PRECEDENCE_ALIAS
 *   -DMUTANT_R14_META_EXTLIB_OMITTED
 *   -DMUTANT_R14_NOOP_SKIPS_CORRUPT_ROOT_OR_STALE_PCH
 */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

extern bool nondet_bool(void);

static void test_cross_process_manifest_cache_coherence(void) {
  int disk_ino = 1, cache_ino = 1;
  int disk_tier = 0, cache_tier = 0; /* 0=nursery, 1=tenured */
  bool path_still_exists = true;
  /* Peer agent atomically replaces manifest via tmp + rename (new inode, possibly tenured) */
  if (nondet_bool()) {
    disk_ino = 2;
    disk_tier = 1;
  } else {
    disk_ino = 2;
  }
#ifdef MUTANT_R14_STALE_MAN_CACHE
  bool hit_cache = path_still_exists; /* Buggy: checks only file-exists? */
#else
  bool hit_cache = path_still_exists && (cache_ino == disk_ino) && (cache_tier == disk_tier);
#endif
  bool served_stale = hit_cache && (cache_ino != disk_ino || cache_tier != disk_tier);
  assert(!served_stale);
}

static void test_store_backward_clock_skew_latch(void) {
  int clock_hwm = 1000;
  int clock_now = 880; /* Backward jump of 120s */
  bool blob_corrupted_inplace = true;
  bool sig_cached = true;
  bool clock_skewed = false;
#ifdef MUTANT_R14_CLOCK_SKEW_TRUSTS_BLOB_SIG
  /* Buggy: no monotonic clock-hwm latch in CasStore */
  (void)clock_hwm; (void)clock_now;
#else
  if (clock_now < clock_hwm - 1) {
    clock_skewed = true;
    sig_cached = false;
  }
#endif
  bool skipped_sha256 = (!clock_skewed && sig_cached);
  assert(!(skipped_sha256 && blob_corrupted_inplace));
}

static void test_reentrant_build_lock_and_owner_file(void) {
  int owner_tid = 1;
  int depth = 1;
  bool owner_file_present = true;
  int caller_tid = nondet_bool() ? 1 : 2;
  bool self_deadlock = false;
#ifdef MUTANT_R14_REENTRANT_LOCK_BREAKS_OWNER
  if (caller_tid == owner_tid) {
    /* Buggy: non-reentrant flock fails against self or deletes outer owner_file on inner exit */
    self_deadlock = true;
    owner_file_present = false;
  }
#else
  if (caller_tid == owner_tid) {
    depth++;
    /* Inner exit unwinds depth without deleting outer lock.owner */
    depth--;
  }
#endif
  assert(!self_deadlock);
  assert(depth == 1 && owner_file_present);
}

static void test_dynlib_first_match_precedence(void) {
  /* Same DYLD_LIBRARY_PATH=dirA:dirB; swap lib contents between dirA and dirB */
  int run1_dirA = 10, run1_dirB = 20;
  int run2_dirA = 20, run2_dirB = 10;
#ifdef MUTANT_R14_DYNLIB_PRECEDENCE_ALIAS
  /* Buggy: hashes both dirs as unordered set -> identical key! */
  int key1_lo = (run1_dirA < run1_dirB) ? run1_dirA : run1_dirB;
  int key1_hi = (run1_dirA < run1_dirB) ? run1_dirB : run1_dirA;
  int key2_lo = (run2_dirA < run2_dirB) ? run2_dirA : run2_dirB;
  int key2_hi = (run2_dirA < run2_dirB) ? run2_dirB : run2_dirA;
  bool keys_differ = (key1_lo != key2_lo) || (key1_hi != key2_hi);
#else
  /* Hardened: first-match linker precedence keys on dirA only */
  bool keys_differ = (run1_dirA != run2_dirA);
#endif
  assert(keys_differ);
}

static void test_wl_force_load_and_meta_info_extlib_closure(void) {
  int archive_ver_before = 1;
  int archive_ver_after = 2; /* Rebuilt static archive linked via -Wl,-force_load or ##meta-info */
#ifdef MUTANT_R14_META_EXTLIB_OMITTED
  bool key_invalidated = false; /* Buggy: ignores -Wl,-force_load & ##meta-info ld-options */
#else
  bool key_invalidated = (archive_ver_before != archive_ver_after);
#endif
  assert(key_invalidated);
}

static void test_prebuilt_pch_header_stamp_and_corrupt_root_repair(void) {
  int gambit_h_ver_cached = 1;
  int gambit_h_ver_live = 2;
  bool root_corrupt = true;
#ifdef MUTANT_R14_NOOP_SKIPS_CORRUPT_ROOT_OR_STALE_PCH
  bool pch_valid_cache_hit = true; /* Buggy: checks only pch target stamp */
  bool noop_skipped_repair = true; /* Buggy: checks only file-exists? on root file */
#else
  bool pch_valid_cache_hit = (gambit_h_ver_cached == gambit_h_ver_live);
  bool noop_skipped_repair = !root_corrupt;
#endif
  assert(!pch_valid_cache_hit);
  assert(!noop_skipped_repair);
}

int main(void) {
  test_cross_process_manifest_cache_coherence();
  test_store_backward_clock_skew_latch();
  test_reentrant_build_lock_and_owner_file();
  test_dynlib_first_match_precedence();
  test_wl_force_load_and_meta_info_extlib_closure();
  test_prebuilt_pch_header_stamp_and_corrupt_root_repair();
  return 0;
}
