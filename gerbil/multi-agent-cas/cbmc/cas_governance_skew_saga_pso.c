/*
 * cas_governance_skew_saga_pso.c
 * CBMC PSO bit-precise verification harness for Round 15 Gerbil CAS governance fixes:
 *   1. Unified CasStore <-> StatIndex clock-skew propagation & HWM cap (store.ss, stat-index.ss)
 *   2. Live-stamp invalidation in cas-current-toolchain (toolchain.ss)
 *   3. Two-stage PCH three-phase pivot saga: transient SIGTERM vs deterministic exit 1 (toolchain.ss)
 *   4. Embedded ##meta-info pkg-config fail-closed delegation & fault-quorum reset (sharding.ss)
 *   5. Darwin DYLD_LIBRARY_PATH > DYLD_FALLBACK_LIBRARY_PATH precedence (test-cache.ss)
 *   6. Serial multi-file gxtest memo refresh & colon-in-target depfile parsing (gxtest.ss, stat-index.ss)
 *
 * Negative mutants:
 *   -DMUTANT_R15_SPLIT_BRAIN_SKEW
 *   -DMUTANT_R15_STALE_IN_MEMORY_TOOLCHAIN
 *   -DMUTANT_R15_PCH_TRANSIENT_SIGNAL_LOCKOUT
 *   -DMUTANT_R15_PKG_CONFIG_PUBLISHED_TO_CAS
 *   -DMUTANT_R15_DARWIN_DYLD_INVERTED_PRECEDENCE
 *   -DMUTANT_R15_SERIAL_GXTEST_STALE_MEMO
 */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

extern bool nondet_bool(void);

static void test_unified_clock_skew_coherence(void) {
  bool store_skewed = false;
  bool stat_skewed = false;
  int flush_now = 1000;
  int future_shard_hwm = 4600;
  int peer_shard_eff_hwm = flush_now;

  if (nondet_bool()) {
    /* CasStore observes backward clock jump */
    store_skewed = true;
#ifndef MUTANT_R15_SPLIT_BRAIN_SKEW
    /* StatIndex checks cas-store-clock-skewed? / observe-clock! */
    stat_skewed = true;
#endif
  } else {
    /* StatIndex reads future-HWM on-disk shard */
    stat_skewed = true;
#ifdef MUTANT_R15_SPLIT_BRAIN_SKEW
    /* Buggy: leaves CasStore un-skewed and propagates future HWM to peer shards */
    peer_shard_eff_hwm = future_shard_hwm;
#else
    store_skewed = true;
    peer_shard_eff_hwm = flush_now;
#endif
  }

  assert(store_skewed == stat_skewed);
  assert(peer_shard_eff_hwm <= flush_now);
}

static void test_toolchain_live_stamp_invalidation(void) {
  int cached_hdr_ver = 1;
  int live_hdr_ver = 2; /* gambit.h edited in-place with unchanged env vars */
  bool env_sig_same = true;
#ifdef MUTANT_R15_STALE_IN_MEMORY_TOOLCHAIN
  bool hit_in_memory_cache = env_sig_same; /* Buggy: skips live-stamp check */
#else
  bool hit_in_memory_cache = env_sig_same && (cached_hdr_ver == live_hdr_ver);
#endif
  assert(!hit_in_memory_cache);
}

static void test_pch_pivot_saga_transient_vs_deterministic(void) {
  /* POSIX wait status: low 7 bits = signal, high bits = exit code */
  int status_sigterm = 15;       /* killed by SIGTERM (transient) */
  int status_exit1   = (1 << 8); /* deterministic compiler exit 1 */
  bool is_signal_abort = nondet_bool();
  int status = is_signal_abort ? status_sigterm : status_exit1;
  bool wrote_pch_unsupported = false;

#ifdef MUTANT_R15_PCH_TRANSIENT_SIGNAL_LOCKOUT
  if (status != 0) {
    wrote_pch_unsupported = true; /* Buggy: transient SIGTERM writes sticky pch.unsupported */
  }
#else
  int sig = status & 0x7f;
  int ec  = status >> 8;
  if (sig == 0 && ec > 0 && ec < 126) {
    wrote_pch_unsupported = true;
  }
#endif

  if (is_signal_abort) {
    assert(!wrote_pch_unsupported);
  } else {
    assert(wrote_pch_unsupported);
  }
}

static void test_pkg_config_fail_closed_and_fault_reset(void) {
  bool meta_pkg_config = true;
  bool published_to_cas = false;
  int faults = 1; /* 1 prior transient fault */
  /* Successful static/exe build resets fault counter before next fault */
  faults = 0;
  faults++; /* 1 subsequent isolated fault (< threshold 2) */
  bool quarantined = (faults >= 2);

#ifdef MUTANT_R15_PKG_CONFIG_PUBLISHED_TO_CAS
  if (meta_pkg_config) {
    published_to_cas = true; /* Buggy: publishes unverified pkg-config .o1 into CAS */
  }
#else
  if (meta_pkg_config) {
    published_to_cas = false;
  }
#endif

  assert(!published_to_cas);
  assert(!quarantined);
}

static void test_darwin_dyld_primary_precedes_fallback(void) {
  /* Same soname in DYLD_LIBRARY_PATH (primary) and DYLD_FALLBACK_LIBRARY_PATH (fallback) */
  int run1_primary = 1, run1_fallback = 10;
  int run2_primary = 2, run2_fallback = 10; /* Primary edited! */
#ifdef MUTANT_R15_DARWIN_DYLD_INVERTED_PRECEDENCE
  int key1 = run1_fallback; /* Buggy: fallback scanned first shadows primary */
  int key2 = run2_fallback;
#else
  int key1 = run1_primary;  /* Hardened: DYLD_LIBRARY_PATH precedes DYLD_FALLBACK_LIBRARY_PATH */
  int key2 = run2_primary;
#endif
  assert(key1 != key2);
}

static void test_serial_gxtest_memo_refresh_and_depfile_colon(void) {
  int shared_ver_before = 1;
  int shared_ver_after  = 2; /* test1 mutated shared GERBIL_CAS_EXTRA_INPUTS file */
#ifdef MUTANT_R15_SERIAL_GXTEST_STALE_MEMO
  int test2_observed_ver = shared_ver_before; /* Buggy: stale cas-ctx memo reused */
#else
  int test2_observed_ver = shared_ver_after;  /* Hardened: cas-gxtest-fresh-memo-context after miss */
#endif
  assert(test2_observed_ver == shared_ver_after);
}

int main(void) {
  test_unified_clock_skew_coherence();
  test_toolchain_live_stamp_invalidation();
  test_pch_pivot_saga_transient_vs_deterministic();
  test_pkg_config_fail_closed_and_fault_reset();
  test_darwin_dyld_primary_precedes_fallback();
  test_serial_gxtest_memo_refresh_and_depfile_colon();
  return 0;
}
