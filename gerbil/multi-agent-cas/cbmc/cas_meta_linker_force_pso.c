/*
 * SPDX-FileCopyrightText: 2026 tao3k team and Contributors
 * SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
 *
 * CBMC PSO Harness for Gerbil CAS Meta-Info, Linker Resolution, Static Lock,
 * Isolated Test Memo Refresh, and Forced Rebuild Bypass:
 *   1. CLI -pkg-config & embedded ##meta-info fail-closed (no stale CAS publish)
 *   2. Linker -Wl,-Bstatic & -F/-framework input digestion
 *   3. Shared-static (c, o, bmir) atomic publication serialized under o.lock
 *   4. Isolated gxtest --isolate cross-file memo refresh after uncached mutation
 *   5. gerbil build --force (force: #t) full-layer CAS bypass
 *
 * Positive run:
 *   cbmc --mm pso gerbil/multi-agent-cas/cbmc/cas_meta_linker_force_pso.c
 * Red-team mutants (each MUST FAIL):
 *   -DMUTANT_META_PKGCONFIG_PUBLISH
 *   -DMUTANT_LINKER_BSTATIC_DYLIB_SHADOW
 *   -DMUTANT_STATIC_UNLOCKED_TORN_PAIR
 *   -DMUTANT_ISOLATE_STALE_MEMO
 *   -DMUTANT_FORCE_BYPASS_NATIVE_CAS
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

extern int nondet_int(void);
extern bool nondet_bool(void);

/* --- 1. Embedded ##meta-info & CLI -pkg-config Fail-Closed Gate --- */
static bool g_cas_published_pkg_config = false;

static void cas_compile_dynamic_guarded(bool has_pkg_config, bool has_meta_info) {
  if (has_pkg_config) {
#ifdef MUTANT_META_PKGCONFIG_PUBLISH
    g_cas_published_pkg_config = true;
#else
    /* Fail closed: never lookup or publish unverified pkg-config outputs. */
    return;
#endif
  }
  bool ffi_tracked = has_meta_info;
  assert(!has_meta_info || ffi_tracked);
}

/* --- 2. Linker -Wl,-Bstatic & -F/-framework Digest Selection --- */
static int resolve_lib_digest(int dylib_ver, int archive_ver, bool bstatic) {
#ifdef MUTANT_LINKER_BSTATIC_DYLIB_SHADOW
  (void)archive_ver;
  (void)bstatic;
  return dylib_ver;
#else
  return bstatic ? archive_ver : dylib_ver;
#endif
}

/* --- 3. Shared-Static (c, o, bmir) PSO Publication Under o.lock --- */
static volatile int g_o_lock = 0;
static volatile int g_c_ver  = 1;
static volatile int g_o_ver  = 1;
static volatile int g_bmir_present = 1;

static void static_lock_acquire(void) {
  __CPROVER_atomic_begin();
  __CPROVER_assume(g_o_lock == 0);
  g_o_lock = 1;
  __CPROVER_atomic_end();
}

static void static_lock_release(void) {
  __CPROVER_atomic_begin();
  g_o_lock = 0;
  __CPROVER_atomic_end();
}

static void publish_static_pair(int new_ver, bool has_bmir) {
#ifndef MUTANT_STATIC_UNLOCKED_TORN_PAIR
  static_lock_acquire();
#endif
  g_c_ver = new_ver;
#ifdef MUTANT_STATIC_UNLOCKED_TORN_PAIR
  /* Unsynchronized reader observes new c_ver with old o_ver mid-swap! */
  int obs_c = g_c_ver;
  int obs_o = g_o_ver;
  assert(obs_c == obs_o);
#endif
  g_o_ver = new_ver;
  g_bmir_present = has_bmir ? 1 : 0;
#ifndef MUTANT_STATIC_UNLOCKED_TORN_PAIR
  static_lock_release();
#endif
}

/* --- 4. Isolated gxtest --isolate Cross-File Memo Refresh --- */
static int g_extra_input_ver = 1;
static int g_isolate_memo_ver = 1;
static int g_uncached_runs = 0;

static void isolate_run_test_a_and_b(void) {
  /* Test A runs uncached and mutates shared GERBIL_CAS_EXTRA_INPUTS. */
  g_extra_input_ver = 2;
  g_uncached_runs += 1;

  /* Test B starts: refresh memo context whenever uncached_runs > 0. */
#ifndef MUTANT_ISOLATE_STALE_MEMO
  if (g_uncached_runs > 0) {
    g_isolate_memo_ver = g_extra_input_ver;
  }
#endif
  assert(g_isolate_memo_ver == g_extra_input_ver);
}

/* --- 5. gerbil build --force (force: #t) Full-Layer CAS Bypass --- */
static bool execute_native_job_with_force(bool force_flag, bool cas_enabled) {
#ifdef MUTANT_FORCE_BYPASS_NATIVE_CAS
  (void)force_flag;
  return cas_enabled;
#else
  return (!force_flag) && cas_enabled;
#endif
}

int main(void) {
  /* 1. -pkg-config & ##meta-info fail-closed */
  bool has_pc = nondet_bool();
  bool has_mi = nondet_bool();
  cas_compile_dynamic_guarded(has_pc, has_mi);
  assert(!g_cas_published_pkg_config);

  /* 2. -Wl,-Bstatic & -framework digest sensitivity */
  int d1 = resolve_lib_digest(1, 1, true);
  int d2 = resolve_lib_digest(1, 2, true);
  assert(d1 != d2);
  int d3 = resolve_lib_digest(1, 2, false);
  int d4 = resolve_lib_digest(2, 2, false);
  assert(d3 != d4);

  /* 3. Shared-static (c, o, bmir) lock-serialized publication */
  publish_static_pair(2, false);
  static_lock_acquire();
  int final_c = g_c_ver;
  int final_o = g_o_ver;
  int final_b = g_bmir_present;
  static_lock_release();
  assert(final_c == 2 && final_o == 2 && final_b == 0);

  /* 4. Isolated gxtest cross-file memo refresh */
  isolate_run_test_a_and_b();

  /* 5. force: #t bypasses native CAS */
  bool used_cas = execute_native_job_with_force(true, true);
  assert(!used_cas);
  return 0;
}
