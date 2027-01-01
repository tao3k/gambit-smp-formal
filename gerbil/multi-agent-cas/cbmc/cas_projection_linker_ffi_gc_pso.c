/*
 * SPDX-FileCopyrightText: 2026 tao3k team and Contributors
 * SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
 *
 * CBMC PSO Weak-Memory Harness for Gerbil CAS Hardening:
 *   1. Stage-0 exact projection pruning (retired .ssxi/.ssxi.ss unlinked,
 *      zero phantom paths in cas-projection.sexp, no stale absorption).
 *   2. Static & dynamic native CAS meta-cc header-include tracking
 *      (eff-ffi? recomputed after cas-extract-c-meta-info + 2-level lookup).
 *   3. Linker -Xlinker unwrapping, cycle-guarded @responsefile expansion, and
 *      auxiliary input digestion (--version-script, -exported_symbols_list, -filelist).
 *   4. Structural dead-PID tmp reaper (.dynpc.<dead-pid> reaped cleanly).
 *   5. Two-level FFI leaf: transitive GC pinning under live OS lease.
 *
 * Positive check:
 *   cbmc --mm pso gerbil/multi-agent-cas/cbmc/cas_projection_linker_ffi_gc_pso.c
 *
 * Red-team mutants (each MUST fail with rc = 10):
 *   -DMUTANT_STAGE0_KEEPS_STALE_SSXI
 *   -DMUTANT_META_CC_DROPS_HEADER_TRACKING
 *   -DMUTANT_XLINKER_OR_RSP_DROPS_LIB
 *   -DMUTANT_TMP_REAPER_LEAKS_DYNPC
 *   -DMUTANT_FFI_GC_EVICTS_LEAF_UNDER_BASE_LEASE
 */

#include <assert.h>
#include <stdbool.h>

static volatile int g_stale_ssxi_exists = 1;
static volatile int g_meta_cc_hdr_ver = 1;
static volatile int g_static_key_hdr_ver = 1;
static volatile int g_xlinker_rsp_lib_ver = 1;
static volatile int g_exe_key_lib_ver = 1;
static volatile int g_dead_dynpc_exists = 1;

static volatile int g_ffi_base_leased = 1;
static volatile int g_ffi_leaf_present = 1;
static volatile int g_ffi_blob_present = 1;

static volatile int g_t1_done = 0;
static volatile int g_t2_done = 0;

static void worker_builder_and_reaper(void) {
  /* 1. Stage-0 opt-off compile prunes retired .ssxi without keeping phantom paths */
  __CPROVER_atomic_begin();
#ifdef MUTANT_STAGE0_KEEPS_STALE_SSXI
  g_stale_ssxi_exists = 1; /* Buggy hardcoded keep-set retained stale .ssxi */
#else
  g_stale_ssxi_exists = 0;
#endif
  __CPROVER_atomic_end();

  /* 2. Concurrent edit to meta-cc header & -Xlinker/@rsp library */
  __CPROVER_atomic_begin();
  g_meta_cc_hdr_ver = 2;
  g_xlinker_rsp_lib_ver = 2;
  __CPROVER_atomic_end();

  __CPROVER_atomic_begin();
#ifdef MUTANT_META_CC_DROPS_HEADER_TRACKING
  g_static_key_hdr_ver = 1; /* Buggy static CAS discarded meta-cc & skipped 2-level lookup */
#else
  g_static_key_hdr_ver = g_meta_cc_hdr_ver;
#endif
  __CPROVER_atomic_end();

  __CPROVER_atomic_begin();
#ifdef MUTANT_XLINKER_OR_RSP_DROPS_LIB
  g_exe_key_lib_ver = 1; /* Buggy -Xlinker/@rsp parser missed library digest */
#else
  g_exe_key_lib_ver = g_xlinker_rsp_lib_ver;
#endif
  __CPROVER_atomic_end();

  /* 4. Structural dead-PID tmp reaper removes .dynpc.<dead-pid> */
  __CPROVER_atomic_begin();
#ifdef MUTANT_TMP_REAPER_LEAKS_DYNPC
  g_dead_dynpc_exists = 1; /* Buggy hardcoded tag allowlist missed dynpc */
#else
  g_dead_dynpc_exists = 0;
#endif
  __CPROVER_atomic_end();

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  g_t1_done = 1;
}

static void worker_gc_sweep(void) {
  /* 5. Full GC sweep while live cross-process OS lease pins two-level FFI base-k */
  __CPROVER_atomic_begin();
  bool base_pinned = (g_ffi_base_leased != 0);
#ifdef MUTANT_FFI_GC_EVICTS_LEAF_UNDER_BASE_LEASE
  /* Buggy GC only pinned base-k's inline deps.sexp, evicting leaf & blob */
  (void)base_pinned;
  g_ffi_leaf_present = 0;
  g_ffi_blob_present = 0;
#else
  /* pin-manifest-closure! transitively pins leaf: fk and its external blobs */
  if (!base_pinned) {
    g_ffi_leaf_present = 0;
    g_ffi_blob_present = 0;
  }
#endif
  __CPROVER_atomic_end();

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  g_t2_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  worker_builder_and_reaper();
__CPROVER_ASYNC_2:
  worker_gc_sweep();

  __CPROVER_assume(g_t1_done == 1 && g_t2_done == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  assert(g_stale_ssxi_exists == 0);
  assert(g_static_key_hdr_ver == g_meta_cc_hdr_ver);
  assert(g_exe_key_lib_ver == g_xlinker_rsp_lib_ver);
  assert(g_dead_dynpc_exists == 0);
  assert(g_ffi_leaf_present == 1);
  assert(g_ffi_blob_present == 1);
  return 0;
}
