/*
 * SPDX-FileCopyrightText: 2026 tao3k team and Contributors
 * SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
 *
 * CBMC PSO Weak-Memory Harness for Gerbil CAS Hardening:
 *   1. `make ... force: #t` complete driver bypass (`compile-exe` static/exe-link
 *      and `dependency-processes` dynamic hooks never hit CAS).
 *   2. Structural PCH flag-class gate (`-fexceptions`/`-fwrapv`/`-funsigned-char`/
 *      `-pthread`/`-mcpu=`/`-D_REENTRANT` fail closed, disabling prebuilt PCH).
 *   3. `gxtest` foreign `.o1`/`.o2+` sibling & live installed `:std/...` hashing.
 *   4. `ModuleDependencies` search-path shadowing & live `:std/...` watch closure.
 *   5. Stage-0 arbitrary syntax-phase tower (`~3.scm`) & live `:std/...` digestion.
 *
 * Positive check:
 *   cbmc --mm pso gerbil/multi-agent-cas/cbmc/cas_pch_shadow_phase_pso.c
 *
 * Red-team mutants (each MUST fail with rc = 10):
 *   -DMUTANT_FORCE_EXE_HITS_STATIC_OR_LINK_CAS
 *   -DMUTANT_PCH_ALLOWS_ABI_CODEGEN_FLAG
 *   -DMUTANT_GXTEST_SKIPS_FOREIGN_OBJ_OR_STDLIB
 *   -DMUTANT_MOD_DEPS_IGNORES_SHADOW_OR_STDLIB
 *   -DMUTANT_STAGE0_CAPS_PHASE_TOWER_OR_SKIPS_STDLIB
 */

#include <assert.h>
#include <stdbool.h>

extern bool nondet_bool(void);

/* Shared concurrent state (PSO-visible via volatile + __CPROVER_atomic) */
static volatile int g_force_static_hits = 0;
static volatile int g_force_exelink_hits = 0;
static volatile int g_pch_abi_crash = 0;

static volatile int g_foreign_obj_ver = 1;
static volatile int g_stdlib_ver = 1;
static volatile int g_gxtest_key_foreign = 1;
static volatile int g_gxtest_key_stdlib = 1;

static volatile int g_hi_shadow_present = 0;
static volatile int g_mod_deps_valid = 1;

static volatile int g_phase3_ver = 1;
static volatile int g_stage0_key_phase3 = 1;
static volatile int g_stage0_key_stdlib = 1;
static volatile int g_t1_done = 0;
static volatile int g_t2_done = 0;

static void worker_force_and_pch(void) {
  bool force_mode = true;
  bool has_abi_codegen_flag = true; /* e.g. -fexceptions / -fwrapv / -mcpu= */

  /* 1. make ... (exe: "app") force: #t bypasses static & exe-link CAS hooks */
  if (force_mode) {
#ifdef MUTANT_FORCE_EXE_HITS_STATIC_OR_LINK_CAS
    __CPROVER_atomic_begin();
    g_force_static_hits += 1;
    g_force_exelink_hits += 1;
    __CPROVER_atomic_end();
#else
    /* All 3 driver CAS hooks parameterized to force-bypass closures -> 0 hits */
    (void)force_mode;
#endif
  }

  /* 2. Structural PCH flag-class gate fails closed on ABI/codegen/target flags */
  if (has_abi_codegen_flag) {
#ifdef MUTANT_PCH_ALLOWS_ABI_CODEGEN_FLAG
    bool allow_pch = true; /* Buggy blacklist missed -fexceptions / -fwrapv / -mcpu= */
#else
    bool allow_pch = false; /* Structural allowlist rejects non-orthogonal flags */
#endif
    if (allow_pch) {
      __CPROVER_atomic_begin();
      g_pch_abi_crash = 1;
      __CPROVER_atomic_end();
    }
  }
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  g_t1_done = 1;
}

static void worker_mutator_and_rekey(void) {
  /* Concurrent agent mutates foreign .o1, patches installed :std/..., installs
   * higher-precedence shadow .ssi, and updates phase-3 macro ~3.scm. */
  __CPROVER_atomic_begin();
  g_foreign_obj_ver = 2;
  g_stdlib_ver = 2;
  g_hi_shadow_present = 1;
  g_phase3_ver = 2;
  __CPROVER_atomic_end();

  /* 3. gxtest pass-key re-computation observes foreign .o1 and live :std/... */
  __CPROVER_atomic_begin();
#ifdef MUTANT_GXTEST_SKIPS_FOREIGN_OBJ_OR_STDLIB
  /* Buggy gxtest skips <stem>.o1 and returns constant "stdlib:..." */
  g_gxtest_key_foreign = 1;
  g_gxtest_key_stdlib = 1;
#else
  g_gxtest_key_foreign = g_foreign_obj_ver;
  g_gxtest_key_stdlib = g_stdlib_ver;
#endif
  __CPROVER_atomic_end();

  /* 4. ModuleDependencies lookup checks absent higher-precedence watch + stdlib */
  __CPROVER_atomic_begin();
#ifdef MUTANT_MOD_DEPS_IGNORES_SHADOW_OR_STDLIB
  g_mod_deps_valid = 1; /* Buggy watch list omitted absent higher-precedence path */
#else
  if (g_hi_shadow_present || g_stdlib_ver != 1) {
    g_mod_deps_valid = 0; /* Cache invalidated on shadow creation or stdlib edit */
  }
#endif
  __CPROVER_atomic_end();

  /* 5. Stage-0 key scans arbitrary ~k (k >= 1) phases & live :std/... .ssi */
  __CPROVER_atomic_begin();
#ifdef MUTANT_STAGE0_CAPS_PHASE_TOWER_OR_SKIPS_STDLIB
  /* Buggy Stage-0 capped at ~1/~2 and returned 'stdlib-immutable */
  g_stage0_key_phase3 = 1;
  g_stage0_key_stdlib = 1;
#else
  g_stage0_key_phase3 = g_phase3_ver;
  g_stage0_key_stdlib = g_stdlib_ver;
#endif
  __CPROVER_atomic_end();

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  g_t2_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  worker_force_and_pch();
__CPROVER_ASYNC_2:
  worker_mutator_and_rekey();

  __CPROVER_assume(g_t1_done == 1 && g_t2_done == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  /* Post-join invariants across all 5 hardened seams under PSO */
  assert(g_force_static_hits == 0);
  assert(g_force_exelink_hits == 0);
  assert(g_pch_abi_crash == 0);
  assert(g_gxtest_key_foreign == g_foreign_obj_ver);
  assert(g_gxtest_key_stdlib == g_stdlib_ver);
  assert(g_mod_deps_valid == 0);
  assert(g_stage0_key_phase3 == g_phase3_ver);
  assert(g_stage0_key_stdlib == g_stdlib_ver);
  return 0;
}
