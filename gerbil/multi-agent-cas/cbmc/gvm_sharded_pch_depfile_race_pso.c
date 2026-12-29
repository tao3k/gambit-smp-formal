/*
 * gvm_sharded_pch_depfile_race_pso.c
 *
 * CBMC --mm pso weak-memory verification harness for concurrent GVM Multi-Host
 * Shard Compilation (`src/std/make/cas/sharding.ss` + `toolchain.ss`):
 *   1. Single-Flight Two-Stage PCH/GCH Publication (`cas-ensure-two-stage-pch!`):
 *      Concurrent `parallel-map` shard workers racing to precompile `gambit.h.pch` /
 *      `gambit.h.gch` stage into private `.tmp.<tid>` files and publish via atomic
 *      `rename` after a PSO release barrier (`WWfence`), so peer shards never read
 *      a half-written PCH blob.
 *   2. Two-Level `-MD -MF` C-FFI Header Race Guard (`publish-two-level-ffi-manifest!`):
 *      If another agent mutates `#include "ffi.h"` concurrently (`hdr_mtime > out_mtime`),
 *      Shard 0 refuses to publish a torn `(base_key -> stale_header_digest)` manifest!
 *   3. Pure GVM Shard Isolation:
 *      Pure GVM shards (`Shard 1`) depend only on `(shard_body, abi)` and PCH, never
 *      being poisoned or unnecessarily invalidated by C-FFI header churn on Shard 0.
 */

#include <assert.h>

extern int nondet_int(void);

/* Shared Two-Stage PCH cache slot (`<cas>/pch/<abi>-obj.pch`) */
static int pch_ready   = 0;
static int pch_payload = 0;

/* Shared C-FFI header (`ffi.h`) concurrently edited by another agent */
static int ffi_hdr_ver   = 1;
static int ffi_hdr_mtime = 10;

/* Two-level CAS entry for Shard 0 (C-FFI) & direct CAS entry for Shard 1 (Pure GVM) */
static int shard0_cas_admitted     = 0;
static int shard0_cas_bound_hdr    = 0;
static int shard0_cas_compiled_hdr = 0;

static int shard1_cas_admitted     = 0;
static int shard1_cas_payload      = 0;

static int w_shard0_done = 0;
static int w_shard1_done = 0;
static int w_editor_done = 0;

static int ensure_two_stage_pch_pso(void) {
  if (pch_ready) {
    __CPROVER_fence("RRfence", "RWfence");
    return pch_payload;
  }
  /* Build PCH in thread-private staging file, then publish via release + atomic rename */
#ifdef MUTANT_PCH_NONATOMIC_PUBLICATION
  pch_ready = 1;
  pch_payload = 0x504348; /* BUG: ready visible before payload under PSO! */
#else
  int staged_pch = 0x504348;
  pch_payload = staged_pch;
  __CPROVER_fence("WWfence", "RWfence");
  pch_ready = 1;
#endif
  __CPROVER_fence("RRfence", "RWfence");
  return pch_payload;
}

/* Parallel Worker 0: Compiles Shard 0 (C-FFI + `-MD -MF` header depfile check) */
static void shard0_cffi_worker(void) {
  int pch = ensure_two_stage_pch_pso();
  assert(pch == 0x504348);

  /* Compiler reads `ffi.h` at compile time (`out_mtime = 15`) */
  int compiled_hdr_v = ffi_hdr_ver;
  int out_mtime      = 15;

  /* Post-compile two-level `-MD -MF` depfile scan & mtime race gate */
  __CPROVER_fence("RRfence", "RWfence");
  int post_hdr_mtime = ffi_hdr_mtime;
  int post_hdr_v     = ffi_hdr_ver;

#ifdef MUTANT_IGNORE_HEADER_MTIME_RACE
  /* BUG: Publishes two-level manifest keying `post_hdr_v` to `compiled_hdr_v`
   * even when `post_hdr_mtime > out_mtime`! */
  shard0_cas_compiled_hdr = compiled_hdr_v;
  shard0_cas_bound_hdr    = post_hdr_v;
  __CPROVER_fence("WWfence", "RWfence");
  shard0_cas_admitted     = 1;
#elif defined(MUTANT_SHARD0_DROP_HEADER_KEY)
  /* BUG: Keys Shard 0 without C-FFI header digest -> stale header reuse! */
  shard0_cas_compiled_hdr = compiled_hdr_v;
  shard0_cas_bound_hdr    = 999;
  __CPROVER_fence("WWfence", "RWfence");
  shard0_cas_admitted     = 1;
#else
  if (post_hdr_mtime <= out_mtime && post_hdr_v == compiled_hdr_v) {
    shard0_cas_compiled_hdr = compiled_hdr_v;
    shard0_cas_bound_hdr    = post_hdr_v;
    __CPROVER_fence("WWfence", "RWfence");
    shard0_cas_admitted     = 1;
  }
#endif

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w_shard0_done = 1;
}

/* Parallel Worker 1: Compiles Pure GVM Shard 1 concurrently via `parallel-map` */
static void shard1_pure_gvm_worker(void) {
  int pch = ensure_two_stage_pch_pso();
  assert(pch == 0x504348);

  shard1_cas_payload = pch + 1;
  __CPROVER_fence("WWfence", "RWfence");
  shard1_cas_admitted = 1;

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w_shard1_done = 1;
}

/* Concurrent Agent editing `ffi.h` mid-build! */
static void concurrent_header_editor(void) {
  if (nondet_int()) {
    ffi_hdr_ver   = 2;
    __CPROVER_fence("WWfence", "RWfence");
    ffi_hdr_mtime = 20; /* > out_mtime (15) */
  }
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w_editor_done = 1;
}

int main(void) {
  __CPROVER_ASYNC_1: shard0_cffi_worker();
  __CPROVER_ASYNC_2: shard1_pure_gvm_worker();
  __CPROVER_ASYNC_3: concurrent_header_editor();

  __CPROVER_assume(w_shard0_done == 1 && w_shard1_done == 1 && w_editor_done == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  assert(pch_ready == 1 && pch_payload == 0x504348);
  assert(shard1_cas_admitted == 1 && shard1_cas_payload == 0x504349);
  if (shard0_cas_admitted) {
    assert(shard0_cas_compiled_hdr == shard0_cas_bound_hdr);
  }
  return 0;
}
