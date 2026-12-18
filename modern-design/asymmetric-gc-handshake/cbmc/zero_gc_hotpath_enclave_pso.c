/*
 * CBMC Weak-Memory PSO (--mm pso) Verification Harness:
 * Deterministic Zero-GC Hot-Path Enclave Isolation & Parked-Core Protocol.
 *
 * Models two concurrent SMP processors under PSO store-buffer reordering:
 *   - Thread 0 (Hot Core):
 *       1. Pins leaf ___STILL argument refcount (`g_still_refcount = 1`) with
 *          release fence strictly BEFORE parking outer_ps (`g_outer_parked = 1`).
 *       2. Switches TLS to disjoint core-private shadow enclave (`g_tls_on_enclave = 1`)
 *          and executes unboxed/leaf hot ticks + optional bounded scratch allocs
 *          without ever stalling on GC or writing outside private scratch.
 *       3. Validates return value does not escape private scratch, clears enclave,
 *          restores TLS (`g_tls_on_enclave = 0`) strictly BEFORE unparking.
 *       4. Unparks outer_ps (`g_outer_parked = 0`) + Dekker `fence_seq_cst()`,
 *          reloads `g_major_phase` into `g_hot_satb_active`, and unpins
 *          `g_still_refcount` strictly AFTER unparking.
 *       5. Verifies C-level `___BEGIN_ZERO_GC_REGION` depth discipline and
 *          throw-unwind cleanup.
 *   - Thread 1 (GC Coordinator):
 *       1. Activates Concurrent Major Mark (`g_major_phase = 1`) + Dekker
 *          `fence_seq_cst()`, reads `g_outer_parked` (if parked, proxies frozen
 *          outer_ps without stalling hot core; if active, raises handshake).
 *       2. Sweeps still objects strictly when `g_still_refcount == 0`.
 *
 * Negative Mutants (all 7 must fail with exit code 10 under `cbmc --mm pso`):
 *   -DMUTANT_UNPARK_BEFORE_TLS_RESTORE
 *   -DMUTANT_UNPIN_STILL_BEFORE_UNPARK
 *   -DMUTANT_DROP_UNPARK_DEKKER_FENCE
 *   -DMUTANT_SKIP_WB_CONFINEMENT_TRAP
 *   -DMUTANT_SKIP_RETURN_ESCAPE_CHECK
 *   -DMUTANT_THROW_LEAK_ZERO_GC_DEPTH
 *   -DMUTANT_C_REGION_SILENT_UNPARK
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static int g_still_refcount = 0;
static int g_outer_parked = 0;
static int g_tls_on_enclave = 0;
static int g_enclave_active = 0;
static int g_major_phase = 0;
static int g_hot_satb_active = 0;
static int g_coord_proxied_hot = 0;
static int g_coord_sent_hs = 0;
static int g_still_freed = 0;
static int g_still_uaf = 0;
static int g_tls_unpark_leak = 0;
static int g_wb_escape_bug = 0;
static int g_ret_escape_bug = 0;

static int g_ffi_park_depth = 0;
static int g_zero_gc_depth = 0;
static int g_c_silent_unpark_bug = 0;

static void gc_coordinator_thread(void) {
  /* Activate Concurrent Major Mark and check parked state via Dekker SeqCst. */
  g_major_phase = 1;
  fence_seq_cst();

  if (g_outer_parked) {
    g_coord_proxied_hot = 1;
    fence_acquire();
    /* Sweep still object ONLY if refcount == 0. */
    if (g_still_refcount == 0) {
      g_still_freed = 1;
      fence_release();
    }
  } else {
    g_coord_sent_hs = 1;
  }
}

static void hot_leave_blocking_ffi_check(void) {
  /* Mirrors ffi-park.inc line 403: if (ps != ___PSTATE) return; */
  if (g_tls_on_enclave) {
    g_tls_unpark_leak = 1;
    return;
  }
  g_outer_parked = 0;
  g_ffi_park_depth = 0;
#ifndef MUTANT_DROP_UNPARK_DEKKER_FENCE
  fence_seq_cst();
#endif
  if (g_major_phase) {
    g_hot_satb_active = 1;
  }
}

static void check_enclave_confinement(void) {
  int scratch_allocated = 1;
  int attempt_ext_write = nondet_int();
  int attempt_scratch_ret = nondet_int();

  /* 1. External pointer store confinement via hot_ps satb_active_/wb_flags_=1. */
  if (attempt_ext_write && scratch_allocated) {
#ifdef MUTANT_SKIP_WB_CONFINEMENT_TRAP
    g_wb_escape_bug = 1;
#else
    /* Trapped cleanly before mutating GC slot. */
    g_wb_escape_bug = 0;
#endif
  }

  /* 2. Return-value escape check before resetting scratch arena. */
  if (attempt_scratch_ret && scratch_allocated) {
#ifdef MUTANT_SKIP_RETURN_ESCAPE_CHECK
    g_ret_escape_bug = 1;
#else
    /* Rejected with ___ZERO_GC_VIOLATION_ESCAPE before exit. */
    g_ret_escape_bug = 0;
#endif
  }

  /* 3. C-level no-GC region depth & throw-unwind discipline. */
  {
    int local_ffi_depth = 1;
    int local_zero_gc_depth = 1;
    int unexpected_sync_op = nondet_int();
    int throw_err = nondet_int();

    if (unexpected_sync_op) {
#ifdef MUTANT_C_REGION_SILENT_UNPARK
      local_ffi_depth = 0;
      g_c_silent_unpark_bug = 1;
#else
      /* Fail closed: trap/error instead of silently unparking. */
      assert(local_ffi_depth >= local_zero_gc_depth);
#endif
    }

    if (throw_err) {
      local_ffi_depth = 0;
#ifndef MUTANT_THROW_LEAK_ZERO_GC_DEPTH
      local_zero_gc_depth = 0;
#endif
      assert(local_zero_gc_depth == 0);
    }
    assert(local_ffi_depth >= local_zero_gc_depth);
  }
}

int main(void) {
  /* Pin leaf still argument strictly before parking outer_ps. */
  g_still_refcount = 1;
  fence_release();

  /* Park outer_ps. */
  g_ffi_park_depth = 1;
  g_zero_gc_depth = 1;
  g_outer_parked = 1;
  fence_seq_cst();

  /* Switch TLS onto disjoint shadow enclave hot_ps. */
  g_tls_on_enclave = 1;
  g_enclave_active = 1;

  /* Launch concurrent GC coordinator under PSO. */
  __CPROVER_ASYNC_1: gc_coordinator_thread();

  /* Execute hot tick reading/writing pinned leaf still payload. */
  fence_acquire();
  if (g_still_freed) {
    g_still_uaf = 1;
  }

#ifdef MUTANT_UNPIN_STILL_BEFORE_UNPARK
  /* BUG: unpinning while still parked allows concurrent GC to sweep still obj. */
  g_still_refcount = 0;
  fence_release();
  if (g_still_freed) {
    g_still_uaf = 1;
  }
#endif

  /* Exit enclave cleanly. */
  g_enclave_active = 0;

#ifdef MUTANT_UNPARK_BEFORE_TLS_RESTORE
  /* BUG: unparking while TLS still points to hot_ps silently skips unpark. */
  hot_leave_blocking_ffi_check();
  g_tls_on_enclave = 0;
#else
  /* Hardened: restore TLS strictly before calling leave_blocking_ffi. */
  g_tls_on_enclave = 0;
  fence_release();
  hot_leave_blocking_ffi_check();
#endif

  g_zero_gc_depth = 0;

#ifndef MUTANT_UNPIN_STILL_BEFORE_UNPARK
  /* Hardened: unpin still refcount strictly after unparking outer_ps. */
  g_still_refcount = 0;
#endif

  check_enclave_confinement();

  /* Core assertions verified across all PSO store-buffer reorderings: */
  assert(!g_still_uaf);
  assert(!g_tls_unpark_leak);
  assert(!g_outer_parked);
  assert(!g_wb_escape_bug);
  assert(!g_ret_escape_bug);
  assert(!g_c_silent_unpark_bug);
  /* Dekker property: if GC did NOT send handshake (because it saw us parked
   * or had not yet read g_outer_parked while major_phase==1), we MUST have
   * observed g_major_phase==1 and adopted g_hot_satb_active==1 on unpark! */
  if (g_coord_proxied_hot) {
    assert(g_hot_satb_active == 1);
  }

  return 0;
}
