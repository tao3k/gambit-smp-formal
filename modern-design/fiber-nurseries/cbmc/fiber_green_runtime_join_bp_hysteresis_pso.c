/*
 * CBMC PSO Weak-Memory Verification Model:
 *   1. Green `fiber-runtime-join!` Dekker Waiters + Zero Stolen VM Processor
 *   2. Green `fiber-runtime-shutdown!` Drain-Done Dekker + Zero Lost Wakeup
 *   3. Dual-Regime Blocking-Pool Hysteresis (Short-Burst Yield vs Heavy Green Park
 *      + BLOCKING_FFI Eviction under PSO)
 *
 * Negative Mutants (all 5 must be caught by CBMC with exit code 10):
 *   MUTANT_1: Join drops seq_cst fence between join_waiters++ and state check (lost wakeup!)
 *   MUTANT_2: Join parks in BLOCKING_FFI on p=1 stealing VM processor (VM proc stolen!)
 *   MUTANT_3: Shutdown drain-done drops seq_cst fence before waking join-cv (lost drain wake!)
 *   MUTANT_4: Dual-regime blocking pool lets carrier enter BLOCKING_FFI in short-burst regime
 *   MUTANT_5: Blocking submit drops FFI eviction on pend 0->1 (VM-proc starvation!)
 */

#include <assert.h>
#include <stdbool.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_assume(bool);

static void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

/* ---- 1. Green fiber-runtime-join! Dekker & Zero VM-Proc Steal ---- */
static int g_j_state = 0;
static int g_j_waiters = 0;
static int g_j_caller_saw_done = 0;
static int g_j_worker_saw_waiter = 0;
static int g_j_stole_vm_proc = 0;
static int g_j_done = 0;

static void join_caller(void) {
#ifdef MUTANT_2
  g_j_stole_vm_proc = 1;
#endif
  g_j_waiters = 1;
#ifndef MUTANT_1
  fence_seq_cst();
#endif
  g_j_caller_saw_done = g_j_state;
  fence_seq_cst();
  g_j_done = 1;
}

/* ---- 2. Green fiber-runtime-shutdown! Drain-Done Dekker ---- */
static int g_sd_drain_done = 0;
static int g_sd_waiters = 0;
static int g_sd_caller_saw_done = 0;
static int g_sd_carrier_saw_waiter = 0;
static int g_sd_done = 0;

static void shutdown_carrier(void) {
  g_sd_drain_done = 1;
#ifndef MUTANT_3
  fence_seq_cst();
#endif
  g_sd_carrier_saw_waiter = g_sd_waiters;
  fence_seq_cst();
  g_sd_done = 1;
}

/* ---- 3. Dual-Regime Blocking-Pool Hysteresis under PSO ---- */
static int g_bp_pend = 0;
static int g_bp_ffi_waiters = 0;
static int g_bp_evict = 0;
static int g_bp_car_released_vm = 0; /* 1 if yielded or green-parked */
static int g_bp_car_done = 0;

static void bp_hysteresis_carrier(void) {
#ifdef MUTANT_4
  /* Bug: enters BLOCKING_FFI during short burst instead of yielding VM proc */
  g_bp_ffi_waiters = 1;
  fence_seq_cst();
  g_bp_car_released_vm = 0;
#else
  if (g_bp_pend > 0) {
    /* Either short-burst (thread-yield!) or heavy (%bp-carrier-park!): both release VM proc! */
    g_bp_car_released_vm = 1;
  } else {
    g_bp_ffi_waiters = 1;
    fence_seq_cst();
    if (g_bp_pend > 0) {
      g_bp_ffi_waiters = 0;
      g_bp_car_released_vm = 1;
    } else {
      g_bp_car_released_vm = 0;
    }
  }
#endif
  fence_seq_cst();
  g_bp_car_done = 1;
}

int main(void) {
  /* Verify 1: Green join! Dekker wakeup & zero stolen VM processor */
__CPROVER_ASYNC_1:
  join_caller();
  g_j_state = 1;
#ifndef MUTANT_1
  fence_seq_cst();
#endif
  g_j_worker_saw_waiter = g_j_waiters;
  __CPROVER_assume(g_j_done == 1);
  assert(g_j_stole_vm_proc == 0);
  assert(g_j_caller_saw_done == 1 || g_j_worker_saw_waiter == 1);

  /* Verify 2: Green shutdown drain-done Dekker */
__CPROVER_ASYNC_2:
  shutdown_carrier();
  g_sd_waiters = 1;
#ifndef MUTANT_3
  fence_seq_cst();
#endif
  g_sd_caller_saw_done = g_sd_drain_done;
  __CPROVER_assume(g_sd_done == 1);
  assert(g_sd_caller_saw_done == 1 || g_sd_carrier_saw_waiter == 1);

  /* Verify 3: Dual-regime blocking pool hysteresis & eviction */
__CPROVER_ASYNC_3:
  bp_hysteresis_carrier();
  g_bp_pend = 1;
  fence_seq_cst();
#ifndef MUTANT_5
  if (g_bp_ffi_waiters > 0) {
    g_bp_evict = 1;
  }
#endif
  __CPROVER_assume(g_bp_car_done == 1);
  assert(g_bp_car_released_vm == 1 || g_bp_evict == 1);
  return 0;
}
