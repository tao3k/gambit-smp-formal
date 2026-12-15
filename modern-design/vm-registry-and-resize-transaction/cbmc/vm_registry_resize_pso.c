/*
 * CBMC weak-memory (PSO) verification for Gambit SMP Commit 9 (B2):
 *   1. Global lock-free vm_registry_gate + Dekker vm_pending_interrupts flush
 *   2. Per-VM lock-free member_gate + Dekker pending_interrupts + shrink safety
 *   3. Transactional grow rollback & parked child launch gate
 *
 * Verify SAFE:
 *   cbmc --mm pso --unwind 4 vm_registry_resize_pso.c
 *
 * Verify MUTANTS (each must FAIL):
 *   cbmc --mm pso --unwind 4 -DMUTANT_DROP_REGISTRY_FLUSH_DEKKER vm_registry_resize_pso.c
 *   cbmc --mm pso --unwind 4 -DMUTANT_DROP_MEMBER_GATE_CLOSE     vm_registry_resize_pso.c
 *   cbmc --mm pso --unwind 4 -DMUTANT_DROP_GROW_ROLLBACK         vm_registry_resize_pso.c
 *   cbmc --mm pso --unwind 4 -DMUTANT_DROP_LAUNCH_GATE_PARK      vm_registry_resize_pso.c
 */

#include <assert.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

static inline void fence_seq_cst(void)
{
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence",
                  "WWcumul", "RRcumul", "RWcumul", "WRcumul");
}

static inline void fence_release(void)
{
  __CPROVER_fence("WWfence", "RWfence", "WWcumul", "RWcumul");
}

static inline void fence_acquire(void)
{
  __CPROVER_fence("RRfence", "RWfence", "RRcumul", "RWcumul");
}

/* =========================================================================
 * Protocol 1: Global vm_registry_gate + Dekker vm_pending_interrupts flush
 * ========================================================================= */

#define REG_CLOSED 0
#define REG_OPEN   1
#define REG_WRITER 2
#define REG_READER 4

static int g_reg_gate = REG_WRITER;
static int g_reg_pending = 0;
static int g_reg_delivered = 0;
static int g_reg_done_writer = 0;
static int g_reg_done_raiser = 0;

static int reg_reader_try_begin(void)
{
  int ok = 0;
  __CPROVER_atomic_begin();
  if ((g_reg_gate & 3) == REG_OPEN) {
    g_reg_gate += REG_READER;
    ok = 1;
  }
  __CPROVER_atomic_end();
  if (ok)
    fence_acquire();
  return ok;
}

static void reg_reader_end(void)
{
  fence_release();
  __CPROVER_atomic_begin();
  g_reg_gate -= REG_READER;
  __CPROVER_atomic_end();
}

static void reg_flush(void)
{
  int bits = 0;
  if (!reg_reader_try_begin())
    return;
  __CPROVER_atomic_begin();
  bits = g_reg_pending;
  g_reg_pending = 0;
  __CPROVER_atomic_end();
  if (bits) {
    __CPROVER_atomic_begin();
    g_reg_delivered = 1;
    __CPROVER_atomic_end();
  }
  reg_reader_end();
}

static void reg_writer_open(void)
{
  fence_release();
  g_reg_gate = REG_OPEN;
#ifndef MUTANT_DROP_REGISTRY_FLUSH_DEKKER
  fence_seq_cst();
  reg_flush();
#endif
  __CPROVER_atomic_begin();
  g_reg_done_writer = 1;
  __CPROVER_atomic_end();
}

static void reg_raiser_interrupt(void)
{
  if (reg_reader_try_begin()) {
    __CPROVER_atomic_begin();
    g_reg_delivered = 1;
    __CPROVER_atomic_end();
    reg_reader_end();
  } else {
    g_reg_pending = 1;
#ifndef MUTANT_DROP_REGISTRY_FLUSH_DEKKER
    fence_seq_cst();
    reg_flush();
#endif
  }
  __CPROVER_atomic_begin();
  g_reg_done_raiser = 1;
  __CPROVER_atomic_end();
}

static void check_registry_dekker(void)
{
  g_reg_gate = REG_WRITER;
  g_reg_pending = 0;
  g_reg_delivered = 0;
  g_reg_done_writer = 0;
  g_reg_done_raiser = 0;

  __CPROVER_ASYNC_1: reg_writer_open();
  reg_raiser_interrupt();

  /* Once both writer-open and raiser have completed, the interrupt MUST be delivered. */
  if (g_reg_done_writer && g_reg_done_raiser) {
    assert(g_reg_delivered == 1);
  }
}

/* =========================================================================
 * Protocol 2: Per-VM member_gate shrink exclusion (zero retired-slot UAF)
 * ========================================================================= */

static int g_member_gate = 0;       /* bit 0 = closed, bits 1.. = readers<<1 */
static int g_proc_count = 2;
static int g_slot1_alive = 1;
static int g_uaf_detected = 0;

static int member_reader_try_begin(void)
{
  int ok = 0;
  __CPROVER_atomic_begin();
  if ((g_member_gate & 1) == 0) {
    g_member_gate += 2;
    ok = 1;
  }
  __CPROVER_atomic_end();
  if (ok)
    fence_acquire();
  return ok;
}

static void member_reader_end(void)
{
  fence_release();
  __CPROVER_atomic_begin();
  g_member_gate -= 2;
  __CPROVER_atomic_end();
}

static void member_raiser_once(void)
{
  if (member_reader_try_begin()) {
    int n = g_proc_count;
    fence_acquire();
    if (n >= 2) {
      if (g_slot1_alive == 0)
        g_uaf_detected = 1;
    }
    member_reader_end();
  }
}

static void member_shrink_once(void)
{
#ifndef MUTANT_DROP_MEMBER_GATE_CLOSE
  __CPROVER_atomic_begin();
  g_member_gate |= 1;
  __CPROVER_atomic_end();
  /* Wait for any in-flight reader to exit before shrinking/retiring slot 1. */
  __CPROVER_assume((g_member_gate & ~1) == 0);
  fence_acquire();
#endif
  g_proc_count = 1;
  fence_release();
  g_slot1_alive = 0;
}

static void check_member_shrink_exclusion(void)
{
  g_member_gate = 0;
  g_proc_count = 2;
  g_slot1_alive = 1;
  g_uaf_detected = 0;

  __CPROVER_ASYNC_1: member_raiser_once();
  member_shrink_once();

  assert(g_uaf_detected == 0);
}

/* =========================================================================
 * Protocol 3: Transactional grow rollback & parked child launch gate
 * ========================================================================= */

#define LAUNCH_PARKED 0
#define LAUNCH_RUN    1
#define LAUNCH_ABORT  2

static int g_slot2_pstate_init = 0;
static int g_slot2_launch_state = LAUNCH_PARKED;
static int g_slot2_entered_run = 0;
static int g_slot2_exited = 0;
static int g_grow_proc_count = 2;

static void child_slot2_thread(void)
{
#ifdef MUTANT_DROP_LAUNCH_GATE_PARK
  /* Mutant skips launch gate and immediately enters run loop! */
  g_slot2_entered_run = 1;
#else
  __CPROVER_assume(g_slot2_launch_state != LAUNCH_PARKED);
  fence_acquire();
  if (g_slot2_launch_state == LAUNCH_RUN) {
    g_slot2_entered_run = 1;
  }
#endif
  fence_release();
  g_slot2_exited = 1;
}

static void check_transactional_grow_rollback(void)
{
  int create_slot3_fails = nondet_int();
  g_slot2_pstate_init = 1;
  g_slot2_launch_state = LAUNCH_PARKED;
  g_slot2_entered_run = 0;
  g_slot2_exited = 0;
  g_grow_proc_count = 2;

  /* Slot 2 thread spawned parked before attempting slot 3 */
  __CPROVER_ASYNC_1: child_slot2_thread();

  if (create_slot3_fails) {
    /* Rollback transaction */
    fence_release();
    g_slot2_launch_state = LAUNCH_ABORT;
    __CPROVER_assume(g_slot2_exited == 1);
    fence_acquire();
#ifndef MUTANT_DROP_GROW_ROLLBACK
    g_slot2_pstate_init = 0;
#endif
    assert(g_grow_proc_count == 2);
    assert(g_slot2_entered_run == 0);
    assert(g_slot2_pstate_init == 0);
  } else {
    /* Commit transaction */
    g_grow_proc_count = 4;
    fence_release();
    g_slot2_launch_state = LAUNCH_RUN;
    __CPROVER_assume(g_slot2_exited == 1);
    fence_acquire();
    assert(g_grow_proc_count == 4);
    assert(g_slot2_entered_run == 1);
    assert(g_slot2_pstate_init == 1);
  }
}

int main(void)
{
  check_registry_dekker();
  check_member_shrink_exclusion();
  check_transactional_grow_rollback();
  return 0;
}
