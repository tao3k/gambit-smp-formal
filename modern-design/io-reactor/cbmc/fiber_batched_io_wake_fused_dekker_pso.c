/*
 * CBMC PSO Weak-Memory Verification Model:
 *   1. Busy-Aware Single-Shot Batched Quiet I/O Dispatch + Trailing wake_n under PSO
 *   2. Fused C-Side Dekker `peek_gen(ACQUIRE) -> EAGAIN -> has_waiter=1 -> seq_cst -> recheck gen`
 *   3. Busy-Carrier Single-Event Surplus Wake (`was_busy=1, woken=1 => surplus=1`)
 *   4. Unconditional `(thread-yield!)` before OS park (2-Level P-VM-Processor Fairness)
 *
 * Negative Mutants (all 6 must be caught by CBMC with exit code 10):
 *   MUTANT_1: Quiet I/O batch skips trailing wake_n (parked peer never woken!)
 *   MUTANT_2: Quiet I/O batch drops seq_cst fence before reading parker->waiters (PSO lost wake!)
 *   MUTANT_3: Fused C read/write snapshots seen_gen AFTER EAGAIN instead of BEFORE (lost edge!)
 *   MUTANT_4: Dekker park drops seq_cst fence between has_waiter=1 and c_gen load (PSO lost edge!)
 *   MUTANT_5: Busy-carrier in-band poll computes surplus = woken - 1 (strands task when woken==1!)
 *   MUTANT_6: Carrier elides (thread-yield!) when primordial/sibling Scheme threads share VM procs!
 */

#include <assert.h>
#include <stdbool.h>

extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_assume(bool);

static void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

/* ---- 1. Batched Quiet I/O Dispatch + Trailing wake_n under PSO ---- */
static int g_dq_tail = 0;
static int g_park_waiters = 0;
static int g_wake_n_saw_waiter = 0;
static int g_peer_saw_dq = 0;
static int g_peer_done = 0;

static void parked_peer(void) {
  g_park_waiters = 1;
  fence_seq_cst();
  g_peer_saw_dq = g_dq_tail;
  fence_seq_cst();
  g_peer_done = 1;
}

/* ---- 2. Fused C-Side Dekker peek_gen + EAGAIN Park under PSO ---- */
static int g_io_ready = 0;
static int g_c_gen = 0;
static int g_has_waiter = 0;
static int g_poller_saw_waiter = 0;
static int g_fiber_saw_edge = 0;
static int g_poller_done = 0;

static void io_poller_edge(void) {
  g_io_ready = 1;
  fence_seq_cst(); /* OS kernel: socket data ready happens-before kevent returns */
  g_c_gen = 1;
  fence_seq_cst();
  g_poller_saw_waiter = g_has_waiter;
  fence_seq_cst();
  g_poller_done = 1;
}

int main(void) {
  /* Verify 1: Quiet deque push + single trailing wake_n under PSO */
__CPROVER_ASYNC_1:
  parked_peer();
  g_dq_tail = 2; /* 2 quiet pushes */
#ifndef MUTANT_2
  fence_seq_cst();
#endif
#ifndef MUTANT_1
  g_wake_n_saw_waiter = g_park_waiters;
#endif
  __CPROVER_assume(g_peer_done == 1);
  assert(g_wake_n_saw_waiter == 1 || g_peer_saw_dq > 0);

  /* Verify 2: Fused C peek_gen BEFORE syscall + Dekker park under PSO */
  int seen_gen = 0;
__CPROVER_ASYNC_2:
  io_poller_edge();
#ifndef MUTANT_3
  seen_gen = g_c_gen; /* snapshot BEFORE read()/write() */
  fence_seq_cst();
#endif
  int got_ready = g_io_ready;
#ifdef MUTANT_3
  /* Bug: snapshot gen AFTER EAGAIN misses concurrent edge */
  seen_gen = g_c_gen;
#endif
  if (!got_ready) {
    g_has_waiter = 1;
#ifndef MUTANT_4
    fence_seq_cst();
#endif
    if (g_c_gen != seen_gen) {
      g_fiber_saw_edge = 1;
    }
  } else {
    g_fiber_saw_edge = 1;
  }
  __CPROVER_assume(g_poller_done == 1);
  assert(g_fiber_saw_edge == 1 || g_poller_saw_waiter == 1);

  /* Verify 3: Busy-carrier single-event surplus wake (was_busy=1, woken=1 => surplus=1) */
  int was_busy = 1;
  int woken = 1;
#ifndef MUTANT_5
  int surplus = was_busy ? woken : (woken > 1 ? woken - 1 : 0);
#else
  int surplus = (woken > 1 ? woken - 1 : 0);
#endif
  assert(!(was_busy && woken >= 1) || surplus >= 1);

  /* Verify 4: Unconditional (thread-yield!) before OS park for P-VM-proc fairness */
  int peer_scheme_threads_present = 1; /* primordial/sibling threads always share VM procs */
  int did_yield = 0;
#ifndef MUTANT_6
  did_yield = 1;
#endif
  assert(!peer_scheme_threads_present || did_yield == 1);
  return 0;
}
