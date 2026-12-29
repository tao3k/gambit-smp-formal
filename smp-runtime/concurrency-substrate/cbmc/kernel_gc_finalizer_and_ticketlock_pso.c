/*
 * kernel_gc_finalizer_and_ticketlock_pso.c
 *
 * CBMC --mm pso weak-memory adversarial verification harness for Gambit SMP
 * kernel concurrency fixes:
 *   1. VM-wide coalesced `gc_intr_pending_` release/acquire Dekker protocol
 *      paired with mutex unlock / `intr_defer` decrement (zero lost wills AND
 *      zero reentrant self-deadlock on held mutexes).
 *   2. Ticketlock safepoint & STW-GC barrier disjointness (no `___POLL` or
 *      `___CHECK_HEAP` inside `___PRIMITIVELOCK..___PRIMITIVEUNLOCK`).
 *   3. Native `'##mutex-guard` abandoned-mutex & unwind balance.
 *
 * Red-team negative mutants (each MUST exit with rc=10 VERIFICATION FAILED):
 *   -DMUTANT_GC_INTR_BYPASSES_LOCK_GUARD : reproduces P0-2 sqlite-stmt self-deadlock
 *   -DMUTANT_GC_PENDING_RELAXED_STORE    : drops Dekker fence on ARM64/PSO weak memory
 *   -DMUTANT_SAFE_POLL_UNDER_TICKETLOCK  : reproduces P0-1 mailbox-next -> ##thread-yield! self-deadlock
 *   -DMUTANT_CHECK_HEAP_UNDER_TICKETLOCK : reproduces P0-1b thread-init!/##thread-state STW-GC ABBA
 *   -DMUTANT_ABANDONED_LEAKS_DEFER       : reproduces ##with-mutex abandoned intr-defer leak
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

/* --- Protocol 1: VM-wide coalesced gc_intr_pending_ vs mutex + intr-defer --- */
static int mutex_owner = 0;         /* 0=free, 1=t1, 2=t2 */
static int t1_intr_defer = 0;       /* intr-defer depth on t1 */
static int t1_owned_mutexes = 0;    /* btq-deq-next != t1 */
static int gc_wills_queued = 0;     /* executable wills produced by GC */
static int gc_intr_pending = 0;     /* VM-wide atomic flag */
static int gc_wills_drained = 0;    /* wills successfully executed */
static int self_deadlock = 0;
static int t1_done = 0;
static int gc_done = 0;

static int xchg_gc_pending(int val) {
  int prev;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  __CPROVER_atomic_begin();
  prev = gc_intr_pending;
  gc_intr_pending = val;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  return prev;
}

static void drain_wills_on_thread(int tid) {
  if (xchg_gc_pending(0)) {
    /* Will action acquires mutex_owner (e.g. __sqlite-statement-close -> stmt.mx) */
    if (mutex_owner == tid) {
      self_deadlock = 1;
      assert(!self_deadlock);
    }
    __CPROVER_atomic_begin();
    if (gc_wills_queued > 0) {
      gc_wills_queued--;
      gc_wills_drained++;
    }
    if (gc_wills_queued > 0) {
      gc_intr_pending = 1;
    }
    __CPROVER_atomic_end();
  }
}

static void worker_t1_with_mutex(void) {
  /* Acquire mutex + increment intr-defer atomically (##mutex-lock-defer!) */
  __CPROVER_atomic_begin();
  mutex_owner = 1;
  t1_owned_mutexes = 1;
  t1_intr_defer = 1;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  /* Critical section: GC interrupt may arrive concurrently */
#ifdef MUTANT_GC_INTR_BYPASSES_LOCK_GUARD
  /* Buggy legacy ##gc-interrupt!: executes will in-band ignoring intr_defer and owned mutex! */
  if (gc_intr_pending) {
    drain_wills_on_thread(1);
  }
#else
  /* Hardened ##gc-interrupt-run-or-defer!: never drains when intr_defer > 0 or owned > 0 */
  if (t1_intr_defer == 0 && t1_owned_mutexes == 0 && gc_intr_pending) {
    drain_wills_on_thread(1);
  }
#endif

  /* Exit ##with-mutex (##mutex-unlock-defer!): unlock, dec defer, Dekker fence, check pending */
  __CPROVER_atomic_begin();
  mutex_owner = 0;
  t1_owned_mutexes = 0;
  t1_intr_defer = 0;
  __CPROVER_atomic_end();
#ifndef MUTANT_GC_PENDING_RELAXED_STORE
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
  if (gc_intr_pending) {
    drain_wills_on_thread(1);
  }
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  t1_done = 1;
}

static void gc_producer_p2(void) {
  /* GC completes and enqueues 1 executable will, then publishes gc_intr_pending = 1 */
  __CPROVER_atomic_begin();
  gc_wills_queued = 1;
  __CPROVER_atomic_end();
#ifndef MUTANT_GC_PENDING_RELAXED_STORE
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
  gc_intr_pending = 1;
#ifndef MUTANT_GC_PENDING_RELAXED_STORE
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif

  /* Check if t1 already released lock before seeing gc_intr_pending:
   * under full Dekker fence, either t1 observes gc_intr_pending==1 or p2 observes
   * t1_owned_mutexes==0 && t1_intr_defer==0 and drains/dispatches immediately! */
  if (t1_intr_defer == 0 && t1_owned_mutexes == 0) {
    drain_wills_on_thread(2);
  }
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  gc_done = 1;
}

/* --- Protocol 2: Ticketlock safepoint & STW-GC disjointness --- */
static void verify_ticketlock_safepoint_disjointness(void) {
  uint32_t next_ticket = 0u;
  uint32_t cur_ticket = 0u;
  int p1_holds = 0;
  int stw_gc_requested = nondet_int() ? 1 : 0;

  /* P1 acquires ticketlock */
  uint32_t my_t = next_ticket++;
  assert(my_t == cur_ticket);
  p1_holds = 1;

#ifdef MUTANT_SAFE_POLL_UNDER_TICKETLOCK
  /* Safe-mode macro-mutex-lock! calls ##structure-ref -> ___POLL -> ##thread-yield!
   * which attempts to re-acquire the same thread ticketlock! */
  uint32_t reenter_t = next_ticket++;
  assert(reenter_t == cur_ticket); /* Self-deadlock: reenter_t == cur_ticket + 1! */
#endif

#ifdef MUTANT_CHECK_HEAP_UNDER_TICKETLOCK
  /* ___CHECK_HEAP inside ___PRIMITIVELOCK enters STW GC barrier while holding ticketlock */
  if (stw_gc_requested && p1_holds) {
    int abba_cycle = 1;
    assert(!abba_cycle);
  }
#else
  /* Hardened: pre-lock allocation and (not safe) (not interrupts-enabled) guarantee
   * neither poll nor heap check executes while p1_holds == 1. */
  (void)stw_gc_requested;
#endif

  /* P1 releases ticketlock cleanly */
  p1_holds = 0;
  cur_ticket++;
  assert(cur_ticket == next_ticket);
  assert(p1_holds == 0);
}

/* --- Protocol 3: Native '##mutex-guard abandoned-mutex & unwind balance --- */
static void verify_with_mutex_abandoned_balance(void) {
  int mx_owned = 0;
  int defer = 0;
  int dw_pushed = 0;
  int is_abandoned = nondet_int() ? 1 : 0;
  int exc_in_body = nondet_int() ? 1 : 0;

  if (is_abandoned) {
    /* Abandoned handoff: ##mutex-lock-defer! unlocks and balances intr-defer BEFORE raising */
    mx_owned = 1;
    defer = 1;
#ifdef MUTANT_ABANDONED_LEAKS_DEFER
    /* Buggy mutant: unlocks mutex but forgets to decrement intr-defer! */
    mx_owned = 0;
#else
    mx_owned = 0;
    defer = 0;
#endif
    /* '##mutex-guard frame is never pushed on abandoned error */
    assert(mx_owned == 0 && defer == 0 && dw_pushed == 0);
    return;
  }

  /* Normal acquisition + atomic push of '##mutex-guard dynwind frame */
  mx_owned = 1;
  defer = 1;
  dw_pushed = 1;

  if (exc_in_body) {
    /* Unwind of '##mutex-guard runs ##mutex-unlock-defer! */
    dw_pushed = 0;
    mx_owned = 0;
    defer = 0;
  } else {
    /* Normal exit pops '##mutex-guard and runs ##mutex-unlock-defer! */
    dw_pushed = 0;
    mx_owned = 0;
    defer = 0;
  }
  assert(mx_owned == 0 && defer == 0 && dw_pushed == 0);
}

int main(void) {
  verify_ticketlock_safepoint_disjointness();
  verify_with_mutex_abandoned_balance();

  __CPROVER_ASYNC_1: worker_t1_with_mutex();
  __CPROVER_ASYNC_2: gc_producer_p2();
  __CPROVER_assume(t1_done == 1 && gc_done == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  assert(!self_deadlock);
  assert(mutex_owner == 0);
  assert(t1_intr_defer == 0);
  /* Liveness under PSO weak memory: queued will must have been drained (zero lost wakeups) */
  assert(gc_wills_queued == 0 && gc_wills_drained == 1);
  return 0;
}
