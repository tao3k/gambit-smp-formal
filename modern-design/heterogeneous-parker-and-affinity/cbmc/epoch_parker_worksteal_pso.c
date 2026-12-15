/*
 * CBMC Weak-Memory (--mm pso) Verification for Epoch Parker & Work-Stealing:
 *   - Monotonic enqueue_epoch + ##wait-idle-if-unchanged! Dekker Parker
 *   - Lazy self-cleaning runq_nonempty_mask_ zero-false-negative invariant
 *   - VM-resize<->scheduler STW shrink unlink_retiring_processor_deq idle_count conservation
 *
 * Positive proof (0 mutants):
 *   cbmc --mm pso epoch_parker_worksteal_pso.c
 *
 * 4 Killed Negative Mutants (each MUST trigger VERIFICATION FAILED):
 *   -DMUTANT_DROP_PARKER_DEKKER_FENCE
 *   -DMUTANT_SKIP_EPOCH_RECHECK
 *   -DMUTANT_SHRINK_FORGOT_IDLE_DEC
 *   -DMUTANT_CLEAR_MASK_WHILE_NONEMPTY
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *, const char *, const char *, const char *, const char *, const char *);
extern int nondet_int(void);

static void full_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RRcumul");
}

/* Shared state between Producer (P0) and Idle Parker (P1) */
static volatile int runq0 = 0;
static volatile int proc_epoch0 = 0;
static volatile int idle_linked1 = 0;
static volatile int idle_count = 0;
static volatile int p1_sleeping = 0;
static volatile int wake_sent = 0;
static volatile int prod_done = 0;
static volatile int parker_done = 0;

static void *producer_thread(void *arg) {
  (void)arg;
  /* Producer P0: enqueue unpinned thread under lock(P0) + unlock(RELEASE),
     then STORE_RELEASE(slot15, epoch) -> Dekker SEQ_CST fence -> LOAD_ACQUIRE(idle_count). */
  runq0 = 1;
#ifndef MUTANT_DROP_ENQUEUE_TO_EPOCH_RELEASE
  __CPROVER_fence("WWfence", "RWfence", "WWcumul", "RWcumul", "", "");
#endif
  proc_epoch0 = 1;
#ifndef MUTANT_DROP_PARKER_DEKKER_FENCE
  full_fence();
#endif
  if (idle_count > 0) {
    wake_sent = 1;
  }
  full_fence();
  prod_done = 1;
  return 0;
}

static void *parker_thread(void *arg) {
  (void)arg;
  /* Parker P1: LOAD_ACQUIRE(epoch0) BEFORE scanning victims (LOAD_ACQUIRE(runq)). */
  int snap_ep = proc_epoch0;
  __CPROVER_fence("RRfence", "RWfence", "RRcumul", "RWcumul", "", "");
  int saw_work = runq0;
  if (!saw_work) {
    /* Publish idle into vm->processor-deq and increment idle_count (RELEASE) */
    idle_linked1 = 1;
    idle_count = 1;
#ifndef MUTANT_DROP_PARKER_DEKKER_FENCE
    full_fence();
#endif
    /* Recheck own runq + global epoch sum */
    int ep_now = proc_epoch0;
#ifdef MUTANT_SKIP_EPOCH_RECHECK
    int changed = 0;
    (void)ep_now;
    (void)snap_ep;
#else
    int changed = (ep_now != snap_ep);
#endif
    if (!changed) {
      p1_sleeping = 1;
    } else {
      idle_linked1 = 0;
      idle_count = 0;
    }
  }
  full_fence();
  parker_done = 1;
  return 0;
}

static void check_dekker_epoch_parker_pso(void) {
  runq0 = 0;
  proc_epoch0 = 0;
  idle_linked1 = 0;
  idle_count = 0;
  p1_sleeping = 0;
  wake_sent = 0;
  prod_done = 0;
  parker_done = 0;

__CPROVER_ASYNC_1:
  producer_thread(0);
  parker_thread(0);

  __CPROVER_assume(prod_done && parker_done);
  /* Lost-wakeup impossibility: if work was enqueued (runq0 == 1) and P1 entered
     sleep, producer MUST have observed idle_count > 0 and sent wake! */
  assert(!(runq0 == 1 && p1_sleeping == 1 && wake_sent == 0));
}

static void check_b2_b3_shrink_idle_conservation(void) {
  int deq_linked = 1;
  int vm_idle = 1;
  /* STW unlink_retiring_processor_deq(ps) */
  if (deq_linked) {
    deq_linked = 0;
#ifndef MUTANT_SHRINK_FORGOT_IDLE_DEC
    if (vm_idle > 0)
      vm_idle--;
#endif
  }
  assert(vm_idle == deq_linked);
}

static void check_lazy_runq_mask_coherence(void) {
  int q = 0;
  int bit_active = 0;
  uint32_t mask = 0u;

  /* Enqueue 2 threads */
  q += 2;
  if (!bit_active) {
    bit_active = 1;
    mask |= 1u;
  }

  /* Local dequeue 1 thread (still 1 left!) */
  q--;
#ifdef MUTANT_CLEAR_MASK_WHILE_NONEMPTY
  bit_active = 0;
  mask &= ~1u;
#else
  if (q == 0 && bit_active) {
    bit_active = 0;
    mask &= ~1u;
  }
#endif
  /* Zero false-negative invariant: q > 0 implies mask bit set! */
  assert(!(q > 0 && (mask & 1u) == 0u));

  /* Dequeue final thread and lazy-clear */
  q--;
  if (q == 0 && bit_active) {
    bit_active = 0;
    mask &= ~1u;
  }
  assert(bit_active == 0 && mask == 0u);
}

int main(void) {
  check_dekker_epoch_parker_pso();
  check_b2_b3_shrink_idle_conservation();
  check_lazy_runq_mask_coherence();
  return 0;
}
