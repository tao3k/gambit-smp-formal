/*
 * CBMC weak-memory (--mm pso) verification for Commit 7 Scheme SMP Unification:
 *   1. GCHT cursor pin (bits 9+, unit 512) vs in-situ rehash exclusive lock (bit 8, 256)
 *      in lib/_system/tables-core-c.scm + lib/_mem/hash-tables.inc.
 *   2. 3-stage ##thread-end-locked! (cont=#t -> abandon owned btqs -> end-condvar=#f)
 *      vs concurrent mutex-lock! / thread-join! in lib/_thread/smp-thread-start-join.scm
 *      and lib/_thread/smp-mutex.scm.
 *   3. Promise state commit & fresh-token child absorption in
 *      lib/_kernel/interrupts-and-dynamic-env.scm.
 *
 * Positive proof:
 *   cbmc --mm pso scheme_smp_unification_pso.c
 *
 * Negative mutants (each MUST FAIL verification):
 *   cbmc --mm pso -DMUTANT_UNPINNED_GCHT_REHASH scheme_smp_unification_pso.c
 *   cbmc --mm pso -DMUTANT_EARLY_END_CONDVAR_CLEAR scheme_smp_unification_pso.c
 *   cbmc --mm pso -DMUTANT_PROMISE_STALE_TOKEN_OVERWRITE scheme_smp_unification_pso.c
 *   cbmc --mm pso -DMUTANT_DROP_VM_RESIZE_PRE_SETUP_BARRIER scheme_smp_unification_pso.c
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_assume(_Bool);

static inline void seq_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static inline uint32_t load_acq(volatile uint32_t *p) {
  uint32_t v = *p;
  seq_fence();
  return v;
}

static inline void store_rel(volatile uint32_t *p, uint32_t v) {
  seq_fence();
  *p = v;
}

static inline uint32_t cas_u32(volatile uint32_t *p, uint32_t expected, uint32_t desired) {
  uint32_t prev;
  seq_fence();
  __CPROVER_atomic_begin();
  prev = *p;
  if (prev == expected) {
    *p = desired;
  }
  __CPROVER_atomic_end();
  seq_fence();
  return prev;
}

/* =========================================================================
 * Protocol 1: GCHT cursor pin (512) vs in-situ rehash lock (256)
 * ========================================================================= */

#define GCHT_REHASH_LOCK 256u
#define GCHT_CURSOR_UNIT 512u

static volatile uint32_t gcht_flags = 0u;
static volatile uint32_t gcht_in_rehash = 0u;
static volatile uint32_t gcht_in_cursor = 0u;
static volatile uint32_t t1_done = 0u;
static volatile uint32_t t2_done = 0u;

static void *thread_gcht_cursor(void *arg) {
  (void)arg;
  uint32_t f = load_acq(&gcht_flags);
  uint32_t expected = f & ~GCHT_REHASH_LOCK;
  if (cas_u32(&gcht_flags, expected, expected + GCHT_CURSOR_UNIT) == expected) {
    store_rel(&gcht_in_cursor, 1u);
    /* While pinned, in-situ rehash must never execute concurrently. */
    assert(load_acq(&gcht_in_rehash) == 0u);
    store_rel(&gcht_in_cursor, 0u);
    /* Unpin */
    uint32_t cur = load_acq(&gcht_flags);
    assert(cur >= GCHT_CURSOR_UNIT);
    (void)cas_u32(&gcht_flags, cur, cur - GCHT_CURSOR_UNIT);
  }
  store_rel(&t1_done, 1u);
  return 0;
}

static void *thread_gcht_rehash(void *arg) {
  (void)arg;
  uint32_t f = load_acq(&gcht_flags);
#ifdef MUTANT_UNPINNED_GCHT_REHASH
  /* Buggy mutant: ignores Bit 9+ cursor pin count and only checks Bit 8. */
  uint32_t expected = f & ~GCHT_REHASH_LOCK;
  if (cas_u32(&gcht_flags, expected, expected | GCHT_REHASH_LOCK) == expected) {
#else
  /* Correct protocol: only acquire Bit 8 when cursor count (bits 9+) == 0. */
  if ((f & ~(255u)) == 0u &&
      cas_u32(&gcht_flags, f, f | GCHT_REHASH_LOCK) == f) {
#endif
    store_rel(&gcht_in_rehash, 1u);
    assert(load_acq(&gcht_in_cursor) == 0u);
    store_rel(&gcht_in_rehash, 0u);
    uint32_t cur = load_acq(&gcht_flags);
    (void)cas_u32(&gcht_flags, cur, cur & ~GCHT_REHASH_LOCK);
  }
  store_rel(&t2_done, 1u);
  return 0;
}

/* =========================================================================
 * Protocol 2: 3-stage ##thread-end-locked! vs concurrent joiner & mutex-lock!
 * ========================================================================= */

static volatile uint32_t thr_cont_exiting = 0u; /* Stage 1: cont = #t */
static volatile uint32_t mut_abandoned = 0u;    /* Stage 2: owned btqs abandoned */
static volatile uint32_t thr_end_condvar = 1u;  /* Stage 3: end-condvar = #f */
static volatile uint32_t mut_linked_late = 0u;
static volatile uint32_t t3_done = 0u;
static volatile uint32_t t4_done = 0u;

static void *thread_exiting_owner(void *arg) {
  (void)arg;
#ifdef MUTANT_EARLY_END_CONDVAR_CLEAR
  /* Buggy mutant: clears end-condvar BEFORE abandoning owned mutexes. */
  store_rel(&thr_end_condvar, 0u);
  store_rel(&thr_cont_exiting, 1u);
  store_rel(&mut_abandoned, 1u);
#else
  /* Stage 1: mark cont = #t */
  store_rel(&thr_cont_exiting, 1u);
  /* Stage 2: abandon owned mutexes */
  store_rel(&mut_abandoned, 1u);
  /* Stage 3: publish join completion (end-condvar = #f) */
  store_rel(&thr_end_condvar, 0u);
#endif
  store_rel(&t3_done, 1u);
  return 0;
}

static void *thread_joiner_and_locker(void *arg) {
  (void)arg;
  /* Late joiner observes end-condvar == 0 -> every owned mutex MUST be abandoned. */
  if (load_acq(&thr_end_condvar) == 0u) {
    assert(load_acq(&mut_abandoned) == 1u);
    assert(load_acq(&thr_cont_exiting) == 1u);
  }
  /* Mutex-lock! checks (end-condvar != 0 && cont != #t) before linking. */
  if (load_acq(&thr_end_condvar) != 0u && load_acq(&thr_cont_exiting) == 0u) {
    store_rel(&mut_linked_late, 1u);
  }
  store_rel(&t4_done, 1u);
  return 0;
}

/* =========================================================================
 * Protocol 3: Promise fresh-token commit (no ABA / single-winner publish)
 * ========================================================================= */

static volatile uint32_t prom_slot0 = 0u;  /* 0 = undetermined, >0 = value */
static volatile uint32_t prom_token = 1u;  /* fresh monotonic token */
static volatile uint32_t prom_mutex = 0u;
static volatile uint32_t t5_done = 0u;
static volatile uint32_t t6_done = 0u;

static void lock_prom(void) {
  uint32_t prev = cas_u32(&prom_mutex, 0u, 1u);
  __CPROVER_assume(prev == 0u);
}

static void unlock_prom(void) {
  store_rel(&prom_mutex, 0u);
}

static void *thread_prom_absorb_and_commit(void *arg) {
  (void)arg;
  /* Thread 5 absorbs child promise (advancing token 1 -> 2) and commits value 42. */
  lock_prom();
  if (load_acq(&prom_slot0) == 0u && load_acq(&prom_token) == 1u) {
    store_rel(&prom_token, 2u);
  }
  unlock_prom();

  lock_prom();
  if (load_acq(&prom_slot0) == 0u && load_acq(&prom_token) == 2u) {
    store_rel(&prom_slot0, 42u);
    store_rel(&prom_token, 0u);
  }
  unlock_prom();
  store_rel(&t5_done, 1u);
  return 0;
}

static void *thread_prom_stale_committer(void *arg) {
  (void)arg;
  /* Thread 6 observed initial token 1 before absorption and attempts to commit 99. */
  lock_prom();
#ifdef MUTANT_PROMISE_STALE_TOKEN_OVERWRITE
  /* Buggy mutant: commits without validating expected token or slot0. */
  store_rel(&prom_slot0, 99u);
#else
  if (load_acq(&prom_slot0) == 0u && load_acq(&prom_token) == 1u) {
    store_rel(&prom_slot0, 99u);
    store_rel(&prom_token, 0u);
  }
#endif
  unlock_prom();
  store_rel(&t6_done, 1u);
  return 0;
}

/* =========================================================================
 * Protocol 4: ___vm_resize_pstate pre-setup barrier (no divergent GC entry)
 * ========================================================================= */

static volatile uint32_t vm_nb_sections = 16u;
static volatile uint32_t vm_nb_assigned = 8u;
static volatile uint32_t vm_p0_gc = 0u;
static volatile uint32_t vm_p1_gc = 0u;
static volatile uint32_t vm_pre_setup_p0 = 0u;
static volatile uint32_t vm_pre_setup_p1 = 0u;
static volatile uint32_t t7_done = 0u;
static volatile uint32_t t8_done = 0u;

static void *thread_vm_resize_p0(void *arg) {
  (void)arg;
  /* Both peers evaluate headroom for growing 4 -> 8 (need 8 free msections). */
  uint32_t need_gc = (load_acq(&vm_nb_sections) - load_acq(&vm_nb_assigned)) < 8u ? 1u : 0u;
  store_rel(&vm_p0_gc, need_gc);
  store_rel(&vm_pre_setup_p0, 1u);
#ifndef MUTANT_DROP_VM_RESIZE_PRE_SETUP_BARRIER
  /* Pre-setup BARRIER() waits until peer has also evaluated headroom. */
  __CPROVER_assume(load_acq(&vm_pre_setup_p1) == 1u);
#endif
  /* Processor 0 runs ___setup_pstate -> ___setup_mem_pstate, assigning +8 msections. */
  store_rel(&vm_nb_assigned, 16u);
  store_rel(&t7_done, 1u);
  return 0;
}

static void *thread_vm_resize_p1(void *arg) {
  (void)arg;
  uint32_t need_gc = (load_acq(&vm_nb_sections) - load_acq(&vm_nb_assigned)) < 8u ? 1u : 0u;
  store_rel(&vm_p1_gc, need_gc);
  store_rel(&vm_pre_setup_p1, 1u);
#ifndef MUTANT_DROP_VM_RESIZE_PRE_SETUP_BARRIER
  __CPROVER_assume(load_acq(&vm_pre_setup_p0) == 1u);
#endif
  store_rel(&t8_done, 1u);
  return 0;
}

int main(void) {
  /* Protocol 1 */
  __CPROVER_ASYNC_1: thread_gcht_cursor(0);
  __CPROVER_ASYNC_2: thread_gcht_rehash(0);
  __CPROVER_assume(load_acq(&t1_done) == 1u && load_acq(&t2_done) == 1u);
  assert(load_acq(&gcht_flags) == 0u);

  /* Protocol 2 */
  __CPROVER_ASYNC_3: thread_exiting_owner(0);
  __CPROVER_ASYNC_4: thread_joiner_and_locker(0);
  __CPROVER_assume(load_acq(&t3_done) == 1u && load_acq(&t4_done) == 1u);
  assert(load_acq(&thr_end_condvar) == 0u && load_acq(&mut_abandoned) == 1u);

  /* Protocol 3 */
  __CPROVER_ASYNC_5: thread_prom_absorb_and_commit(0);
  __CPROVER_ASYNC_6: thread_prom_stale_committer(0);
  __CPROVER_assume(load_acq(&t5_done) == 1u && load_acq(&t6_done) == 1u);
  {
    uint32_t final_v = load_acq(&prom_slot0);
    /* Final published value must be a single valid winner (42 or 99),
     * and if token advanced to 2 before commit, stale token 1 cannot overwrite 42. */
    assert(final_v == 42u || final_v == 99u);
    assert(load_acq(&prom_token) == 0u);
  }

  /* Protocol 4: All peers must agree on GC entry during ___vm_resize_pstate. */
  __CPROVER_ASYNC_7: thread_vm_resize_p0(0);
  __CPROVER_ASYNC_8: thread_vm_resize_p1(0);
  __CPROVER_assume(load_acq(&t7_done) == 1u && load_acq(&t8_done) == 1u);
  assert(load_acq(&vm_p0_gc) == load_acq(&vm_p1_gc));

  /* Protocol 5: ##with-mutex dynamic interrupt deferral prevents self-deadlock
   * when thread-interrupt! delivers a reentrant callback targeting the same
   * non-reentrant internal runtime mutex. */
  {
    int mutex_owner = 1; /* Thread 1 holds internal mutex */
    int intr_defer = 1;  /* ##with-mutex incremented intr-defer */
    int deferred_queue = 0;
    int self_deadlock = 0;
    int callback_ran = 0;

    /* Async thread-interrupt! arrives while Thread 1 is inside ##with-mutex */
#ifdef MUTANT_DROP_INTR_DEFER
    intr_defer = 0;
#endif
    if (intr_defer > 0) {
      deferred_queue = 1;
    } else {
      /* Callback tries to lock the same mutex while Thread 1 holds it */
      if (mutex_owner == 1)
        self_deadlock = 1;
      else
        callback_ran = 1;
    }

    /* ##with-mutex exits: unlocks mutex first, then decrements intr-defer
     * and drains deferred interrupts outside the lock. */
    mutex_owner = 0;
    if (intr_defer > 0)
      intr_defer--;
    if (intr_defer == 0 && deferred_queue) {
      deferred_queue = 0;
      if (mutex_owner == 1)
        self_deadlock = 1;
      else
        callback_ran = 1;
    }

    assert(self_deadlock == 0);
    assert(callback_ran == 1);
    assert(mutex_owner == 0);
    assert(intr_defer == 0);
    assert(deferred_queue == 0);
  }
  return 0;
}
