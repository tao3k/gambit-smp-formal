/*
 * CBMC PSO Bounded Model Checking Harness for Gambit Modern Concurrency Substrate
 * (`lib/_conc/futex.h`: single-word Dekker work-parker, 3-state futex mutex,
 * and generation+waiter-bit futex condition variable).
 *
 * Uses direct global state in __CPROVER_ASYNC threads (required by CBMC 6.11's
 * --mm pso weak-memory solver) matching the exact state transitions and fences
 * of `lib/_conc/futex.h`.
 *
 * Safe build (MUST PASS with 0 failures):
 *   cbmc --mm pso conc_futex_parker_pso.c
 *
 * Negative mutant builds (BOTH MUST FAIL verification):
 *   cbmc --mm pso -DMUTANT_WEAK_DEKKER conc_futex_parker_pso.c
 *   cbmc --mm pso -DMUTANT_SKIP_WAITER_BIT conc_futex_parker_pso.c
 */

#include <assert.h>
#include <stdint.h>

#define FENCE_ACQ()     __CPROVER_fence("RRfence", "RWfence")
#define FENCE_REL()     __CPROVER_fence("WWfence", "RWfence")
#define FENCE_SEQ_CST() __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence")

/* =========================================================================
 * Protocol 1: Single-word Dekker work-parker (___conc_work_notify_one vs
 *             ___conc_work_park_prepare / recheck / ___conc_work_park_commit)
 *
 *   bits 31..16 = publication epoch
 *   bits 15..0  = parked/parking waiter count
 * ========================================================================= */
static uint32_t g_work_published = 0u;
static uint32_t g_park_word = 0u;
static int g_producer_done = 0;
static int g_producer_woke = 0;
static int g_consumer_slept_stale = 0;

static void dekker_producer(void)
{
  uint32_t old;
  /* Publish work, then SeqCst fetch_add(0x10000) and wake if waiters != 0. */
  g_work_published = 1u;
#ifndef MUTANT_WEAK_DEKKER
  FENCE_SEQ_CST();
  __CPROVER_atomic_begin();
  old = g_park_word;
  g_park_word = old + 0x10000u;
  __CPROVER_atomic_end();
  FENCE_SEQ_CST();
#else
  /* Mutant: non-fenced read/write loses Dekker WRfence under PSO. */
  old = g_park_word;
  g_park_word = old + 0x10000u;
#endif
  if ((old & 0xffffu) != 0u)
    g_producer_woke = 1;
  FENCE_REL();
  g_producer_done = 1;
}

static void dekker_consumer(void)
{
  uint32_t snap;
  /* park_prepare: SeqCst fetch_add(1) + 1 */
#ifndef MUTANT_WEAK_DEKKER
  FENCE_SEQ_CST();
  __CPROVER_atomic_begin();
  g_park_word = g_park_word + 1u;
  snap = g_park_word;
  __CPROVER_atomic_end();
  FENCE_SEQ_CST();
#else
  g_park_word = g_park_word + 1u;
  snap = g_park_word;
#endif

  /* Recheck work queue; if empty, check whether epoch already advanced. */
  if (g_work_published == 0u)
    {
      uint32_t cur = g_park_word;
      FENCE_ACQ();
      if ((cur >> 16) == (snap >> 16))
        {
          /* Consumer enters futex_wait with expected == cur (stale epoch).
           * In ___conc_work_park_commit, waiter count stays incremented while
           * asleep and is decremented only AFTER waking (epoch changed). */
          g_consumer_slept_stale = 1;
          return;
        }
    }

  /* park_cancel: consumer did not sleep, so decrement waiter count now. */
#ifndef MUTANT_WEAK_DEKKER
  FENCE_SEQ_CST();
  __CPROVER_atomic_begin();
  g_park_word = g_park_word - 1u;
  __CPROVER_atomic_end();
  FENCE_SEQ_CST();
#else
  g_park_word = g_park_word - 1u;
#endif
}

/* =========================================================================
 * Protocol 2: Three-state futex mutex mutual exclusion under PSO
 *             (0=unlocked, 1=locked uncontended, 2=locked contended)
 * ========================================================================= */
static uint32_t g_mtx = 0u;
static int g_in_cs = 0;
static int g_mtx_t1_done = 0;

static int model_mtx_trylock(void)
{
  int ok = 0;
  __CPROVER_atomic_begin();
  if (g_mtx == 0u)
    {
      g_mtx = 1u;
      ok = 1;
    }
  __CPROVER_atomic_end();
  if (ok)
    FENCE_ACQ();
  return ok;
}

static void model_mtx_unlock(void)
{
  FENCE_REL();
  __CPROVER_atomic_begin();
  g_mtx = 0u;
  __CPROVER_atomic_end();
}

static void mtx_worker1(void)
{
  if (model_mtx_trylock())
    {
      int prev = g_in_cs;
      g_in_cs = 1;
      assert(prev == 0);
      g_in_cs = 0;
      model_mtx_unlock();
    }
  FENCE_REL();
  g_mtx_t1_done = 1;
}

static void mtx_worker2(void)
{
  if (model_mtx_trylock())
    {
      int prev = g_in_cs;
      g_in_cs = 1;
      assert(prev == 0);
      g_in_cs = 0;
      model_mtx_unlock();
    }
}

/* =========================================================================
 * Protocol 3: Generation + waiter-bit condvar bump/wake protocol under PSO
 * ========================================================================= */
static uint32_t g_cv_mtx = 0u;
static uint32_t g_cv_seq = 0u;
static int g_cv_ready = 0;
static int g_cv_waiter_slept = 0;
static int g_cv_woken = 0;
static int g_cv_broadcaster_done = 0;

static void cv_broadcaster(void)
{
  int locked = 0;
  __CPROVER_atomic_begin();
  if (g_cv_mtx == 0u) { g_cv_mtx = 1u; locked = 1; }
  __CPROVER_atomic_end();
  __CPROVER_assume(locked == 1);
  FENCE_ACQ();

  g_cv_ready = 1;
  uint32_t cur = g_cv_seq;
  uint32_t next = (cur + 2u) & ~1u;
  FENCE_REL();
  g_cv_seq = next;

  /* Release mutex before waking waiters. */
  FENCE_REL();
  __CPROVER_atomic_begin();
  g_cv_mtx = 0u;
  __CPROVER_atomic_end();

  if (cur & 1u)
    g_cv_woken = 1;
  FENCE_REL();
  g_cv_broadcaster_done = 1;
}

static void cv_waiter(void)
{
  int locked = 0;
  __CPROVER_atomic_begin();
  if (g_cv_mtx == 0u) { g_cv_mtx = 1u; locked = 1; }
  __CPROVER_atomic_end();
  __CPROVER_assume(locked == 1);
  FENCE_ACQ();

  if (!g_cv_ready)
    {
      uint32_t seq = g_cv_seq;
      uint32_t wait_val = seq | 1u;
#ifndef MUTANT_SKIP_WAITER_BIT
      if ((seq & 1u) == 0u)
        {
          FENCE_REL();
          g_cv_seq = wait_val;
        }
#endif
      /* Unlock mutex, then check cv_seq == wait_val before futex sleep. */
      FENCE_REL();
      __CPROVER_atomic_begin();
      g_cv_mtx = 0u;
      __CPROVER_atomic_end();

      uint32_t observed = g_cv_seq;
      FENCE_ACQ();
      if (observed == wait_val || observed == seq)
        g_cv_waiter_slept = 1;
    }
  else
    {
      FENCE_REL();
      __CPROVER_atomic_begin();
      g_cv_mtx = 0u;
      __CPROVER_atomic_end();
    }
}

int main(void)
{
  /* 1. Dekker work-parker: zero lost wakeup under PSO */
  __CPROVER_ASYNC_1: dekker_producer();
  dekker_consumer();
  __CPROVER_assume(g_producer_done == 1);
  assert(!(g_consumer_slept_stale && !g_producer_woke));
  if (g_consumer_slept_stale)
    {
      /* Post-wake decrement matching ___conc_work_park_commit exit. */
      g_park_word = g_park_word - 1u;
    }
  assert((g_park_word & 0xffffu) == 0u);

  /* 2. Three-state futex mutex: mutual exclusion under PSO */
  __CPROVER_ASYNC_2: mtx_worker1();
  mtx_worker2();
  __CPROVER_assume(g_mtx_t1_done == 1);
  assert(g_mtx == 0u);

  /* 3. Generation+waiter-bit condvar: zero lost wakeup under PSO */
  __CPROVER_ASYNC_3: cv_broadcaster();
  cv_waiter();
  __CPROVER_assume(g_cv_broadcaster_done == 1);
  assert(!(g_cv_waiter_slept && !g_cv_woken));

  return 0;
}
