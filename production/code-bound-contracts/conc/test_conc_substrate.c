/* File: "test_conc_substrate.c" */

/* Multi-threaded unit and stress tests for Gambit's portable concurrency
 * substrate (lib/conc_primitives.h: bitops, signal-safe intptr/int atomics,
 * bounded spin-backoff, futex mutex, futex condvar, and Dekker work-parker).
 */

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#if !defined(_WIN32)
#include <unistd.h>
#endif

#define ___VOLATILE volatile
#define ___CAST(t, x) ((t)(x))
#if defined(__aarch64__) || defined(__arm64__)
#  if defined(__APPLE__)
#    define ___CPU_RELAX() __asm__ __volatile__ ("isb" ::: "memory")
#  else
#    define ___CPU_RELAX() __asm__ __volatile__ ("yield" ::: "memory")
#  endif
#elif defined(__x86_64__) || defined(__i386__)
#  define ___CPU_RELAX() __asm__ __volatile__ ("rep;nop")
#else
#  define ___CPU_RELAX() ((void)0)
#endif

#include "conc_primitives.h"

#define NTHREADS 6
#define ITERS 20000

static ___VOLATILE uint32_t g_mtx = 0u;
static uint64_t g_counter = 0u;

static void *mutex_worker(void *arg)
{
  int id = *(int *)arg;
  int i;
  for (i = 0; i < ITERS; i++)
    {
      if ((i + id) % 7 == 0 && ___conc_futex_mutex_trylock(&g_mtx))
        {
          g_counter++;
          ___conc_futex_mutex_unlock(&g_mtx);
        }
      else
        {
          ___conc_futex_mutex_lock(&g_mtx);
          g_counter++;
          ___conc_futex_mutex_unlock(&g_mtx);
        }
    }
  return NULL;
}

static ___VOLATILE uint32_t g_sleep_mtx = 0u;
static ___VOLATILE uint32_t g_sleep_entered = 0u;
static ___VOLATILE uint32_t g_sleep_acquired = 0u;

static void *mutex_contended_sleeper(void *arg)
{
  (void)arg;
  ___CONC_U32_STORE_RELEASE(&g_sleep_entered, 1u);
  ___conc_futex_mutex_lock(&g_sleep_mtx);
  ___CONC_U32_STORE_RELEASE(&g_sleep_acquired, 1u);
  ___conc_futex_mutex_unlock(&g_sleep_mtx);
  return NULL;
}

static ___VOLATILE uint32_t g_cv_mtx = 0u;
static ___VOLATILE uint32_t g_cv_seq = 0u;
static int g_cv_items = 0;
static int g_cv_done = 0;
static int g_cv_consumed = 0;

static void *cv_consumer(void *arg)
{
  (void)arg;
  for (;;)
    {
      ___conc_futex_mutex_lock(&g_cv_mtx);
      while (g_cv_items == 0 && !g_cv_done)
        ___conc_futex_cond_wait(&g_cv_seq, &g_cv_mtx);
      if (g_cv_items > 0)
        {
          g_cv_items--;
          g_cv_consumed++;
          ___conc_futex_mutex_unlock(&g_cv_mtx);
        }
      else
        {
          ___conc_futex_mutex_unlock(&g_cv_mtx);
          break;
        }
    }
  return NULL;
}

static ___VOLATILE uint32_t g_park_word = 0u;
static ___VOLATILE uint32_t g_work_queue = 0u;
static ___VOLATILE uint32_t g_work_done = 0u;
static ___VOLATILE uint32_t g_work_consumed = 0u;

static void *parker_consumer(void *arg)
{
  (void)arg;
  for (;;)
    {
      uint32_t q = ___CONC_U32_LOAD_ACQUIRE(&g_work_queue);
      if (q > 0u)
        {
          if (___CONC_U32_CAS_ACQ(&g_work_queue, &q, q - 1u))
            {
              (void)___CONC_U32_FETCH_ADD_SEQ_CST(&g_work_consumed, 1u);
              continue;
            }
          continue;
        }
      if (___CONC_U32_LOAD_ACQUIRE(&g_work_done) != 0u &&
          ___CONC_U32_LOAD_ACQUIRE(&g_work_queue) == 0u)
        break;

      {
        uint32_t snap = ___conc_work_park_prepare(&g_park_word);
        if (___CONC_U32_LOAD_ACQUIRE(&g_work_queue) != 0u ||
            ___CONC_U32_LOAD_ACQUIRE(&g_work_done) != 0u)
          {
            ___conc_work_park_cancel(&g_park_word);
            continue;
          }
        (void)___conc_work_park_commit(&g_park_word, snap);
      }
    }
  return NULL;
}

int main(void)
{
  pthread_t th[NTHREADS];
  int ids[NTHREADS];
  int i;

#if !defined(_WIN32)
  (void)alarm(15u);
#endif

  /* 1. 64-bit bit-operation & unified intptr/int atomic + backoff sanity */
  if (___conc_ctz_u64(UINT64_C(1) << 41) != 41u ||
      ___conc_clz_u64(UINT64_C(1) << 41) != 22u)
    {
      fprintf(stderr, "bitop failure\n");
      return 1;
    }

  {
    ___CONC_VOLATILE intptr_t w = 7;
    ___CONC_VOLATILE int iv = 3;
    unsigned int spins = 0u;
    if (___conc_intptr_load_acq(&w) != 7 ||
        ___conc_intptr_cas_acq_rel(&w, 7, 11) != 7 ||
        ___conc_intptr_load_acq(&w) != 11)
      {
        fprintf(stderr, "intptr atomic failure\n");
        return 1;
      }
    ___conc_intptr_store_rel(&w, 19);
    ___conc_int_store_rel(&iv, 42);
    ___conc_full_fence();
    if (___conc_intptr_load_acq(&w) != 19 || ___conc_int_load_acq(&iv) != 42)
      {
        fprintf(stderr, "int/intptr store_rel failure\n");
        return 1;
      }
    for (i = 0; i < 70; i++)
      ___conc_spin_backoff(&spins);
    if (spins != 64u)
      {
        fprintf(stderr, "spin backoff saturation failure: %u\n", spins);
        return 1;
      }
  }

  /* 2. Futex mutex contended state transition (0 -> 1 -> 2 -> 0) & real sleep */
  {
    pthread_t sleeper;
    unsigned int spins = 0u;
    ___conc_futex_mutex_lock(&g_sleep_mtx);
    if (___CONC_U32_LOAD_ACQUIRE(&g_sleep_mtx) != 1u)
      {
        fprintf(stderr, "uncontended mutex state != 1\n");
        return 2;
      }
    if (pthread_create(&sleeper, NULL, mutex_contended_sleeper, NULL) != 0)
      return 2;
    while (___CONC_U32_LOAD_ACQUIRE(&g_sleep_entered) == 0u)
      ___conc_spin_backoff(&spins);
    /* Wait until contended waiter transitions futex state to 2 (sleeping). */
    spins = 0u;
    for (i = 0; i < 100000; i++)
      {
        if (___CONC_U32_LOAD_ACQUIRE(&g_sleep_mtx) == 2u)
          break;
        ___conc_spin_backoff(&spins);
      }
    if (___CONC_U32_LOAD_ACQUIRE(&g_sleep_mtx) != 2u ||
        ___CONC_U32_LOAD_ACQUIRE(&g_sleep_acquired) != 0u)
      {
        fprintf(stderr, "contended mutex did not enter state 2 (state=%u acq=%u)\n",
                ___CONC_U32_LOAD_ACQUIRE(&g_sleep_mtx),
                ___CONC_U32_LOAD_ACQUIRE(&g_sleep_acquired));
        ___conc_futex_mutex_unlock(&g_sleep_mtx);
        pthread_join(sleeper, NULL);
        return 2;
      }
    ___conc_futex_mutex_unlock(&g_sleep_mtx);
    pthread_join(sleeper, NULL);
    if (___CONC_U32_LOAD_ACQUIRE(&g_sleep_acquired) != 1u ||
        ___CONC_U32_LOAD_ACQUIRE(&g_sleep_mtx) != 0u)
      {
        fprintf(stderr, "contended mutex wake failure\n");
        return 2;
      }
  }

  /* 3. Futex mutex multi-thread contention */
  for (i = 0; i < NTHREADS; i++)
    {
      ids[i] = i;
      if (pthread_create(&th[i], NULL, mutex_worker, &ids[i]) != 0)
        return 2;
    }
  for (i = 0; i < NTHREADS; i++)
    pthread_join(th[i], NULL);
  if (g_counter != (uint64_t)NTHREADS * (uint64_t)ITERS)
    {
      fprintf(stderr, "mutex count mismatch: %llu\n",
              (unsigned long long)g_counter);
      return 3;
    }

  /* 4. Futex condvar stress */
  for (i = 0; i < 4; i++)
    if (pthread_create(&th[i], NULL, cv_consumer, NULL) != 0)
      return 4;
  for (i = 0; i < 4000; i++)
    {
      uint32_t prev;
      ___conc_futex_mutex_lock(&g_cv_mtx);
      g_cv_items++;
      prev = ___conc_futex_cond_bump_locked(&g_cv_seq);
      ___conc_futex_mutex_unlock(&g_cv_mtx);
      ___conc_futex_cond_wake_all_unlocked(&g_cv_seq, prev);
    }
  {
    uint32_t prev;
    ___conc_futex_mutex_lock(&g_cv_mtx);
    g_cv_done = 1;
    prev = ___conc_futex_cond_bump_locked(&g_cv_seq);
    ___conc_futex_mutex_unlock(&g_cv_mtx);
    ___conc_futex_cond_wake_all_unlocked(&g_cv_seq, prev);
  }
  for (i = 0; i < 4; i++)
    pthread_join(th[i], NULL);
  if (g_cv_consumed != 4000)
    {
      fprintf(stderr, "condvar count mismatch: %d\n", g_cv_consumed);
      return 5;
    }

  /* 5. Dekker work-parker notify return semantics & stress */
  {
    ___CONC_VOLATILE uint32_t pw = 0u;
    uint32_t snap;
    if (___conc_work_notify_one(&pw) != 0)
      {
        fprintf(stderr, "notify_one with 0 waiters must return 0\n");
        return 6;
      }
    snap = ___conc_work_park_prepare(&pw);
    if ((snap & 0xffffu) != 1u || ___conc_work_notify_one(&pw) != 1)
      {
        fprintf(stderr, "notify_one with 1 waiter must return 1\n");
        return 6;
      }
    ___conc_work_park_cancel(&pw);
    if ((___CONC_U32_LOAD_ACQUIRE(&pw) & 0xffffu) != 0u)
      {
        fprintf(stderr, "park_cancel did not restore waiter count\n");
        return 6;
      }
    /* Dekker epoch-advance abort: if notify_one runs between park_prepare
     * and park_commit, park_commit MUST return 1 immediately without sleeping. */
    snap = ___conc_work_park_prepare(&pw);
    if (___conc_work_notify_one(&pw) != 1 ||
        ___conc_work_park_commit(&pw, snap) != 1 ||
        (___CONC_U32_LOAD_ACQUIRE(&pw) & 0xffffu) != 0u)
      {
        fprintf(stderr, "park_commit did not abort immediately on epoch advance\n");
        return 6;
      }
  }

  for (i = 0; i < 4; i++)
    if (pthread_create(&th[i], NULL, parker_consumer, NULL) != 0)
      return 6;
  for (i = 0; i < 5000; i++)
    {
      (void)___CONC_U32_FETCH_ADD_SEQ_CST(&g_work_queue, 1u);
      (void)___conc_work_notify_one(&g_park_word);
    }
  ___CONC_U32_STORE_RELEASE(&g_work_done, 1u);
  (void)___conc_work_notify_all(&g_park_word);
  for (i = 0; i < 4; i++)
    pthread_join(th[i], NULL);
  if (g_work_consumed != 5000u ||
      (___CONC_U32_LOAD_ACQUIRE(&g_park_word) & 0xffffu) != 0u)
    {
      fprintf(stderr, "parker mismatch: consumed=%u word=0x%x\n",
              g_work_consumed, ___CONC_U32_LOAD_ACQUIRE(&g_park_word));
      return 7;
    }

  printf("CONC_SUBSTRATE_OK\n");
  return 0;
}
