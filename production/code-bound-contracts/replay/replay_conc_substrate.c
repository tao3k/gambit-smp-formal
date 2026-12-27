/* File: "test_conc_substrate.c" */

/* Multi-threaded unit and stress tests for Gambit's portable concurrency
 * substrate (lib/conc_primitives.h: bitops, futex mutex, futex condvar,
 * and Dekker work-parker).
 */

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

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
#include "attack_replay_common.h"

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

static int replay_c4_attack_json(const char *path)
{
  char *buf = NULL;
  const char *cur;
  char act[64];
  volatile uint32_t park_word = 0u;
  uint32_t park_snap = 0u;
  int waiter_registered = 0;
  volatile uint32_t mtx = 0u;
  int mtx_waiter = 0;
  int steps = 0;

  if (conc_read_trace_file(path, &buf) != 0)
    return 2;

  cur = strstr(buf, "\"steps\"");
  while (conc_next_step_action(&cur, act, sizeof(act)))
    {
      steps++;
      if (strcmp(act, "parkPrepare") == 0)
        {
          park_snap = ___conc_work_park_prepare(&park_word);
          waiter_registered = 1;
        }
      else if (strcmp(act, "notifyEpochAndWake") == 0)
        {
          (void)___conc_work_notify_one(&park_word);
        }
      else if (strcmp(act, "parkCommitSleep") == 0)
        {
          uint32_t now = ___CONC_U32_LOAD_ACQUIRE(&park_word);
          if (!waiter_registered || (now >> 16) != (park_snap >> 16))
            {
              fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=conc-substrate-replay rejected=true reason=epoch-advanced\n");
              free(buf);
              return 1;
            }
        }
      else if (strcmp(act, "parkWakeAndUnregister") == 0)
        {
          if (waiter_registered)
            {
              ___conc_work_park_cancel(&park_word);
              waiter_registered = 0;
            }
        }
      else if (strcmp(act, "mtxLockAcquire") == 0)
        {
          ___conc_futex_mutex_lock(&mtx);
        }
      else if (strcmp(act, "mtxContendSleep") == 0)
        {
          uint32_t exp = 1u;
          (void)___CONC_U32_CAS_RELAXED(&mtx, &exp, 2u);
          mtx_waiter = 1;
        }
      else if (strcmp(act, "mtxUnlockWake") == 0)
        {
          ___conc_futex_mutex_unlock(&mtx);
          mtx_waiter = 0;
        }
      else if (strcmp(act, "badDropDekkerSeqCst") == 0)
        {
          int woke = ___conc_work_notify_one(&park_word);
          if (waiter_registered && woke == 1)
            {
              fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=conc-substrate-replay rejected=true reason=seqcst-observed-waiter\n");
              free(buf);
              return 1;
            }
        }
      else if (strcmp(act, "badDropContendedWake") == 0)
        {
          uint32_t prev = ___CONC_U32_XCHG_RELEASE(&mtx, 0u);
          if (mtx_waiter && prev == 2u)
            {
              fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=conc-substrate-replay rejected=true reason=contended-unlock-wakes\n");
              free(buf);
              return 1;
            }
        }
      else
        {
          fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=conc-substrate-replay rejected=true reason=unknown-action:%s\n", act);
          free(buf);
          return 1;
        }
    }

  free(buf);
  return steps > 0 ? 0 : 2;
}

int main(int argc, char **argv)
{
  pthread_t th[NTHREADS];
  int ids[NTHREADS];
  int i;

  conc_install_deadlock_watchdog(15u);
  if (argc >= 3 && strcmp(argv[1], "--replay-attack") == 0)
    return replay_c4_attack_json(argv[2]);

  /* 1. 64-bit bit-operation sanity */
  if (___conc_ctz_u64(UINT64_C(1) << 41) != 41u ||
      ___conc_clz_u64(UINT64_C(1) << 41) != 22u)
    {
      fprintf(stderr, "bitop failure\n");
      return 1;
    }

  /* 2. Futex mutex contention */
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

  /* 3. Futex condvar stress */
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

  /* 4. Dekker work-parker stress */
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
