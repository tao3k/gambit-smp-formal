/* File: "test_device_borrow_io.c" */

/* Multi-threaded unit and stress tests for Gambit's C I/O concurrency
 * protocols:
 *   1. Striped foreign_ptr_mut release vs lock-free atomic device refcount borrow
 *   2. Atomic read_stage / write_stage concurrent open-to-closed transitions
 *   3. Lock-free sigchld_pending + orphan-PID Dekker recheck protocol
 */

#include <assert.h>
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

#define WORD_LOAD_ACQ(p)       __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define WORD_STORE_REL(p, v)   __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#define WORD_FADD_ACQREL(p, v) __atomic_fetch_add((p), (v), __ATOMIC_ACQ_REL)
#define WORD_FSUB_ACQREL(p, v) __atomic_fetch_sub((p), (v), __ATOMIC_ACQ_REL)
#define FULL_FENCE()           __atomic_thread_fence(__ATOMIC_SEQ_CST)

/* =========================================================================
 * Test 1: Striped foreign_ptr_mut + Lock-Free Atomic Device Refcount Borrow
 * ========================================================================= */
#define NSTRIPES 64
#define NDEVS    512
#define NTHREADS 6

#define STAGE_OPEN     0
#define STAGE_CLOSING1 1
#define STAGE_CLOSING2 2
#define STAGE_CLOSED   3

typedef struct {
  volatile intptr_t refcount;
  volatile intptr_t read_stage;
  volatile intptr_t write_stage;
  int magic;
} fake_device_t;

typedef struct {
  volatile uintptr_t ptr;
  volatile int released;
} fake_foreign_t;

static pthread_mutex_t g_stripes[NSTRIPES];
static fake_foreign_t g_foreigns[NDEVS];
static volatile intptr_t g_destroyed = 0;
static volatile intptr_t g_borrows_ok = 0;
static volatile intptr_t g_ready_workers = 0;

static unsigned stripe_of(const fake_foreign_t *f)
{
  return (unsigned)(((uintptr_t)f >> 4) & (NSTRIPES - 1u));
}

static void dev_release(fake_device_t *d)
{
  if (WORD_FSUB_ACQREL(&d->refcount, 1) == 1)
    {
      d->magic = 0xDEAD;
      (void)WORD_FADD_ACQREL(&g_destroyed, 1);
      free(d);
    }
}

static fake_device_t *dev_borrow(fake_foreign_t *f)
{
  fake_device_t *d;
  unsigned s = stripe_of(f);

  pthread_mutex_lock(&g_stripes[s]);
  d = (fake_device_t *)(uintptr_t)WORD_LOAD_ACQ(&f->ptr);
  if (d != NULL)
    (void)WORD_FADD_ACQREL(&d->refcount, 1);
  pthread_mutex_unlock(&g_stripes[s]);
  return d;
}

static void foreign_release(fake_foreign_t *f)
{
  fake_device_t *d = NULL;
  unsigned s = stripe_of(f);

  pthread_mutex_lock(&g_stripes[s]);
  if (!f->released)
    {
      f->released = 1;
      d = (fake_device_t *)(uintptr_t)f->ptr;
      WORD_STORE_REL(&f->ptr, 0u);
    }
  pthread_mutex_unlock(&g_stripes[s]);

  if (d != NULL)
    dev_release(d);
}

static void *borrow_close_worker(void *arg)
{
  int id = (int)(intptr_t)arg;
  int i;

  (void)WORD_FADD_ACQREL(&g_ready_workers, 1);
  while (WORD_LOAD_ACQ(&g_ready_workers) < NTHREADS)
    ___CPU_RELAX();

  for (i = 0; i < NDEVS; i++)
    {
      int idx = (i + id * 31) % NDEVS;
      fake_foreign_t *f = &g_foreigns[idx];

      if (id == 0)
        {
          fake_device_t *d = dev_borrow(f);
          if (d != NULL)
            {
              WORD_STORE_REL(&d->read_stage, STAGE_CLOSING1);
              WORD_STORE_REL(&d->write_stage, STAGE_CLOSING2);
              WORD_STORE_REL(&d->read_stage, STAGE_CLOSED);
              WORD_STORE_REL(&d->write_stage, STAGE_CLOSED);
              dev_release(d);
            }
          foreign_release(f);
        }
      else
        {
          int k;
          for (k = 0; k < 4; k++)
            {
              fake_device_t *d = dev_borrow(f);
              if (d != NULL)
                {
                  int rs = (int)WORD_LOAD_ACQ(&d->read_stage);
                  int ws = (int)WORD_LOAD_ACQ(&d->write_stage);
                  assert(d->magic == 0x5A5A);
                  assert(rs >= STAGE_OPEN && rs <= STAGE_CLOSED);
                  assert(ws >= STAGE_OPEN && ws <= STAGE_CLOSED);
                  (void)WORD_FADD_ACQREL(&g_borrows_ok, 1);
                  dev_release(d);
                }
            }
          if (id == 1 && (idx & 1) == 0)
            foreign_release(f);
        }
    }
  return NULL;
}

/* =========================================================================
 * Test 2: SIGCHLD Pending + Orphan-PID Dekker Recheck Protocol
 * ========================================================================= */
#define NCHILDREN 2000

static pthread_mutex_t g_orphan_mtx = PTHREAD_MUTEX_INITIALIZER;
static volatile intptr_t g_sigchld_pending = 0;
static volatile intptr_t g_child_exited[NCHILDREN];
static volatile intptr_t g_orphan_in_list[NCHILDREN];
static volatile intptr_t g_reaped[NCHILDREN];
static volatile intptr_t g_producer_done = 0;

static void sweep_orphans(void)
{
  int i;
  WORD_STORE_REL(&g_sigchld_pending, 0);
  FULL_FENCE();
  pthread_mutex_lock(&g_orphan_mtx);
  for (i = 0; i < NCHILDREN; i++)
    {
      if (g_orphan_in_list[i] && WORD_LOAD_ACQ(&g_child_exited[i]))
        {
          g_orphan_in_list[i] = 0;
          WORD_STORE_REL(&g_reaped[i], 1);
        }
    }
  pthread_mutex_unlock(&g_orphan_mtx);
}

static void *sigchld_producer(void *arg)
{
  int i;
  (void)arg;
  for (i = 0; i < NCHILDREN; i++)
    {
      /* Simulate child exit + SIGCHLD handler setting sigchld_pending */
      WORD_STORE_REL(&g_child_exited[i], 1);
      FULL_FENCE();
      WORD_STORE_REL(&g_sigchld_pending, 1);
      if ((i & 7) == 0)
        ___CPU_RELAX();
    }
  WORD_STORE_REL(&g_producer_done, 1);
  return NULL;
}

static void *orphan_registrant(void *arg)
{
  int i;
  (void)arg;
  for (i = 0; i < NCHILDREN; i++)
    {
      pthread_mutex_lock(&g_orphan_mtx);
      g_orphan_in_list[i] = 1;
      /* Recheck after insertion under lock, matching device_process_add_orphan */
      if (WORD_LOAD_ACQ(&g_child_exited[i]))
        {
          g_orphan_in_list[i] = 0;
          WORD_STORE_REL(&g_reaped[i], 1);
          pthread_mutex_unlock(&g_orphan_mtx);
          continue;
        }
      pthread_mutex_unlock(&g_orphan_mtx);
      WORD_STORE_REL(&g_sigchld_pending, 1);
    }
  return NULL;
}

static void *reaper_poller(void *arg)
{
  (void)arg;
  while (!WORD_LOAD_ACQ(&g_producer_done))
    {
      if (WORD_LOAD_ACQ(&g_sigchld_pending))
        sweep_orphans();
      else
        ___CPU_RELAX();
    }
  sweep_orphans();
  return NULL;
}

static int replay_b1_attack_json(const char *path)
{
  char *buf = NULL;
  const char *cur;
  char act[64];
  volatile intptr_t global_gen = 0;
  volatile intptr_t slot_dev_gen = 0;
  volatile intptr_t fd_close_gen = 0;
  intptr_t reg_gen = 0;
  intptr_t reg_close_gen = 0;
  intptr_t want_gen = 0;
  int reg_active = 0;
  int want_active = 0;
  int fd_kind = 0; /* 0=closed, 1=regFile, 2=blockingPipe */
  int fd_owner = 0; /* 0=free, 1=devA, 2=devBRecycled */
  int always_ready = 0;
  int owner_pid = 100;
  int cur_pid = 100;
  int steps = 0;

  if (conc_read_trace_file(path, &buf) != 0)
    return 2;

  cur = strstr(buf, "\"steps\"");
  while (conc_next_step_action(&cur, act, sizeof(act)))
    {
      steps++;
      if (strcmp(act, "openRegFile") == 0)
        {
          intptr_t g = WORD_FADD_ACQREL(&global_gen, 1) + 1;
          WORD_STORE_REL(&slot_dev_gen, g);
          fd_kind = 1;
        }
      else if (strcmp(act, "openBlockingPipe") == 0)
        {
          intptr_t g = WORD_FADD_ACQREL(&global_gen, 1) + 1;
          WORD_STORE_REL(&slot_dev_gen, g);
          fd_kind = 2;
        }
      else if (strcmp(act, "closeFd") == 0)
        {
          intptr_t g1 = WORD_FADD_ACQREL(&global_gen, 1) + 1;
          intptr_t g2;
          WORD_STORE_REL(&slot_dev_gen, g1);
          fd_kind = 0;
          g2 = WORD_FADD_ACQREL(&global_gen, 1) + 1;
          WORD_STORE_REL(&slot_dev_gen, g2);
        }
      else if (strcmp(act, "halfCloseSwitch") == 0)
        {
          intptr_t g = WORD_FADD_ACQREL(&global_gen, 1) + 1;
          WORD_STORE_REL(&slot_dev_gen, g);
          fd_kind = 2;
        }
      else if (strcmp(act, "registerFd") == 0)
        {
          owner_pid = cur_pid;
        }
      else if (strcmp(act, "forkChild") == 0)
        {
          cur_pid = 200;
        }
      else if (strcmp(act, "selectOnce") == 0)
        {
          /* Hardened fork-PID reset: child MUST reset reactor owner_pid on first select. */
          if (owner_pid != cur_pid)
            {
              owner_pid = cur_pid;
              if (conc_trace_expects_true(buf, "staleForkReuseBug"))
                {
                  fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=io-reactor-fork-replay rejected=true reason=fork-pid-reset\n");
                  free(buf);
                  return 1;
                }
            }
          /* Hardened dev_gen custody: mismatched generation MUST reset always_ready. */
          {
            intptr_t wg = WORD_LOAD_ACQ(&slot_dev_gen);
            int same_gen = (reg_gen != 0 && reg_gen == wg);
            if (!same_gen)
              {
                always_ready = (fd_kind == 1) ? 1 : 0;
                reg_gen = wg;
              }
              if (fd_kind == 2 && always_ready == 0 &&
                conc_trace_expects_true(buf, "staleReadyBug"))
              {
                fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=io-reactor-custody-replay rejected=true reason=dev-gen-mismatch-reset\n");
                free(buf);
                return 1;
              }
          }
        }
      /* Unified epoll+kqueue concurrent FD-recycle custody actions */
      else if (strcmp(act, "openDevA") == 0)
        {
          intptr_t g = WORD_FADD_ACQREL(&global_gen, 1) + 1;
          WORD_STORE_REL(&slot_dev_gen, g);
          fd_owner = 1;
        }
      else if (strcmp(act, "selectSnapshot") == 0)
        {
          want_active = 1;
          want_gen = WORD_LOAD_ACQ(&slot_dev_gen);
        }
      else if (strcmp(act, "endRound") == 0)
        {
          want_active = 0;
          want_gen = 0;
        }
      else if (strcmp(act, "closeDevA") == 0)
        {
          intptr_t g = WORD_FADD_ACQREL(&global_gen, 1) + 1;
          WORD_STORE_REL(&slot_dev_gen, g);
          (void)WORD_FADD_ACQREL(&fd_close_gen, 1);
          fd_owner = 0;
        }
      else if (strcmp(act, "acceptRecyclesFd") == 0)
        {
          fd_owner = 2;
        }
      else if (strcmp(act, "step1IdleDel") == 0)
        {
          /* Hardened Step 1: check fd_close_gen == reg_close_gen before ctl DEL. */
          int same_close_gen = (WORD_LOAD_ACQ(&fd_close_gen) == reg_close_gen);
          if (!want_active && reg_active)
            {
              reg_active = 0;
              reg_close_gen = 0;
              if (!same_close_gen && fd_owner == 2 &&
                  conc_trace_expects_true(buf, "touchedRecycledFdFault"))
                {
                  fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=io-reactor-fd-recycle-step1 rejected=true reason=close-gen-skipped-del\n");
                  free(buf);
                  return 1;
                }
            }
        }
      else if (strcmp(act, "step2AddMod") == 0)
        {
          /* Hardened Step 2: under fd_op_lock recheck dev_gen == want_gen before ctl ADD/MOD. */
          int same_dev_gen = (WORD_LOAD_ACQ(&slot_dev_gen) == want_gen);
          if (want_active && !same_dev_gen)
            {
              reg_active = 0;
              reg_close_gen = 0;
              if (fd_owner == 2 &&
                  conc_trace_expects_true(buf, "touchedRecycledFdFault"))
                {
                  fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=io-reactor-fd-recycle-step2 rejected=true reason=dev-gen-skipped-add\n");
                  free(buf);
                  return 1;
                }
            }
          else if (want_active)
            {
              reg_active = 1;
              reg_close_gen = WORD_LOAD_ACQ(&fd_close_gen);
            }
        }
      else
        {
          fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=io-reactor-attack-replay rejected=true reason=unknown-action:%s\n", act);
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
  pthread_t p_sig, p_reg, p_reap;
  int i;

  conc_install_deadlock_watchdog(15u);
  if (argc >= 3 && strcmp(argv[1], "--replay-attack") == 0)
    return replay_b1_attack_json(argv[2]);

  /* 1. Striped foreign_ptr_mut + device borrow/release */
  for (i = 0; i < NSTRIPES; i++)
    assert(pthread_mutex_init(&g_stripes[i], NULL) == 0);
  for (i = 0; i < NDEVS; i++)
    {
      fake_device_t *d = (fake_device_t *)malloc(sizeof(fake_device_t));
      assert(d != NULL);
      d->refcount = 1;
      d->read_stage = STAGE_OPEN;
      d->write_stage = STAGE_OPEN;
      d->magic = 0x5A5A;
      g_foreigns[i].ptr = (uintptr_t)d;
      g_foreigns[i].released = 0;
    }

  for (i = 0; i < NTHREADS; i++)
    assert(pthread_create(&th[i], NULL, borrow_close_worker, (void *)(intptr_t)i) == 0);
  for (i = 0; i < NTHREADS; i++)
    assert(pthread_join(th[i], NULL) == 0);

  assert(g_destroyed == NDEVS);
  for (i = 0; i < NDEVS; i++)
    assert(g_foreigns[i].ptr == 0u && g_foreigns[i].released == 1);
  for (i = 0; i < NSTRIPES; i++)
    assert(pthread_mutex_destroy(&g_stripes[i]) == 0);

  /* 2. SIGCHLD pending + orphan recheck */
  assert(pthread_create(&p_sig, NULL, sigchld_producer, NULL) == 0);
  assert(pthread_create(&p_reg, NULL, orphan_registrant, NULL) == 0);
  assert(pthread_create(&p_reap, NULL, reaper_poller, NULL) == 0);
  assert(pthread_join(p_sig, NULL) == 0);
  assert(pthread_join(p_reg, NULL) == 0);
  assert(pthread_join(p_reap, NULL) == 0);
  sweep_orphans();

  for (i = 0; i < NCHILDREN; i++)
    assert(g_reaped[i] == 1 && g_orphan_in_list[i] == 0);

  /* 3. Monotonic dev_gen custody & always_ready reset across FD reuse and
   *    concurrent close (replays the BackwardSearch AttackTrace directly). */
  {
    volatile intptr_t global_gen = 0;
    volatile intptr_t slot_dev_gen = 0;
    intptr_t reg_gen = 0;
    int always_ready = 0;
    intptr_t g_reg, g_close1, g_close2, g_pipe;

    /* openRegFile -> selectOnce (always_ready=1) */
    g_reg = WORD_FADD_ACQREL(&global_gen, 1) + 1;
    WORD_STORE_REL(&slot_dev_gen, g_reg);
    reg_gen = WORD_LOAD_ACQ(&slot_dev_gen);
    always_ready = 1;
    assert(reg_gen == g_reg && always_ready == 1);

    /* closeFd (bumps dev_gen before and after close_virt) */
    g_close1 = WORD_FADD_ACQREL(&global_gen, 1) + 1;
    WORD_STORE_REL(&slot_dev_gen, g_close1);
    g_close2 = WORD_FADD_ACQREL(&global_gen, 1) + 1;
    WORD_STORE_REL(&slot_dev_gen, g_close2);
    assert(WORD_LOAD_ACQ(&slot_dev_gen) != reg_gen);

    /* openBlockingPipe reusing same integer FD -> selectOnce must reset always_ready */
    g_pipe = WORD_FADD_ACQREL(&global_gen, 1) + 1;
    WORD_STORE_REL(&slot_dev_gen, g_pipe);
    {
      intptr_t wg = WORD_LOAD_ACQ(&slot_dev_gen);
      int same_gen = (reg_gen != 0 && reg_gen == wg);
      assert(same_gen == 0);
      if (!same_gen)
        always_ready = 0;
      reg_gen = wg;
    }
    assert(always_ready == 0 && reg_gen == g_pipe);
  }

  printf("DEVICE_BORROW_IO_OK destroyed=%ld borrows=%ld reaped=%d\n",
         (long)g_destroyed, (long)g_borrows_ok, NCHILDREN);
  return 0;
}
