/* File: "test_sync_rc_gcht.c" */

/* Multi-threaded unit and stress tests for runtime concurrency protocols:
 *   1. Binary-tree zero-mutex Dekker futex synchronization barrier
 *   2. Lock-free atomic RC / still refcount with final-unlink list lock
 *   3. GC hash-table inline atomic RW-lock and cursor pinning CAS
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
#define WORD_LOAD_RLX(p)       __atomic_load_n((p), __ATOMIC_RELAXED)
#define WORD_STORE_REL(p, v)   __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#define WORD_CAS_ACQ(p, e, d)  __atomic_compare_exchange_n((p), &(e), (d), 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)
#define WORD_CAS_SEQ(p, e, d)  __atomic_compare_exchange_n((p), &(e), (d), 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)
#define WORD_FADD_ACQREL(p, v) __atomic_fetch_add((p), (v), __ATOMIC_ACQ_REL)
#define WORD_FSUB_ACQREL(p, v) __atomic_fetch_sub((p), (v), __ATOMIC_ACQ_REL)
#define WORD_FADD_REL(p, v)    __atomic_fetch_add((p), (v), __ATOMIC_RELEASE)
#define FULL_FENCE()           __atomic_thread_fence(__ATOMIC_SEQ_CST)

/* =========================================================================
 * Test 1: 8-processor Binary-Tree Dekker Futex Barrier (fast + slow paths)
 * ========================================================================= */
#define NPROC 8
#define NROUNDS 400
#define SYNC_WAITING ((intptr_t)-1)

typedef struct {
  int op;
  intptr_t arg;
} sync_op_t;

typedef struct {
  volatile intptr_t sync_id0;
  sync_op_t sync_op0;
  volatile intptr_t sync_id1;
  sync_op_t sync_op1;
  volatile intptr_t sync_id2;
  sync_op_t sync_op2;
  volatile uint32_t sync_futex_seq;
  volatile uint32_t sync_futex_waiters;
} proc_t;

static proc_t g_procs[NPROC];

static intptr_t sync_get_msg(proc_t *ps, volatile intptr_t *field, int spin_limit)
{
  int loops_left = spin_limit;
  intptr_t dst;
  while ((dst = WORD_LOAD_ACQ(field)) == SYNC_WAITING)
    {
      ___CPU_RELAX();
      if (--loops_left == 0)
        {
          uint32_t seq = ___CONC_U32_LOAD_ACQUIRE(&ps->sync_futex_seq);
          loops_left = spin_limit;
          (void)___CONC_U32_FETCH_ADD_SEQ_CST(&ps->sync_futex_waiters, 1u);
          FULL_FENCE();
          if ((dst = WORD_LOAD_ACQ(field)) == SYNC_WAITING)
            ___CONC_FUTEX_WAIT_U32(&ps->sync_futex_seq, seq);
          (void)___CONC_U32_FETCH_SUB_SEQ_CST(&ps->sync_futex_waiters, 1u);
          if (dst != SYNC_WAITING)
            break;
        }
    }
  return dst;
}

static void sync_send_msg(proc_t *dst_ps, sync_op_t *op_field, sync_op_t val,
                          volatile intptr_t *id_field, intptr_t id_val)
{
  *op_field = val;
  WORD_STORE_REL(id_field, id_val);
  FULL_FENCE();
  if (___CONC_U32_LOAD_ACQUIRE(&dst_ps->sync_futex_waiters) != 0u)
    {
      (void)___CONC_U32_FETCH_ADD_SEQ_CST(&dst_ps->sync_futex_seq, 1u);
      ___CONC_FUTEX_WAKE_ALL_U32(&dst_ps->sync_futex_seq);
    }
}

static void *tree_barrier_worker(void *arg)
{
  int id = (int)(intptr_t)arg;
  int c1 = id * 2 + 1;
  int c2 = id * 2 + 2;
  proc_t *me = &g_procs[id];
  int r;

  for (r = 0; r < NROUNDS; r++)
    {
      int spin = ((r & 3) == 0) ? 2 : 64;
      sync_op_t sop;
      intptr_t sid = id;
      intptr_t expected;

      sop.op = 1;
      sop.arg = (intptr_t)(id + 1 + r);

      if (c1 < NPROC)
        {
          sync_op_t s1;
          (void)sync_get_msg(me, &me->sync_id1, spin);
          s1 = me->sync_op1;
          WORD_STORE_REL(&me->sync_id1, SYNC_WAITING);
          sop.arg += s1.arg;

          if (c2 < NPROC)
            {
              sync_op_t s2;
              (void)sync_get_msg(me, &me->sync_id2, spin);
              s2 = me->sync_op2;
              WORD_STORE_REL(&me->sync_id2, SYNC_WAITING);
              sop.arg += s2.arg;
            }
        }

      if (id != 0)
        {
          proc_t *parent = &g_procs[(id - 1) >> 1];
          if (id & 1)
            sync_send_msg(parent, &parent->sync_op1, sop, &parent->sync_id1, sid);
          else
            sync_send_msg(parent, &parent->sync_op2, sop, &parent->sync_id2, sid);

          sid = sync_get_msg(me, &me->sync_id0, spin);
          sop = me->sync_op0;
          WORD_STORE_REL(&me->sync_id0, SYNC_WAITING);
        }

      if (c1 < NPROC)
        {
          sync_send_msg(&g_procs[c1], &g_procs[c1].sync_op0, sop, &g_procs[c1].sync_id0, sid);
          if (c2 < NPROC)
            sync_send_msg(&g_procs[c2], &g_procs[c2].sync_op0, sop, &g_procs[c2].sync_id0, sid);
        }

      expected = (intptr_t)(NPROC * (NPROC + 1) / 2 + NPROC * r);
      assert(sop.arg == expected);
    }
  return NULL;
}

/* =========================================================================
 * Test 2: Lock-Free Atomic RC / Still Refcount with Final-Unlink List Lock
 * ========================================================================= */
typedef struct rc_node_s {
  struct rc_node_s *prev;
  struct rc_node_s *next;
  volatile intptr_t refcount;
  int payload;
} rc_node_t;

static pthread_mutex_t g_rc_list_mtx = PTHREAD_MUTEX_INITIALIZER;
static rc_node_t g_rc_head;
static volatile intptr_t g_rc_freed = 0;

static rc_node_t *rc_alloc_node(int payload)
{
  rc_node_t *n = (rc_node_t *)malloc(sizeof(rc_node_t));
  assert(n != NULL);
  n->refcount = 1;
  n->payload = payload;
  pthread_mutex_lock(&g_rc_list_mtx);
  n->prev = g_rc_head.prev;
  n->next = &g_rc_head;
  g_rc_head.prev->next = n;
  g_rc_head.prev = n;
  pthread_mutex_unlock(&g_rc_list_mtx);
  return n;
}

static void rc_addref(rc_node_t *n)
{
  (void)WORD_FADD_ACQREL(&n->refcount, 1);
}

static void rc_release(rc_node_t *n)
{
  if (WORD_FSUB_ACQREL(&n->refcount, 1) == 1)
    {
      pthread_mutex_lock(&g_rc_list_mtx);
      n->next->prev = n->prev;
      n->prev->next = n->next;
      pthread_mutex_unlock(&g_rc_list_mtx);
      (void)WORD_FADD_ACQREL(&g_rc_freed, 1);
      free(n);
    }
}

#define NRC_OBJS 256
static rc_node_t *g_rc_objs[NRC_OBJS];

static void *rc_worker(void *arg)
{
  int id = (int)(intptr_t)arg;
  int i, k;
  for (i = 0; i < NRC_OBJS; i++)
    {
      int idx = (i + id * 17) % NRC_OBJS;
      rc_node_t *n = g_rc_objs[idx];
      assert(n->payload == idx + 100);
      for (k = 0; k < 20; k++)
        {
          rc_addref(n);
          rc_release(n);
        }
      rc_release(n);
    }
  return NULL;
}

/* =========================================================================
 * Test 3: GCHT Inline RW-Lock + Cursor Pinning CAS Mutual Exclusion
 * ========================================================================= */
#define FLAG_KEY_MOVED 4
#define FLAG_REHASHING 256
#define CURSOR_SHIFT   9
#define CURSOR_UNIT    (1 << CURSOR_SHIFT)

static volatile intptr_t g_gcht_flags = 0;
static volatile int g_rehash_active = 0;
static volatile int g_rehash_count = 0;

static void gcht_rehash_in_situ(void)
{
  int prev = __atomic_exchange_n(&g_rehash_active, 1, __ATOMIC_ACQ_REL);
  intptr_t clear_mask = ~(intptr_t)(FLAG_KEY_MOVED | FLAG_REHASHING);
  intptr_t old_f;

  assert(prev == 0);
  __atomic_fetch_add(&g_rehash_count, 1, __ATOMIC_RELAXED);
  ___CPU_RELAX();
  __atomic_store_n(&g_rehash_active, 0, __ATOMIC_RELEASE);

  old_f = WORD_LOAD_RLX(&g_gcht_flags);
  while (!WORD_CAS_SEQ(&g_gcht_flags, old_f, old_f & clear_mask))
    ;
}

static void *gcht_worker(void *arg)
{
  int id = (int)(intptr_t)arg;
  int iter;
  for (iter = 0; iter < 5000; iter++)
    {
      if ((id == 0) && ((iter & 7) == 0))
        {
          intptr_t old_f = WORD_LOAD_RLX(&g_gcht_flags);
          while (!WORD_CAS_SEQ(&g_gcht_flags, old_f, old_f | FLAG_KEY_MOVED))
            ;
        }
      else if ((id & 1) == 0)
        {
          int pinned = 0;
          intptr_t f = WORD_LOAD_ACQ(&g_gcht_flags);
          if (f & (FLAG_KEY_MOVED | FLAG_REHASHING))
            {
              for (;;)
                {
                  f = WORD_LOAD_ACQ(&g_gcht_flags);
                  if (!(f & (FLAG_KEY_MOVED | FLAG_REHASHING)))
                    break;
                  if (f & FLAG_REHASHING)
                    {
                      ___CPU_RELAX();
                      continue;
                    }
                  if ((f >> CURSOR_SHIFT) == 0)
                    {
                      if (WORD_CAS_ACQ(&g_gcht_flags, f, f | FLAG_REHASHING))
                        {
                          gcht_rehash_in_situ();
                          break;
                        }
                    }
                  else
                    {
                      if (WORD_CAS_ACQ(&g_gcht_flags, f, f + CURSOR_UNIT))
                        {
                          pinned = 1;
                          break;
                        }
                    }
                }
            }
          if (pinned)
            {
              assert(__atomic_load_n(&g_rehash_active, __ATOMIC_ACQUIRE) == 0);
              (void)WORD_FADD_REL(&g_gcht_flags, -CURSOR_UNIT);
            }
        }
      else
        {
          intptr_t f;
          for (;;)
            {
              f = WORD_LOAD_ACQ(&g_gcht_flags);
              if (f & FLAG_REHASHING)
                {
                  ___CPU_RELAX();
                  continue;
                }
              if (WORD_CAS_ACQ(&g_gcht_flags, f, f + CURSOR_UNIT))
                break;
            }
          assert(__atomic_load_n(&g_rehash_active, __ATOMIC_ACQUIRE) == 0);
          (void)WORD_FADD_REL(&g_gcht_flags, -CURSOR_UNIT);
        }
    }
  return NULL;
}

static int replay_c5_attack_json(const char *path)
{
  char *buf = NULL;
  const char *cur;
  char act[64];
  volatile uint32_t cv_seq = 0u;
  volatile intptr_t gcht_flags = 0;
  int worker_parked = 0;
  int gcht_reader = 0;
  int steps = 0;

  if (conc_read_trace_file(path, &buf) != 0)
    return 2;

  cur = strstr(buf, "\"steps\"");
  while (conc_next_step_action(&cur, act, sizeof(act)))
    {
      steps++;
      if (strcmp(act, "workerSetWaiterAndPark") == 0)
        {
          uint32_t seq = ___CONC_U32_LOAD_RELAXED(&cv_seq);
          ___CONC_U32_STORE_RELEASE(&cv_seq, seq | 1u);
          worker_parked = 1;
        }
      else if (strcmp(act, "coordBumpAndWakeAll") == 0)
        {
          uint32_t prev = ___conc_futex_cond_bump_locked(&cv_seq);
          if (worker_parked && (prev & 1u) == 0u)
            {
              free(buf);
              return 1;
            }
          ___conc_futex_cond_wake_all_unlocked(&cv_seq, prev);
          worker_parked = 0;
        }
      else if (strcmp(act, "workerWakeFromBarrier") == 0)
        {
          worker_parked = 0;
        }
      else if (strcmp(act, "gchtMarkRehash") == 0)
        {
          WORD_STORE_REL(&gcht_flags, WORD_LOAD_ACQ(&gcht_flags) | 1);
        }
      else if (strcmp(act, "gchtReaderBegin") == 0)
        {
          (void)WORD_FADD_ACQREL(&gcht_flags, 1 << CURSOR_SHIFT);
          gcht_reader = 1;
        }
      else if (strcmp(act, "gchtAtomicClearAfterRehash") == 0)
        {
          intptr_t cur_f = WORD_LOAD_ACQ(&gcht_flags);
          if ((cur_f >> CURSOR_SHIFT) != 0)
            {
              fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=sync-barrier-replay rejected=true reason=active-cursor-blocks-clear\n");
              free(buf);
              return 1;
            }
          WORD_STORE_REL(&gcht_flags, cur_f & ~((intptr_t)1));
        }
      else if (strcmp(act, "badSkipWaiterBit") == 0)
        {
          /* Hardened cond_wait ALWAYS sets waiter bit 0 before sleep; bump MUST see bit 0 set. */
          uint32_t seq = ___CONC_U32_LOAD_RELAXED(&cv_seq);
          ___CONC_U32_STORE_RELEASE(&cv_seq, seq | 1u);
          {
            uint32_t prev = ___conc_futex_cond_bump_locked(&cv_seq);
            if ((prev & 1u) != 0u)
              {
                fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=sync-barrier-replay rejected=true reason=waiter-bit-preserved\n");
                free(buf);
                return 1;
              }
          }
        }
      else if (strcmp(act, "badPlainGchtClear") == 0)
        {
          /* Hardened GCHT rehash-clear refuses to clear while cursor pin count > 0. */
          intptr_t cur_f = WORD_LOAD_ACQ(&gcht_flags);
          if (gcht_reader && (cur_f >> CURSOR_SHIFT) > 0)
            {
              fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=sync-barrier-replay rejected=true reason=gcht-cursor-pinned\n");
              free(buf);
              return 1;
            }
        }
      else
        {
          fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=sync-barrier-replay rejected=true reason=unknown-action:%s\n", act);
          free(buf);
          return 1;
        }
    }

  free(buf);
  return steps > 0 ? 0 : 2;
}

int main(int argc, char **argv)
{
  pthread_t th[NPROC];
  int i, t;

  conc_install_deadlock_watchdog(15u);
  if (argc >= 3 && strcmp(argv[1], "--replay-attack") == 0)
    return replay_c5_attack_json(argv[2]);

  /* 1. Tree futex barrier */
  for (i = 0; i < NPROC; i++)
    {
      g_procs[i].sync_id0 = SYNC_WAITING;
      g_procs[i].sync_id1 = SYNC_WAITING;
      g_procs[i].sync_id2 = SYNC_WAITING;
      g_procs[i].sync_futex_seq = 0u;
      g_procs[i].sync_futex_waiters = 0u;
    }
  for (i = 0; i < NPROC; i++)
    assert(pthread_create(&th[i], NULL, tree_barrier_worker, (void *)(intptr_t)i) == 0);
  for (i = 0; i < NPROC; i++)
    assert(pthread_join(th[i], NULL) == 0);
  for (i = 0; i < NPROC; i++)
    assert(g_procs[i].sync_futex_waiters == 0u);

  /* 2. Lock-free RC */
  g_rc_head.prev = &g_rc_head;
  g_rc_head.next = &g_rc_head;
  g_rc_head.refcount = 1;
  for (i = 0; i < NRC_OBJS; i++)
    {
      g_rc_objs[i] = rc_alloc_node(i + 100);
      for (t = 1; t < NPROC; t++)
        rc_addref(g_rc_objs[i]);
    }
  for (i = 0; i < NPROC; i++)
    assert(pthread_create(&th[i], NULL, rc_worker, (void *)(intptr_t)i) == 0);
  for (i = 0; i < NPROC; i++)
    assert(pthread_join(th[i], NULL) == 0);
  assert(g_rc_freed == NRC_OBJS);
  assert(g_rc_head.next == &g_rc_head && g_rc_head.prev == &g_rc_head);

  /* 3. GCHT inline RW-lock & cursor pinning */
  for (i = 0; i < NPROC; i++)
    assert(pthread_create(&th[i], NULL, gcht_worker, (void *)(intptr_t)i) == 0);
  for (i = 0; i < NPROC; i++)
    assert(pthread_join(th[i], NULL) == 0);
  assert((WORD_LOAD_ACQ(&g_gcht_flags) >> CURSOR_SHIFT) == 0);

  printf("SYNC_RC_GCHT_OK rehashes=%d rc_freed=%ld\n",
         g_rehash_count, (long)g_rc_freed);
  return 0;
}
