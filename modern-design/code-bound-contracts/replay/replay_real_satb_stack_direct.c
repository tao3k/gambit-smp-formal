/*
 * Direct production-source replay for Gambit's lock-free segmented SATB mark
 * stack (`lib/_mem/concurrent-satb-stack.inc`):
 *   - Directly #includes production `lib/_mem/concurrent-satb-stack.inc`
 *   - Drives 4 concurrent worker threads pushing/spilling/flushing/popping
 *     40,000 distinct tagged objects via `major_local_push`,
 *     `major_spill_local_mark_buf`, `major_flush_local_mark_buf`,
 *     `major_mark_stack_pop_batch_ex`, and `major_mark_stack_reset`
 *   - Asserts exact 1-to-1 element conservation (0 lost, 0 duplicated),
 *     exact `major_mark_quiescence_ == 0` & `major_mark_stack_len_atomic_ == 0`,
 *     and 0 races/UB under Clang ASan+UBSan and Clang TSan.
 */
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef ___WORD ___SCMOBJ;
typedef int ___BOOL;
#define ___WS 8
#define ___CAST(t, v) ((t)(v))
#define ___VOLATILE volatile
#define ___HIDDEN static
#define ___P(a, b) a
#define ___EXPECT_TRUE(x) __builtin_expect(!!(x), 1)
#define ___EXPECT_FALSE(x) __builtin_expect(!!(x), 0)
#define ___ALLOC_MEM(n) malloc(n)
#define ___FREE_MEM(p) free(p)

#define ___GC_MARK_SEG_CAP 256u
#define ___GC_MARK_SEG_MAX 1024
#define ___GC_MARK_SEG_NONE 0xFFFFu
#define ___GC_LOCAL_MARK_BUF_SIZE 64u
#define ___GC_LOCAL_MARK_SPILL_COUNT 32u

typedef struct ___gc_mark_seg_struct {
  ___VOLATILE ___WORD next;
  unsigned int count;
  ___SCMOBJ items[___GC_MARK_SEG_CAP];
} ___gc_mark_seg;

static inline ___WORD ___WORD_LOAD_RELAXED(___VOLATILE ___WORD *p) {
  return atomic_load_explicit((_Atomic ___WORD *)p, memory_order_relaxed);
}
static inline ___WORD ___WORD_LOAD_ACQUIRE(___VOLATILE ___WORD *p) {
  return atomic_load_explicit((_Atomic ___WORD *)p, memory_order_acquire);
}
static inline void ___WORD_STORE_RELAXED(___VOLATILE ___WORD *p, ___WORD v) {
  atomic_store_explicit((_Atomic ___WORD *)p, v, memory_order_relaxed);
}
static inline void ___WORD_STORE_RELEASE(___VOLATILE ___WORD *p, ___WORD v) {
  atomic_store_explicit((_Atomic ___WORD *)p, v, memory_order_release);
}
static inline ___WORD ___WORD_FETCH_ADD_ACQ_REL(___VOLATILE ___WORD *p, ___WORD d) {
  return atomic_fetch_add_explicit((_Atomic ___WORD *)p, d, memory_order_acq_rel);
}
static inline int ___WORD_CAS_ACQ_REL(___VOLATILE ___WORD *p, ___WORD expected, ___WORD desired) {
  return atomic_compare_exchange_strong_explicit(
    (_Atomic ___WORD *)p, &expected, desired, memory_order_acq_rel, memory_order_acquire);
}
static inline ___WORD *___PTR_LOAD_ACQUIRE(___VOLATILE ___WORD **p) {
  return (___WORD *)atomic_load_explicit((_Atomic uintptr_t *)p, memory_order_acquire);
}
static inline void ___PTR_STORE_RELEASE(___VOLATILE ___WORD **p, ___WORD *v) {
  atomic_store_explicit((_Atomic uintptr_t *)p, (uintptr_t)v, memory_order_release);
}

#define ___SPINLOCK_LOCK(l) pthread_mutex_lock(&(l))
#define ___SPINLOCK_UNLOCK(l) pthread_mutex_unlock(&(l))

typedef struct vm_state_struct *___virtual_machine_state;
typedef struct pstate_struct *___processor_state;

typedef struct vm_state_struct {
  struct {
    pthread_mutex_t major_mark_lock_;
    int major_trigger_mature_sections_;
    int nb_msections_mature_;
    ___gc_mark_seg **major_mark_seg_pool_;
    ___VOLATILE ___WORD major_mark_work_head_;
    ___VOLATILE ___WORD major_mark_free_head_;
    ___VOLATILE ___WORD major_mark_seg_alloc_count_;
    ___VOLATILE ___WORD major_mark_stack_len_atomic_;
    ___VOLATILE ___WORD major_mark_quiescence_;
  } mem;
} vm_state_t;

typedef struct pstate_struct {
  ___virtual_machine_state vms;
  struct {
    ___VOLATILE ___WORD satb_overflow_;
    unsigned int major_mark_local_idx_;
    ___SCMOBJ major_mark_local_buf_[___GC_LOCAL_MARK_BUF_SIZE];
  } mem;
} pstate_t;

#define ___VMSTATE_FROM_PSTATE(ps) ((ps)->vms)

#include "../../../../../.data/worktrees/gambit-modern-design/lib/_mem/concurrent-satb-stack.inc"

enum { N_THREADS = 4, ITEMS_PER_THREAD = 10000, TOTAL_ITEMS = N_THREADS * ITEMS_PER_THREAD };

static vm_state_t g_vm;
static pstate_t g_ps[N_THREADS];
static _Atomic int g_seen[TOTAL_ITEMS];
static _Atomic int g_producers_done = 0;

static void *worker_fn(void *arg) {
  int tid = (int)(intptr_t)arg;
  ___processor_state ps = &g_ps[tid];
  int base = tid * ITEMS_PER_THREAD;
  ___SCMOBJ batch[64];

  for (int i = 0; i < ITEMS_PER_THREAD; i++) {
    int id = base + i;
    major_local_push(ps, (___SCMOBJ)((id << 2) | 1));
    if ((i & 63) == 63) {
      unsigned int got = major_mark_stack_pop_batch_ex(&g_vm, batch, 64, 0);
      for (unsigned int k = 0; k < got; k++) {
        int val_id = (int)(batch[k] >> 2);
        assert(val_id >= 0 && val_id < TOTAL_ITEMS);
        int prev = atomic_fetch_add_explicit(&g_seen[val_id], 1, memory_order_relaxed);
        assert(prev == 0);
      }
    }
  }
  major_flush_local_mark_buf(ps);
  atomic_fetch_add_explicit(&g_producers_done, 1, memory_order_release);

  while (atomic_load_explicit(&g_producers_done, memory_order_acquire) < N_THREADS ||
         ___WORD_LOAD_ACQUIRE(&g_vm.mem.major_mark_stack_len_atomic_) > 0) {
    unsigned int got = major_mark_stack_pop_batch(&g_vm, batch, 64);
    if (got == 0) {
      sched_yield();
      continue;
    }
    for (unsigned int k = 0; k < got; k++) {
      int val_id = (int)(batch[k] >> 2);
      assert(val_id >= 0 && val_id < TOTAL_ITEMS);
      int prev = atomic_fetch_add_explicit(&g_seen[val_id], 1, memory_order_relaxed);
      assert(prev == 0);
    }
  }
  return NULL;
}

int main(void) {
  memset(&g_vm, 0, sizeof(g_vm));
  pthread_mutex_init(&g_vm.mem.major_mark_lock_, NULL);
  g_vm.mem.major_trigger_mature_sections_ = 16;
  g_vm.mem.nb_msections_mature_ = 24;
  g_vm.mem.major_mark_work_head_ = ___CAST(___WORD, ___GC_MARK_SEG_NONE);
  g_vm.mem.major_mark_free_head_ = ___CAST(___WORD, ___GC_MARK_SEG_NONE);

  /* Verify adaptive budget monotonic scaling */
  assert(major_mutator_mark_budget(&g_vm) == 16384u);
  g_vm.mem.nb_msections_mature_ = 40;
  assert(major_mutator_mark_budget(&g_vm) == 32768u);

  for (int i = 0; i < TOTAL_ITEMS; i++)
    atomic_init(&g_seen[i], 0);
  for (int t = 0; t < N_THREADS; t++) {
    memset(&g_ps[t], 0, sizeof(g_ps[t]));
    g_ps[t].vms = &g_vm;
  }

  pthread_t th[N_THREADS];
  for (int t = 0; t < N_THREADS; t++)
    assert(pthread_create(&th[t], NULL, worker_fn, (void *)(intptr_t)t) == 0);
  for (int t = 0; t < N_THREADS; t++)
    assert(pthread_join(th[t], NULL) == 0);

  for (int i = 0; i < TOTAL_ITEMS; i++)
    assert(atomic_load_explicit(&g_seen[i], memory_order_relaxed) == 1);
  assert(___WORD_LOAD_ACQUIRE(&g_vm.mem.major_mark_stack_len_atomic_) == 0);
  assert(___WORD_LOAD_ACQUIRE(&g_vm.mem.major_mark_quiescence_) == 0);

  major_mark_stack_reset(&g_vm);
  /* Clean up pool segments for ASan/LSan hygiene */
  ___gc_mark_seg **pool = g_vm.mem.major_mark_seg_pool_;
  if (pool != NULL) {
    ___WORD cnt = g_vm.mem.major_mark_seg_alloc_count_;
    for (___WORD i = 0; i < cnt; i++)
      free(pool[i]);
    free(pool);
  }
  pthread_mutex_destroy(&g_vm.mem.major_mark_lock_);
  printf("REAL_SATB_STACK_DIRECT_REPLAY_OK items=%d threads=%d\n", TOTAL_ITEMS, N_THREADS);
  return 0;
}
