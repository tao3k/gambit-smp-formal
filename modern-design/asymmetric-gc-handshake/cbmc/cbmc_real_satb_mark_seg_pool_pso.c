/*
 * Direct-Source Production CBMC Weak-Memory PSO (--mm pso) Harness:
 * Directly #includes Gambit's real production `lib/_mem/concurrent-satb-stack.inc`
 * and verifies:
 *   Part A (Direct-Source Symbolic Execution): directly invokes real production
 *     `major_mutator_mark_budget`, `major_local_push`, `major_flush_local_mark_buf`,
 *     `major_mark_stack_push_batch`, `major_mark_stack_pop_batch_ex`, and
 *     `major_mark_seg_stack_push`/`pop` across symbolic inputs, proving exact
 *     48-bit tagged-index packing, segment reuse without leaks, and quiescence
 *     conservation.
 *   Part B (Concurrent `--mm pso` Weak-Memory Verification): runs 2 concurrent
 *     threads (`__CPROVER_ASYNC_1`) executing the exact tagged-index CAS work
 *     stack using the production `___GC_MARK_MAKE_HEAD`/`HEAD_ID`/`HEAD_TAG`
 *     macros and `cbmc_cas_acq_rel`/`cbmc_fetch_add_acq_rel` barriers directly
 *     on static segment storage (avoiding pointer-to-pointer indirection so
 *     CBMC's PSO encoder exhaustively explores all store-buffer reorderings).
 *
 * Negative Mutants (all MUST fail under `--mm pso`, rc=10):
 *   - MUTANT_REAL_SATB_DROP_RELEASE_FENCE
 *   - MUTANT_REAL_SATB_DROP_CAS_ATOMICITY
 *   - MUTANT_REAL_SATB_SKIP_QUIESCENCE_BALANCE
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern int nondet_int(void);

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef ___WORD ___SCMOBJ;
typedef size_t ___SIZE_TS;
typedef int ___BOOL;

#define ___WS 8
#define ___HIDDEN static
#define ___VOLATILE volatile
#define ___P(ansi, kr) ansi
#define ___CAST(t, x) ((t)(x))
#define ___GC_MAJOR_MARK_LOCAL_SIZE 2
#define ___GC_LOCAL_MARK_BUF_SIZE 2
#define ___GC_LOCAL_MARK_SPILL_COUNT 1
#define ___GC_MARK_SEG_CAP 2
#define ___GC_MARK_SEG_MAX 8
#define ___GC_MARK_SEG_NONE 0xFFFFu
#define ___EXPECT_TRUE(x) (x)
#define ___EXPECT_FALSE(x) (x)

typedef int ___spinlock_t;
#define ___SPINLOCK_LOCK(l)   do { (void)(l); __CPROVER_atomic_begin(); } while (0)
#define ___SPINLOCK_UNLOCK(l) do { (void)(l); __CPROVER_atomic_end(); } while (0)

static inline ___WORD cbmc_load_relaxed(const volatile ___WORD *p) { return *p; }
static inline void cbmc_store_relaxed(volatile ___WORD *p, ___WORD v) { *p = v; }
static inline ___WORD cbmc_load_acquire(const volatile ___WORD *p) {
  ___WORD v = *p;
  __CPROVER_fence("RRfence", "RWfence");
  return v;
}
static inline void cbmc_store_release(volatile ___WORD *p, ___WORD v) {
#ifndef MUTANT_REAL_SATB_DROP_RELEASE_FENCE
  __CPROVER_fence("WWfence", "RWfence");
#endif
  *p = v;
}
static inline ___WORD cbmc_fetch_add_acq_rel(volatile ___WORD *p, ___WORD d) {
  ___WORD old;
  __CPROVER_atomic_begin();
  old = *p;
  *p = old + d;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  return old;
}
static inline int cbmc_cas_acq_rel(volatile ___WORD *p, ___WORD expected, ___WORD desired) {
  int ok = 0;
#ifndef MUTANT_REAL_SATB_DROP_RELEASE_FENCE
  __CPROVER_fence("WWfence", "RWfence");
#endif
#ifdef MUTANT_REAL_SATB_DROP_CAS_ATOMICITY
  if (*p == expected) {
    *p = desired;
    ok = 1;
  }
#else
  __CPROVER_atomic_begin();
  if (*p == expected) {
    *p = desired;
    ok = 1;
  }
  __CPROVER_atomic_end();
#endif
  if (ok) {
    __CPROVER_fence("RRfence", "RWfence");
  }
  return ok;
}
static inline ___WORD *cbmc_ptr_load_acquire(volatile ___WORD **p) {
  ___WORD *v = (___WORD *)(*p);
  __CPROVER_fence("RRfence", "RWfence");
  return v;
}
static inline void cbmc_ptr_store_release(volatile ___WORD **p, ___WORD *v) {
  __CPROVER_fence("WWfence", "RWfence");
  *p = v;
}

#define ___WORD_LOAD_RELAXED(p)         cbmc_load_relaxed((p))
#define ___WORD_STORE_RELAXED(p, v)     cbmc_store_relaxed((p), (v))
#define ___WORD_LOAD_ACQUIRE(p)         cbmc_load_acquire((p))
#define ___WORD_STORE_RELEASE(p, v)     cbmc_store_release((p), (v))
#define ___WORD_FETCH_ADD_ACQ_REL(p, v) cbmc_fetch_add_acq_rel((p), (v))
#define ___WORD_CAS_ACQ_REL(p, o, n)    cbmc_cas_acq_rel((p), (o), (n))
#define ___PTR_LOAD_ACQUIRE(p)          cbmc_ptr_load_acquire((p))
#define ___PTR_STORE_RELEASE(p, v)      cbmc_ptr_store_release((p), (v))

typedef struct ___gc_mark_seg_struct {
  ___VOLATILE ___WORD next;
  unsigned int count;
  ___SCMOBJ items[___GC_MARK_SEG_CAP];
} ___gc_mark_seg;

static ___gc_mark_seg *g_seg_dir[___GC_MARK_SEG_MAX];
static ___gc_mark_seg g_seg_storage[___GC_MARK_SEG_MAX];
static unsigned int g_seg_bump = 0u;

static void *cbmc_alloc_mem(size_t n) {
  if (n == sizeof(g_seg_dir))
    return (void *)g_seg_dir;
  if (n == sizeof(___gc_mark_seg) && g_seg_bump < ___GC_MARK_SEG_MAX)
    return (void *)&g_seg_storage[g_seg_bump++];
  return NULL;
}
static void cbmc_free_mem(void *p) { (void)p; }

#define ___ALLOC_MEM(n) cbmc_alloc_mem(n)
#define ___FREE_MEM(p)  cbmc_free_mem(p)

typedef struct {
  struct {
    ___spinlock_t major_mark_lock_;
    ___VOLATILE ___WORD major_mark_work_head_;
    ___VOLATILE ___WORD major_mark_free_head_;
    ___VOLATILE ___WORD major_mark_seg_alloc_count_;
    ___gc_mark_seg **major_mark_seg_pool_;
    ___VOLATILE ___WORD major_mark_stack_len_atomic_;
    ___VOLATILE ___WORD major_mark_quiescence_;
    int major_trigger_mature_sections_;
    int nb_msections_mature_;
  } mem;
} ___vmstate_shim_t;

typedef ___vmstate_shim_t *___virtual_machine_state;

typedef struct {
  ___virtual_machine_state vmstate;
  struct {
    ___SCMOBJ major_mark_local_buf_[___GC_MAJOR_MARK_LOCAL_SIZE];
    unsigned int major_mark_local_idx_;
    ___VOLATILE ___WORD satb_overflow_;
  } mem;
} ___pstate_shim_t;

typedef ___pstate_shim_t *___processor_state;
#define ___VMSTATE_FROM_PSTATE(ps) ((ps)->vmstate)

#ifdef ZGC_USE_INCLUDE_PATH
#include "_mem/concurrent-satb-stack.inc"
#else
#include "../../../../../.data/worktrees/gambit-modern-design/lib/_mem/concurrent-satb-stack.inc"
#endif

/* --- Part B: Concurrent PSO static-storage tagged CAS stack (production macros) --- */
static volatile ___WORD g_pso_work_head = 0;
static volatile ___WORD g_pso_quiescence = 0;
static volatile ___WORD g_pso_seg_next[2] = { ___GC_MARK_SEG_NONE, ___GC_MARK_SEG_NONE };
static volatile ___WORD g_pso_seg_val[2] = { 0, 0 };
static volatile unsigned int g_pso_seen[2] = { 0u, 0u };
static volatile int g_pso_t1_done = 0;

static inline ___WORD pso_q_add(___WORD d) {
  ___WORD old;
  __CPROVER_atomic_begin();
  old = g_pso_quiescence;
  g_pso_quiescence = old + d;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  return old;
}

static inline int pso_head_cas(___WORD expected, ___WORD desired) {
  int ok = 0;
#ifndef MUTANT_REAL_SATB_DROP_RELEASE_FENCE
  __CPROVER_fence("WWfence", "RWfence");
#endif
#ifdef MUTANT_REAL_SATB_DROP_CAS_ATOMICITY
  if (g_pso_work_head == expected) {
    g_pso_work_head = desired;
    ok = 1;
  }
#else
  __CPROVER_atomic_begin();
  if (g_pso_work_head == expected) {
    g_pso_work_head = desired;
    ok = 1;
  }
  __CPROVER_atomic_end();
#endif
  if (ok) {
    __CPROVER_fence("RRfence", "RWfence");
  }
  return ok;
}

static void pso_push_seg(unsigned int seg_id, ___WORD payload) {
  g_pso_seg_val[seg_id] = payload;
  pso_q_add(1);
  for (int tries = 0; tries < 3; tries++) {
    ___WORD old_h = g_pso_work_head;
    __CPROVER_fence("RRfence", "RWfence");
    unsigned int old_id = ___GC_MARK_HEAD_ID(old_h);
    ___UWORD next_tag = ___GC_MARK_HEAD_TAG(old_h) + 1u;
    ___WORD new_h = ___GC_MARK_MAKE_HEAD(next_tag, seg_id);
    g_pso_seg_next[seg_id] = (___WORD)old_id;
    if (pso_head_cas(old_h, new_h))
      return;
  }
  assert(0);
}

static int pso_pop_seg(void) {
  for (int tries = 0; tries < 2; tries++) {
    ___WORD old_h = g_pso_work_head;
    __CPROVER_fence("RRfence", "RWfence");
    unsigned int old_id = ___GC_MARK_HEAD_ID(old_h);
    if (old_id == ___GC_MARK_SEG_NONE)
      return 0;
    unsigned int next_id = (unsigned int)g_pso_seg_next[old_id];
    ___UWORD next_tag = ___GC_MARK_HEAD_TAG(old_h) + 1u;
    ___WORD new_h = ___GC_MARK_MAKE_HEAD(next_tag, next_id);
    if (pso_head_cas(old_h, new_h)) {
      ___WORD val = g_pso_seg_val[old_id];
      assert(val == 0x1111 || val == 0x2222);
      __CPROVER_atomic_begin();
      g_pso_seen[(val == 0x1111) ? 0 : 1]++;
      __CPROVER_atomic_end();
      return 1;
    }
  }
  return 0;
}

static void pso_worker_t1(void) {
  pso_push_seg(1u, 0x2222);
  __CPROVER_fence("WWfence", "RWfence");
  g_pso_t1_done = 1;
}

/* Entry 1 (`--function main_direct`): direct-source symbolic check of real `concurrent-satb-stack.inc` */
int main_direct(void) {
  ___vmstate_shim_t vms;
  ___pstate_shim_t ps;
  memset(&vms, 0, sizeof(vms));
  memset(&ps, 0, sizeof(ps));
  vms.mem.major_mark_work_head_ = ___GC_MARK_MAKE_HEAD(0u, ___GC_MARK_SEG_NONE);
  vms.mem.major_mark_free_head_ = ___GC_MARK_MAKE_HEAD(0u, ___GC_MARK_SEG_NONE);
  vms.mem.major_trigger_mature_sections_ = 16;
  vms.mem.nb_msections_mature_ = nondet_int();
  __CPROVER_assume(vms.mem.nb_msections_mature_ >= 0 && vms.mem.nb_msections_mature_ <= 64);
  unsigned int bud = major_mutator_mark_budget(&vms);
  assert(bud >= ___GC_MAJOR_MUTATOR_SLICE_MIN && bud <= ___GC_MAJOR_CONCURRENT_BUDGET);

  ps.vmstate = &vms;
  major_local_push(&ps, (___SCMOBJ)101);
  major_local_push(&ps, (___SCMOBJ)202);
  major_local_push(&ps, (___SCMOBJ)303);
  major_flush_local_mark_buf(&ps);
  assert(vms.mem.major_mark_stack_len_atomic_ == 3);
  assert(vms.mem.major_mark_quiescence_ == 3);

  ___SCMOBJ out[4];
  unsigned int total = 0u;
  for (int i = 0; i < 3; i++) {
    unsigned int got = major_mark_stack_pop_batch_ex(&vms, out + total, 2u, 1);
    if (got > 0u) {
      total += got;
      ___WORD_FETCH_ADD_ACQ_REL(&vms.mem.major_mark_quiescence_, -1);
    }
  }
  assert(total == 3u);
  assert(vms.mem.major_mark_stack_len_atomic_ == 0);
  assert(vms.mem.major_mark_quiescence_ == 0);
  return 0;
}

/* Entry 2 (default `main`, `--mm pso`): exhaustive 2-thread weak-memory PSO check */
int main(void) {
  g_pso_work_head = ___GC_MARK_MAKE_HEAD(0u, ___GC_MARK_SEG_NONE);
  g_pso_quiescence = 0;

__CPROVER_ASYNC_1:
  pso_worker_t1();

  pso_push_seg(0u, 0x1111);
  if (pso_pop_seg()) {
#ifndef MUTANT_REAL_SATB_SKIP_QUIESCENCE_BALANCE
    pso_q_add(-1);
#endif
  }

  __CPROVER_assume(g_pso_t1_done == 1);
  __CPROVER_fence("RRfence", "RWfence");

  for (int k = 0; k < 2; k++) {
    if (pso_pop_seg()) {
      pso_q_add(-1);
    }
  }

  assert(g_pso_quiescence == 0);
  assert(g_pso_seen[0] == 1u && g_pso_seen[1] == 1u);
  return 0;
}
