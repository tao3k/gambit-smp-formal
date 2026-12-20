/* Direct-source UBSan + TSan replay directly #including production
 * `lib/_mem/concurrent-immix-sweep.inc` (`major_sweep_step`,
 * `major_async_try_finalize_sweep`, `major_sweep_is_complete`).
 *
 * Drives 1,000 concurrent sweep + Dekker-teardown cycles across 4 threads
 * (3 sweepers + 1 finalizer) under Clang ASan+UBSan and Clang TSan, verifying:
 *   - 0 data races under TSan
 *   - 0 double-sweeps (`swept_count == 1` per section per cycle)
 *   - exact live-word accounting and clean teardown (`phase == IDLE`, `active == 0`). */

#include <assert.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define ___P(ansi, kr) ansi
#define ___CAST(t, v) ((t)(v))
#define ___HIDDEN static __attribute__((unused))
#define ___VOLATILE volatile
#define ___SIZE_TS size_t
#define ___MSECTION_SIZE 1024u
#define ___GC_MAJOR_CONCURRENT_BUDGET 16
#define ___GC_MAJOR_IDLE 0
#define ___GC_MAJOR_INITIAL_MARK 1
#define ___GC_MAJOR_CONCURRENT_MARK 2
#define ___GC_MAJOR_REMARK 3
#define ___GC_MAJOR_IM_SYNC1 4
#define ___GC_MAJOR_IM_SYNC2 5
#define ___GC_MAJOR_RM_SYNC1 6
#define ___GC_MAJOR_RM_SYNC2 7
#define ___GC_MAJOR_CONCURRENT_SWEEP 8
#define ___GC_MAJOR_SWEEP_FINALIZE 9
#define ___GC_MODE_FULL_IMMIX 4

#define ___STILL_LINK 0
#define ___STILL_REFCOUNT 1
#define ___STILL_LENGTH 2
#define ___STILL_MARK 3
#define ___STILL_HEADER 4
#define ___STILL_BODY 5
#define ___STILL_MAJOR_MARK_BIT 4
#define ___sFOREIGN 30
#define ___sWEAK 2
#define ___tSUBTYPED 1
#define ___REFERENCE_TO_BODY 0
#define ___TAG(a, t) ((___WORD)(a) | (t))
#define ___HD_SUBTYPE(h) ((int)(h))
#define ___subtype_has_scmobj_ptrs(s) ((s) != 0)

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef uint64_t ___U64;
typedef int ___BOOL;
typedef unsigned char ___U8;

#define ___WORD_LOAD_RELAXED(p)        __atomic_load_n((p), __ATOMIC_RELAXED)
#define ___WORD_LOAD_ACQUIRE(p)        __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___WORD_STORE_RELAXED(p, v)    __atomic_store_n((p), (___WORD)(v), __ATOMIC_RELAXED)
#define ___WORD_STORE_RELEASE(p, v)    __atomic_store_n((p), (___WORD)(v), __ATOMIC_RELEASE)
#define ___WORD_FETCH_ADD_RELEASE(p,v) __atomic_fetch_add((p), (___WORD)(v), __ATOMIC_RELEASE)
#define ___WORD_FETCH_ADD_ACQ_REL(p,v) __atomic_fetch_add((p), (___WORD)(v), __ATOMIC_ACQ_REL)
#define ___U8_LOAD_ACQUIRE(p)          __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___U8_STORE_RELEASE(p, v)      __atomic_store_n((p), (___U8)(v), __ATOMIC_RELEASE)
#define ___SHARED_MEMORY_BARRIER()     __atomic_thread_fence(__ATOMIC_SEQ_CST)
#define ___CPU_RELAX()                 sched_yield()

static inline ___BOOL ___WORD_CAS_ACQ_REL(___VOLATILE ___WORD *p, ___WORD exp, ___WORD des) {
  ___WORD e = exp;
  return __atomic_compare_exchange_n(p, &e, des, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
}
static inline ___WORD ___COMPARE_AND_SWAP_WORD(___VOLATILE ___WORD *p, ___WORD exp, ___WORD des) {
  ___WORD e = exp;
  (void)__atomic_compare_exchange_n(p, &e, des, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
  return e;
}

typedef struct { ___VOLATILE ___WORD raw_; } ___gc_atomic_word_t;
#define ___GC_ATOMIC_LOAD_RELAXED(p)        ___WORD_LOAD_RELAXED(&(p)->raw_)
#define ___GC_ATOMIC_LOAD_ACQUIRE(p)        ___WORD_LOAD_ACQUIRE(&(p)->raw_)
#define ___GC_ATOMIC_STORE_RELAXED(p,v)     ___WORD_STORE_RELAXED(&(p)->raw_, (v))
#define ___GC_ATOMIC_STORE_RELEASE(p,v)     ___WORD_STORE_RELEASE(&(p)->raw_, (v))
#define ___GC_ATOMIC_FETCH_ADD_ACQ_REL(p,v) ___WORD_FETCH_ADD_ACQ_REL(&(p)->raw_, (v))

typedef struct mock_msection {
  struct mock_msection *next;
  struct mock_msection *prev;
  int gc_gen;
  int gc_role;
  ___UWORD major_mark_epoch;
  ___SIZE_TS major_snapshot_words;
  ___SIZE_TS mature_words;
  int major_sweep_state;
  ___VOLATILE ___U8 evac_tracked;
  ___VOLATILE ___U8 hole_hinted;
  ___VOLATILE ___U8 evac_hinted;
  _Atomic int swept_count;
} ___msection;

struct mock_msections {
  ___msection *head;
  ___msection *tail;
  int nb_sections;
};

struct mock_gstate {
  struct { ___SIZE_TS max_heap; } setup_params;
};
static struct mock_gstate g_gstate;
#define ___GSTATE (&g_gstate)

struct mock_ps;
struct mock_vms {
  int processor_count;
  struct mock_ps *procs[4];
  struct {
    ___gc_atomic_word_t major_phase_;
    ___gc_atomic_word_t major_sweep_active_;
    ___gc_atomic_word_t major_still_bloom_ready_;
    ___gc_atomic_word_t evac_tracked_state_;
    ___gc_atomic_word_t major_hs_target_;
    ___VOLATILE ___WORD major_hs_lock_;
    ___VOLATILE ___WORD major_sweep_limit_;
    ___VOLATILE ___WORD major_sweep_cursor_;
    ___VOLATILE ___WORD major_sweep_done_;
    ___VOLATILE ___WORD major_sweep_still_limit_;
    ___VOLATILE ___WORD major_sweep_still_cursor_;
    ___VOLATILE ___WORD major_sweep_still_done_;
    ___VOLATILE ___WORD major_sweep_still_freed_words_;
    ___VOLATILE ___WORD major_sweep_live_words_;
    ___VOLATILE ___WORD major_sweep_queued_reclaim_;
    ___VOLATILE ___WORD major_sweep_dead_secs_;
    ___VOLATILE ___WORD major_sweep_recycled_dead_;
    ___VOLATILE ___WORD minor_young_words_since_major_;
    ___VOLATILE ___WORD major_mark_quiescence_;
    ___VOLATILE ___WORD major_mark_stack_len_atomic_;
    ___VOLATILE ___WORD major_hs_saw_prev_young_;
    ___VOLATILE ___WORD major_hs_rm1_ready_;
    ___msection **major_sweep_secs_;
    ___SIZE_TS major_sweep_cap_;
    struct mock_msections *the_msections_;
    int nb_msections_mature_;
    int nb_msections_survivor_;
    int nb_msections_stacks_;
    int nb_msections_assigned_;
    ___UWORD major_epoch_;
    int major_evac_pending_;
    int major_remark_bounces_;
    unsigned char major_sweep_collapsed_;
    double nb_gcs_;
    ___SIZE_TS occupied_words_mature_movable_;
    ___SIZE_TS occupied_words_still_;
    int evac_tracked_count_;
    ___msection *evac_tracked_secs_[4];
  } mem;
};
typedef struct mock_vms *___virtual_machine_state;

struct mock_ps {
  struct mock_vms *vms;
  int id;
  struct {
    ___WORD still_objs_;
    ___SIZE_TS words_still_objs_;
    ___WORD still_ptr_count_;
    ___WORD still_weak_count_;
    int still_major_bits_clean_;
    int major_mark_local_idx_;
    int satb_active_;
    ___VOLATILE ___WORD satb_idx_;
    ___VOLATILE ___WORD satb_overflow_;
    ___UWORD satb_seen_epoch_;
    ___VOLATILE ___WORD major_hs_ack_;
    int major_hs_need_regs_;
    ___UWORD still_bloom_lo_;
    ___UWORD still_bloom_hi_;
  } mem;
};
typedef struct mock_ps *___processor_state;

#define ___PSDNC ___processor_state ___ps
#define ___PSVNC ___ps
#define ___PSDKR
#define ___PSGET
#define ___PSPNC ___ps
#define ___PSP ___ps,
#define ___VMSTATE_FROM_PSTATE(ps) ((ps)->vms)
#define ___PSTATE_FROM_PROCESSOR_ID(k, vms) ((vms)->procs[(k)])
#define ___PROCESSOR_ID(ps, vms) ((ps)->id)
#define ALLOC_MEM_LOCK() do {} while (0)
#define ALLOC_MEM_UNLOCK() do {} while (0)
#define ___ALLOC_MEM(sz) malloc((sz))
#define ___FREE_MEM(p) free((p))
#define ___GC_SYNC_WB_FLAGS(ps) do { (void)(ps); } while (0)
#define BARRIER() do {} while (0)

static int ___sync_coordinator_id(___virtual_machine_state vms) { (void)vms; return 0; }
static int ___sync_processor_active(___virtual_machine_state vms, int k) { (void)vms; (void)k; return 1; }
static int ___sync_active_count(___virtual_machine_state vms) { return vms->processor_count; }
static int ___sync_active_rank(___virtual_machine_state vms, int id) { (void)vms; return id; }
static void free_mem_aligned_heap(___WORD *p) { (void)p; }
static void ___release_foreign(___WORD x) { (void)x; }
static void gc_record_evac_cand_vmstate(___virtual_machine_state vms, ___msection *s) { (void)vms; (void)s; }
static void major_mark_stack_reset(___virtual_machine_state vms) { (void)vms; }
static void gc_update_major_trigger_vmstate(___virtual_machine_state vms) { (void)vms; }
static void ___gc_poll_async_major_handshake(___processor_state ps, int b) { (void)ps; (void)b; }
static int major_mark_step(___processor_state ps, int b) { (void)ps; (void)b; return 0; }
static int major_mark_step_ex(___processor_state ps, int b, int c) { (void)ps; (void)b; (void)c; return 0; }
static void major_remark_phase_a_parallel(___processor_state ps, int x) { (void)ps; (void)x; }
static void major_remark_phase_b_coord(___processor_state ps) { (void)ps; }
static void major_remark_clear_weak_parallel(___processor_state ps) { (void)ps; }
static void gc_compact_weak_sec_hints_vmstate(___virtual_machine_state vms) { (void)vms; }
static void gc_reset_evac_tracked_vmstate(___virtual_machine_state vms) { (void)vms; }
static void gc_refresh_young_head(___virtual_machine_state vms) { (void)vms; }
static void gc_reset_evac_cand_hints_vmstate(___virtual_machine_state vms) { (void)vms; }
static void major_initial_mark_begin(___virtual_machine_state vms) { (void)vms; }
static void major_initial_mark_clear_parallel(___processor_state ps) { (void)ps; }
static void major_initial_mark_seed_static_dirty_parallel(___processor_state ps) { (void)ps; }
static void major_seed_refcnt_stills_parallel(___processor_state ps) { (void)ps; }
static void major_mark_roots_parallel(___processor_state ps) { (void)ps; }
static void gc_immix_unlink_dead_mature_section(___virtual_machine_state vms, ___msection *s) { (void)vms; (void)s; }
static void gc_unlink_mature_section_to_free_tail(___virtual_machine_state vms, ___msection *s) { (void)vms; (void)s; }

static _Atomic int g_double_sweeps = 0;
static void major_sweep_nm(___virtual_machine_state vms, ___msection *s, ___BOOL conc) {
  (void)vms; (void)conc;
  int prev = atomic_fetch_add_explicit(&s->swept_count, 1, memory_order_acq_rel);
  if (prev != 0)
    atomic_fetch_add_explicit(&g_double_sweeps, 1, memory_order_relaxed);
  s->major_sweep_state = 2;
  s->gc_role = 1;
}

/* Directly include production `lib/_mem/concurrent-immix-sweep.inc`! */
#include "../../../../../.data/worktrees/gambit-modern-design/lib/_mem/concurrent-immix-sweep.inc"

#define N_SECS 16
#define N_CYCLES 1000
static struct mock_ps g_ps[4];
static struct mock_vms g_vms;
static struct mock_msections g_msecs;
static ___msection g_secs[N_SECS];
static ___msection *g_sweep_arr[N_SECS];
static _Atomic int g_stop = 0;

static void *sweeper_thread(void *arg) {
  int id = *(int *)arg;
  while (!atomic_load_explicit(&g_stop, memory_order_acquire)) {
    if (!major_sweep_step(&g_ps[id], 2))
      sched_yield();
  }
  return NULL;
}

int main(void) {
  int i, k;
  pthread_t th[3];
  int tids[3] = { 1, 2, 3 };

  memset(&g_vms, 0, sizeof(g_vms));
  memset(g_ps, 0, sizeof(g_ps));
  g_vms.processor_count = 4;
  for (k = 0; k < 4; k++) {
    g_vms.procs[k] = &g_ps[k];
    g_ps[k].vms = &g_vms;
    g_ps[k].id = k;
  }
  g_vms.mem.the_msections_ = &g_msecs;
  g_vms.mem.nb_msections_mature_ = N_SECS;
  g_vms.mem.major_sweep_secs_ = g_sweep_arr;
  g_vms.mem.major_sweep_cap_ = N_SECS;

  for (k = 0; k < 3; k++)
    assert(pthread_create(&th[k], NULL, sweeper_thread, &tids[k]) == 0);

  for (i = 0; i < N_CYCLES; i++) {
    for (k = 0; k < N_SECS; k++) {
      g_secs[k].gc_gen = 1;
      g_secs[k].gc_role = 1;
      g_secs[k].major_snapshot_words = 128;
      g_secs[k].major_sweep_state = 0;
      atomic_store_explicit(&g_secs[k].swept_count, 0, memory_order_relaxed);
      g_secs[k].next = (k + 1 < N_SECS) ? &g_secs[k + 1] : NULL;
      g_sweep_arr[k] = &g_secs[k];
    }
    g_msecs.head = &g_secs[0];
    g_msecs.tail = &g_secs[N_SECS - 1];
    g_msecs.nb_sections = N_SECS;

    ___WORD_STORE_RELEASE(&g_vms.mem.major_sweep_cursor_, 0);
    ___WORD_STORE_RELEASE(&g_vms.mem.major_sweep_done_, 0);
    ___WORD_STORE_RELEASE(&g_vms.mem.major_sweep_live_words_, 0);
    ___WORD_STORE_RELEASE(&g_vms.mem.major_sweep_dead_secs_, 0);
    ___WORD_STORE_RELEASE(&g_vms.mem.major_sweep_limit_, N_SECS);
    ___SHARED_MEMORY_BARRIER();
    ___GC_ATOMIC_STORE_RELEASE(&g_vms.mem.major_phase_, ___GC_MAJOR_CONCURRENT_SWEEP);

    while (___GC_ATOMIC_LOAD_ACQUIRE(&g_vms.mem.major_phase_) != ___GC_MAJOR_IDLE) {
      (void)major_sweep_step(&g_ps[0], 2);
      (void)major_async_try_finalize_sweep(&g_ps[0]);
    }
    /* Wait until any worker that saw phase==SWEEP before IDLE exits active counter. */
    while (___GC_ATOMIC_LOAD_ACQUIRE(&g_vms.mem.major_sweep_active_) != 0)
      sched_yield();

    for (k = 0; k < N_SECS; k++)
      assert(atomic_load_explicit(&g_secs[k].swept_count, memory_order_acquire) == 1);
    assert(g_vms.mem.occupied_words_mature_movable_ == N_SECS * 128u);
  }

  atomic_store_explicit(&g_stop, 1, memory_order_release);
  for (k = 0; k < 3; k++)
    pthread_join(th[k], NULL);

  assert(atomic_load(&g_double_sweeps) == 0);
  printf("REAL_CONCURRENT_SWEEP_DIRECT_REPLAY_OK cycles=%d secs=%d double_sweeps=0\n",
         N_CYCLES, N_SECS);
  return 0;
}
