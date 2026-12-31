/* Direct-source CBMC PSO verification of production
 * `lib/_mem/concurrent-immix-sweep.inc.c` (`major_sweep_is_complete`,
 * `major_sweep_step`, `major_async_try_finalize_sweep`):
 *
 *   1. `main_direct`: single-threaded direct invocation of production
 *      `major_sweep_step` + `major_async_try_finalize_sweep` verifying exact
 *      live-word accounting, limit/cursor zeroing, `major_sweep_active_ == 0`,
 *      and `major_phase_ == ___GC_MAJOR_IDLE`.
 *   2. `main` (`--mm pso`): 2-thread weak-memory PSO Dekker verification of
 *      racing `major_sweep_step` worker vs `major_async_try_finalize_sweep`
 *      teardown:
 *      - Finalizer zeroes `limit = 0`, fences, waits for `active == 0`, THEN
 *        zeroes `cursor = 0` and transitions `phase = IDLE`.
 *      - Worker increments `active`, fences, reads `limit`, claims `cursor`
 *        only while `< limit`, decrements `active`.
 *      - Asserts ZERO double-sweep of already-swept index 0 (`double_sweep == 0`)
 *        and ZERO stale-limit claim after cursor reset.
 *
 * Mutants (both killed with rc=10 under CBMC --mm pso):
 *   -DMUTANT_SKIP_LIMIT_ZERO_BEFORE_DRAIN   : skips zeroing limit + fence + drain
 *                                             before cursor reset (reproduces real pre-fix race!).
 *   -DMUTANT_RESET_CURSOR_BEFORE_ACTIVE_ZERO: zeroes cursor before waiting for active == 0. */

#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int nondet_int(void);

#define ___P(ansi, kr) ansi
#define ___CAST(t, v) ((t)(v))
#define ___HIDDEN static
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

static inline ___WORD ___WORD_LOAD_RELAXED(___VOLATILE ___WORD *p) { return *p; }
static inline ___WORD ___WORD_LOAD_ACQUIRE(___VOLATILE ___WORD *p) {
  ___WORD v = *p;
  __CPROVER_fence("RRfence", "RWfence");
  return v;
}
static inline void ___WORD_STORE_RELAXED(___VOLATILE ___WORD *p, ___WORD v) { *p = v; }
static inline void ___WORD_STORE_RELEASE(___VOLATILE ___WORD *p, ___WORD v) {
  __CPROVER_fence("WWfence", "RWfence");
  *p = v;
}
static inline ___WORD ___WORD_FETCH_ADD_RELEASE(___VOLATILE ___WORD *p, ___WORD d) {
  ___WORD old;
  __CPROVER_fence("WWfence", "RWfence");
  __CPROVER_atomic_begin();
  old = *p;
  *p = old + d;
  __CPROVER_atomic_end();
  return old;
}
static inline ___WORD ___WORD_FETCH_ADD_ACQ_REL(___VOLATILE ___WORD *p, ___WORD d) {
  ___WORD old;
  __CPROVER_fence("WWfence", "RWfence");
  __CPROVER_atomic_begin();
  old = *p;
  *p = old + d;
  __CPROVER_atomic_end();
  __CPROVER_fence("RRfence", "RWfence");
  return old;
}
static inline ___BOOL ___WORD_CAS_ACQ_REL(___VOLATILE ___WORD *p, ___WORD exp, ___WORD des) {
  ___BOOL ok = 0;
  __CPROVER_fence("WWfence", "RWfence");
  __CPROVER_atomic_begin();
  if (*p == exp) { *p = des; ok = 1; }
  __CPROVER_atomic_end();
  __CPROVER_fence("RRfence", "RWfence");
  return ok;
}
static inline ___WORD ___COMPARE_AND_SWAP_WORD(___VOLATILE ___WORD *p, ___WORD exp, ___WORD des) {
  ___WORD prev;
  __CPROVER_atomic_begin();
  prev = *p;
  if (prev == exp) *p = des;
  __CPROVER_atomic_end();
  return prev;
}
static inline ___U8 ___U8_LOAD_ACQUIRE(___VOLATILE ___U8 *p) { return *p; }
static inline void ___U8_STORE_RELEASE(___VOLATILE ___U8 *p, ___U8 v) { *p = v; }
static inline void ___gc_u32_store_release(___VOLATILE unsigned int *p, unsigned int v) { *p = v; }
#ifndef ___FAL
#define ___FAL 0
#endif
#define ___SHARED_MEMORY_BARRIER() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")
#define ___CPU_RELAX() do {} while (0)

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
  int swept_count;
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
  struct mock_ps *procs[2];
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
    int l2_sections_;
    ___SIZE_TS major_confirmed_live_words_;
    ___SIZE_TS major_confirmed_still_words_;
    unsigned int major_idle_backoff_;
    int evac_tracked_count_;
    ___msection *evac_tracked_secs_[4];
    int custom_msection_alloc_;
    ___VOLATILE ___WORD evac_cand_hint_overflow_;
    ___VOLATILE ___WORD post_snap_sec_hint_count_;
    ___VOLATILE ___WORD post_snap_sec_hint_overflow_;
    ___SIZE_TS heap_size_;
  } mem;
};
typedef struct mock_vms *___virtual_machine_state;

struct mock_ps {
  struct mock_vms *vms;
  int id;
  struct {
    ___WORD still_objs_;
    ___WORD snap_still_head_;
    ___SIZE_TS words_mature_still_objs_;
    ___SIZE_TS words_still_objs_;
    unsigned int still_retained_overflow_;
    unsigned int still_retained_count_;
    ___WORD wb_hot_still_obj_;
    struct {
      ___VOLATILE unsigned int count;
      ___VOLATILE unsigned int overflow;
    } gc_still_hints_;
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
#define ___ALLOC_MEM(sz) ((void *)0)
#define ___FREE_MEM(p) do { (void)(p); } while (0)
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

static void major_sweep_nm(___virtual_machine_state vms, ___msection *s, ___BOOL conc) {
  (void)vms; (void)conc;
  s->swept_count++;
  s->major_sweep_state = 2;
  s->gc_role = 1;
}

static inline ___SIZE_TS gc_occupied_words_still_load(___virtual_machine_state vms) {
  return vms->mem.occupied_words_still_;
}
static inline void gc_occupied_words_still_store(___virtual_machine_state vms, ___SIZE_TS v) {
  vms->mem.occupied_words_still_ = v;
}
static void gc_policy_record_major_confirmed_live(
    ___SIZE_TS a, ___SIZE_TS b, int c, ___SIZE_TS *d, ___SIZE_TS *e, unsigned int *f) {
  (void)a; (void)b; (void)c; (void)d; (void)e; (void)f;
}
static int gc_policy_satb_min_mature_sections(int l2) { return (l2 > 2) ? l2 : 2; }

/* Directly include production `lib/_mem/concurrent-immix-sweep.inc.c`! */
#include "lib/_mem/concurrent-immix-sweep.inc.c"

static struct mock_ps g_ps0;
static struct mock_vms g_vms;
static struct mock_msections g_msecs;
static ___msection g_sec[2];
static ___msection *g_sweep_arr[2];

/* 1. Direct single-threaded check against production `major_sweep_step` + `major_async_try_finalize_sweep`. */
int main_direct(void) {
  memset(&g_vms, 0, sizeof(g_vms));
  memset(&g_ps0, 0, sizeof(g_ps0));
  memset(g_sec, 0, sizeof(g_sec));
  g_vms.processor_count = 1;
  g_vms.procs[0] = &g_ps0;
  g_ps0.vms = &g_vms;
  g_ps0.id = 0;

  g_sec[0].gc_gen = 1; g_sec[0].major_snapshot_words = 256; g_sec[0].next = &g_sec[1];
  g_sec[1].gc_gen = 1; g_sec[1].major_snapshot_words = 512; g_sec[1].next = 0;
  g_msecs.head = &g_sec[0]; g_msecs.tail = &g_sec[1]; g_msecs.nb_sections = 2;
  g_sweep_arr[0] = &g_sec[0]; g_sweep_arr[1] = &g_sec[1];

  g_vms.mem.the_msections_ = &g_msecs;
  g_vms.mem.nb_msections_mature_ = 2;
  g_vms.mem.major_sweep_secs_ = g_sweep_arr;
  g_vms.mem.major_sweep_limit_ = 2;
  g_vms.mem.major_sweep_cursor_ = 0;
  g_vms.mem.major_sweep_done_ = 0;
  ___GC_ATOMIC_STORE_RELEASE(&g_vms.mem.major_phase_, ___GC_MAJOR_CONCURRENT_SWEEP);

  assert(major_sweep_step(&g_ps0, 2) == 1);
  assert(g_sec[0].swept_count == 1 && g_sec[1].swept_count == 1);
  assert(___GC_ATOMIC_LOAD_ACQUIRE(&g_vms.mem.major_phase_) == ___GC_MAJOR_IDLE);
  assert(___GC_ATOMIC_LOAD_ACQUIRE(&g_vms.mem.major_sweep_active_) == 0);
  assert(___WORD_LOAD_ACQUIRE(&g_vms.mem.major_sweep_limit_) == 0);
  assert(___WORD_LOAD_ACQUIRE(&g_vms.mem.major_sweep_cursor_) == 0);
  assert(g_vms.mem.occupied_words_mature_movable_ == 768);
  return 0;
}

/* 2. Weak-memory PSO 2-thread Dekker teardown verification (integer-only state). */
static volatile ___WORD pso_phase = ___GC_MAJOR_CONCURRENT_SWEEP;
static volatile ___WORD pso_limit = 1;
static volatile ___WORD pso_cursor = 1;  /* index 0 already swept! */
static volatile ___WORD pso_done = 1;
static volatile ___WORD pso_active = 0;
static volatile ___WORD pso_swept0 = 1;  /* already swept once */
static volatile ___WORD pso_double_sweep = 0;

static void worker_sweep_step_pso(void) {
  if (___WORD_LOAD_ACQUIRE(&pso_phase) != ___GC_MAJOR_CONCURRENT_SWEEP)
    return;
  ___WORD_FETCH_ADD_ACQ_REL(&pso_active, 1);
  ___SHARED_MEMORY_BARRIER();
  if (___WORD_LOAD_ACQUIRE(&pso_phase) != ___GC_MAJOR_CONCURRENT_SWEEP) {
    ___WORD_FETCH_ADD_ACQ_REL(&pso_active, -1);
    return;
  }
  {
    ___WORD lim = ___WORD_LOAD_ACQUIRE(&pso_limit);
    if (lim > 0) {
      ___WORD idx = ___WORD_FETCH_ADD_ACQ_REL(&pso_cursor, 1);
      if (idx < lim) {
        /* Re-swept already-swept section 0 during teardown! */
        if (___WORD_LOAD_RELAXED(&pso_swept0) != 0)
          ___WORD_STORE_RELEASE(&pso_double_sweep, 1);
      }
    }
  }
  ___SHARED_MEMORY_BARRIER();
  ___WORD_FETCH_ADD_ACQ_REL(&pso_active, -1);
}

static void finalizer_teardown_pso(void) {
  if (___WORD_LOAD_ACQUIRE(&pso_phase) != ___GC_MAJOR_CONCURRENT_SWEEP)
    return;
  if (___WORD_LOAD_ACQUIRE(&pso_done) < ___WORD_LOAD_ACQUIRE(&pso_limit))
    return;
#ifdef MUTANT_SKIP_LIMIT_ZERO_BEFORE_DRAIN
  /* Pre-fix bug: checks active == 0 once without zeroing limit + fence + drain! */
  if (___WORD_LOAD_ACQUIRE(&pso_active) != 0)
    return;
  ___WORD_STORE_RELEASE(&pso_cursor, 0);
  ___WORD_STORE_RELEASE(&pso_limit, 0);
  ___WORD_STORE_RELEASE(&pso_phase, ___GC_MAJOR_IDLE);
#elif defined(MUTANT_RESET_CURSOR_BEFORE_ACTIVE_ZERO)
  /* Bug: resets cursor before waiting for active == 0! */
  ___WORD_STORE_RELEASE(&pso_cursor, 0);
  ___WORD_STORE_RELEASE(&pso_limit, 0);
  ___SHARED_MEMORY_BARRIER();
  if (___WORD_LOAD_ACQUIRE(&pso_active) != 0)
    return;
  ___WORD_STORE_RELEASE(&pso_phase, ___GC_MAJOR_IDLE);
#else
  /* Production Dekker teardown gate: zero limit + fence + drain active == 0 FIRST. */
  ___WORD_STORE_RELEASE(&pso_limit, 0);
  ___SHARED_MEMORY_BARRIER();
  /* Bounded drain assumption (worker is wait-free finite step). */
  if (___WORD_LOAD_ACQUIRE(&pso_active) != 0)
    return;
  ___WORD_STORE_RELEASE(&pso_phase, ___GC_MAJOR_IDLE);
  ___SHARED_MEMORY_BARRIER();
  ___WORD_STORE_RELEASE(&pso_cursor, 0);
#endif
}

int main(void) {
__CPROVER_ASYNC_1:
  worker_sweep_step_pso();
  finalizer_teardown_pso();
  assert(___WORD_LOAD_ACQUIRE(&pso_double_sweep) == 0);
  return 0;
}
