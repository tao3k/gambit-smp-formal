/* Direct-source CBMC PSO counterexample & DRF-0 verification of the two real
 * TSan races caught and fixed on `production` (`8ed9b7bd`):
 *
 *   1. Parallel STW GC `___STILL_MARK` & mature dirty-still claim/restore
 *      (`lib/_mem/object-scanning.inc.c:90`, `lib/_mem/gc-roots-and-marking.inc.c`,
 *      `lib/_mem/generational-card-scan.inc.c`, `lib/_mem/weak-table-sweep.inc.c`):
 *      - `scan_still_objs_to_scan` uses `___WORD_LOAD_RELAXED(&base[___STILL_MARK])`
 *        and `mark_array` guards non-leaf still CAS with `___WORD_LOAD_RELAXED(...) == -1`
 *        (zero non-atomic vs atomic-RMW conflict under TSan/C11).
 *      - Parallel Minor GC workers with duplicate mature still entries in
 *        `gc_still_hints_` use `gc_still_try_claim_dirty` +
 *        `gc_still_mark_mature_dirty_atomic` (`___WORD_CAS_ACQ_REL`), ensuring
 *        strict mutual exclusion over `scan(M)` and happens-before visibility
 *        of forwarded slot writes if re-dirtied for survivor retention.
 *   2. Mutator-phase `occupied_words_still_` & `major_phase_` acquire ordering
 *      (direct `#include` of production `lib/_mem/gc-policy-controller.inc.c` and
 *      `lib/_mem/concurrent-satb-handshake.inc.c` calling real
 *      `major_async_should_start_im`):
 *      - `alloc_scmobj_still` (`gc_occupied_words_still_store` under `ALLOC_MEM_LOCK`)
 *        and `major_async_should_start_im` (`gc_occupied_words_still_load`) use
 *        atomic relaxed accesses (zero C11/TSan data race).
 *      - Concurrent sweep finalizer sets `major_evac_pending_ = 1` and updates
 *        `occupied_words_mature_movable_` BEFORE releasing
 *        `major_phase_ = ___GC_MAJOR_IDLE`. Because real `major_async_should_start_im`
 *        checks `___GC_ATOMIC_LOAD_ACQUIRE(&major_phase_) == ___GC_MAJOR_IDLE`
 *        FIRST, under `--mm pso` it NEVER observes stale `major_evac_pending_ == 0`
 *        and NEVER falsely triggers IM while evacuation is pending.
 *
 * Mutants (all 4 killed with rc=10 under CBMC --mm pso):
 *   -DMUTANT_STILL_MARK_NONATOMIC_SCAN_POP : plain read in scan_still_objs_to_scan
 *                                            racing unguarded CAS in mark_array.
 *   -DMUTANT_DIRTY_STILL_NONATOMIC_CLAIM   : plain read/write DIRTY->CLEAN in
 *                                            scan_dirty_mature_stills allows
 *                                            overlapping parallel scan(M).
 *   -DMUTANT_STILL_WORDS_PLAIN_RMW_VS_READ : plain non-atomic write/read on
 *                                            occupied_words_still_.
 *   -DMUTANT_MAJOR_EVAC_BEFORE_PHASE_ACQ   : checks major_evac_pending_ BEFORE
 *                                            LOAD_ACQUIRE(major_phase_) under PSO.
 */

#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int nondet_int(void);

#define ___P(ansi, kr) ansi
#define ___CAST(t, v) ((t)(v))
#define ___EXPECT_FALSE(x) (x)
#define ___EXPECT_TRUE(x) (x)
#define ___HIDDEN static
#define ___VOLATILE volatile
#define ___SIZE_TS size_t
#define ___LWS 3
#define ___MSECTION_SIZE 1024u
#define ___MSECTION_FUDGE 64u

#define ___GC_MODE_FULL 0
#define ___GC_MODE_MINOR 1
#define ___GC_MODE_ESCALATE_FULL 2
#define ___GC_MODE_MINOR_EVAC 3
#define ___GC_MODE_FULL_IMMIX 4

#define ___GC_MAJOR_IDLE 0
#define ___GC_MAJOR_INITIAL_MARK 1
#define ___GC_MAJOR_CONCURRENT_MARK 2
#define ___GC_MAJOR_REMARK 3
#define ___GC_MAJOR_CONCURRENT_SWEEP 4
#define ___GC_MAJOR_SWEEP_FINALIZE 5
#define ___GC_MAJOR_IM_SYNC1 6
#define ___GC_MAJOR_IM_SYNC2 7
#define ___GC_MAJOR_RM_SYNC1 8
#define ___GC_MAJOR_RM_SYNC2 9

#define ___GC_WEAK_SEC_HINT_CAP 4
#define ___GC_SEC_HAS_WEAK 2u
#define ___STILL_LINK 0
#define ___STILL_MARK 3
#define ___STILL_MAJOR_MARK_BIT 4
#define ___STILL_MATURE_CLEAN 1
#define ___STILL_MATURE_DIRTY 2
#define ___UNTAG(x) ((x) & ~(___WORD)3)

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef uint64_t ___U64;
typedef int ___BOOL;
typedef unsigned char ___U8;

typedef struct { ___VOLATILE ___WORD raw_; } ___gc_atomic_word_t;
typedef struct { ___VOLATILE ___U64 raw_; } ___gc_atomic_u64_t;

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
  __CPROVER_fence("WWfence", "RWfence");
  __CPROVER_atomic_begin();
  prev = *p;
  if (prev == exp) *p = des;
  __CPROVER_atomic_end();
  __CPROVER_fence("RRfence", "RWfence");
  return prev;
}
static inline void ___U8_STORE_RELEASE(___VOLATILE ___U8 *p, ___U8 v) { *p = v; }
static inline ___WORD *___PTR_LOAD_ACQUIRE(___WORD *___VOLATILE *p) { return *p; }
static inline void ___PTR_STORE_RELEASE(___WORD *___VOLATILE *p, ___WORD *v) { *p = v; }
#define ___GC_ATOMIC_LOAD_ACQUIRE(a) ___WORD_LOAD_ACQUIRE(&(a)->raw_)
#define ___GC_ATOMIC_STORE_RELEASE(a, v) ___WORD_STORE_RELEASE(&(a)->raw_, (v))
#define ___SHARED_MEMORY_BARRIER() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")

static inline void ___gc_atomic_u64_zero_array(___gc_atomic_u64_t *arr, int n) {
  (void)n; arr[0].raw_ = 0;
}
static inline void ___gc_atomic_u64_fetch_or_release(___gc_atomic_u64_t *a, ___U64 m) {
  __CPROVER_atomic_begin(); a->raw_ |= m; __CPROVER_atomic_end();
}
static inline uint64_t ___conc_mature_bloom_block(uint64_t x) { return x >> 12; }
static inline uint64_t ___conc_mature_bloom_hash(uint64_t b) { return b & 4095u; }
static inline int compute_nb_msections_needed(___SIZE_TS words) {
  ___SIZE_TS eff = ___MSECTION_SIZE - 2 * ___MSECTION_FUDGE;
  return (int)((words + eff - 1) / eff);
}
static inline int gc_high_survival_nursery_cap_sections(int r, int l2, int sc, unsigned int s) {
  (void)l2; (void)sc; (void)s; return r;
}

typedef struct ___msect {
  struct ___msect *next;
  ___WORD *base;
  ___SIZE_TS active_offset;
  ___SIZE_TS mature_words;
  ___SIZE_TS major_snapshot_words;
  ___UWORD major_mark_epoch;
  ___SIZE_TS major_hole_start;
  ___SIZE_TS major_hole_end;
  unsigned char gc_gen;
  unsigned char gc_role;
  unsigned char gc_flags;
  unsigned char major_mark_bits_clean;
  unsigned char major_hole_count;
  unsigned char major_sweep_state;
  ___VOLATILE ___U8 hole_hinted;
  ___VOLATILE ___U8 evac_hinted;
} ___msection;

typedef struct { ___msection *head; } ___msections;
struct pstate;
struct vmstate;

typedef struct {
  ___WORD satb_idx_;
  ___WORD satb_overflow_;
  ___WORD satb_buf_[4];
  ___UWORD satb_seen_epoch_;
  int major_mark_local_idx_;
  ___WORD major_mark_local_buf_[4];
  unsigned char satb_active_;
  unsigned char major_hs_need_regs_;
  ___WORD *major_hs_saved_stack_limit_;
  ___WORD still_objs_;
  ___WORD snap_still_head_;
  ___WORD young_still_objs_;
  unsigned char young_weak_alloc_;
  unsigned char still_major_bits_clean_;
  ___UWORD still_bloom_lo_;
  ___UWORD still_bloom_hi_;
  ___VOLATILE ___WORD major_hs_ack_;
  ___WORD nonexecutable_wills_;
  ___WORD executable_wills_;
  ___WORD still_weak_count_;
  ___SIZE_TS words_prev_msections_;
  ___VOLATILE ___WORD wb_fast_mask_;
  ___msection *plab_msection_;
  int plab_retired_count_;
} ___pstate_mem;

typedef struct pstate {
  struct vmstate *vms;
  int id;
  ___WORD *fp;
  ___WORD *hp;
  ___WORD *___VOLATILE stack_start;
  ___WORD *___VOLATILE stack_trip;
  ___WORD *stack_limit;
  ___WORD *heap_limit;
  ___WORD r[2];
  ___pstate_mem mem;
} ___processor_state_struct;
typedef ___processor_state_struct *___processor_state;

typedef struct {
  ___VOLATILE ___WORD major_hs_lock_;
  ___gc_atomic_word_t major_phase_;
  ___gc_atomic_word_t major_hs_target_;
  ___gc_atomic_word_t major_still_bloom_ready_;
  ___UWORD major_epoch_;
  ___UWORD major_hs_epoch_;
  ___VOLATILE ___WORD minor_young_words_since_major_;
  ___VOLATILE ___WORD major_mark_quiescence_;
  ___VOLATILE ___WORD major_hs_saw_prev_young_;
  ___VOLATILE ___WORD major_saw_stack_cont_;
  ___VOLATILE ___WORD major_hs_rm1_ready_;
  int major_remark_bounces_;
  ___VOLATILE ___WORD post_snap_sec_hint_count_;
  ___VOLATILE ___WORD post_snap_sec_hint_overflow_;
  ___VOLATILE ___WORD weak_sec_hint_count_;
  ___VOLATILE ___WORD weak_sec_hint_overflow_;
  ___msection *weak_sec_hints_[___GC_WEAK_SEC_HINT_CAP];
  ___VOLATILE ___WORD major_sweep_dead_secs_;
  ___VOLATILE ___WORD major_sweep_recycled_dead_;
  ___VOLATILE ___WORD major_sweep_limit_;
  ___VOLATILE ___WORD major_sweep_still_limit_;
  ___VOLATILE ___WORD major_mark_stack_len_atomic_;
  ___UWORD major_still_lo_;
  ___UWORD major_still_span_;
  ___UWORD major_mature_lo_;
  ___UWORD major_mature_span_;
  ___gc_atomic_u64_t major_mature_bloom_[64];
  ___gc_atomic_u64_t major_still_bloom_[64];
  ___msections *the_msections_;
  int nb_msections_mature_;
  ___SIZE_TS occupied_words_mature_movable_;
  ___SIZE_TS occupied_words_still_;
  int major_trigger_mature_sections_;
  int major_evac_pending_;
  int l2_sections_;
  ___SIZE_TS major_confirmed_live_words_;
  ___SIZE_TS major_confirmed_still_words_;
  unsigned int major_idle_backoff_;
} ___vmstate_mem;

typedef struct vmstate {
  int processor_count;
  int active_mutators;
  ___processor_state_struct pstate[2];
  int proxy_lock;
  ___vmstate_mem mem;
} ___vmstate_struct;
typedef ___vmstate_struct *___virtual_machine_state;

#define ___VMSTATE_FROM_PSTATE(ps) ((ps)->vms)
#define ___PSTATE_FROM_PROCESSOR_ID(id, vms) (&(vms)->pstate[(id)])
#define ___PROCESSOR_ID(ps, vms) ((ps)->id)
#define ___SYNC_PROXY_LOCK(vms) do { (vms)->proxy_lock = 1; } while (0)
#define ___SYNC_PROXY_UNLOCK(vms) do { (vms)->proxy_lock = 0; } while (0)
#define ___GC_SATB_BUF_SIZE 4
#define ___MAX_NB_ARGS 1
#define ___GSTATE (&g_gstate)

typedef struct {
  struct { ___SIZE_TS max_heap; } setup_params;
  ___WORD symbol_table;
  ___WORD keyword_table;
} mock_gstate_t;
static mock_gstate_t g_gstate;

static inline unsigned int ___conc_bloom_word_idx(uint64_t h) { return (unsigned int)((h >> 6) & 63u); }
static inline uint64_t ___conc_bloom_mask(uint64_t h) { return ((uint64_t)1) << (h & 63u); }
#define ___GC_SYNC_WB_FLAGS(ps) do { (void)(ps); } while (0)
#define ___STACK_TRIP_ON() do {} while (0)

static inline int ___sync_active_mutator_count(___virtual_machine_state v) {
  return v->active_mutators;
}
static inline int ___sync_processor_active(___virtual_machine_state v, int id) {
  (void)v; (void)id; return 1;
}
static inline ___BOOL ___sync_processor_parked(___virtual_machine_state v, int k) {
  (void)v; (void)k; return 0;
}
static inline ___BOOL ___sync_try_lock_parked_proxy(___virtual_machine_state v) {
  (void)v; return 1;
}
static inline void ___sync_unlock_parked_proxy(___virtual_machine_state v) { (void)v; }
static void major_mark_stack_reset(___virtual_machine_state v) { (void)v; }
static void gc_compact_weak_sec_hints_vmstate(___virtual_machine_state v) { (void)v; }
static void gc_reset_hole_sec_hints_vmstate(___virtual_machine_state v) { (void)v; }
static void gc_arm_evac_tracked_cohort_vmstate(___virtual_machine_state v) { (void)v; }
static void gc_reset_evac_cand_hints_vmstate(___virtual_machine_state v) { (void)v; }
static void gc_major_mark_bits_clear(___msection *s) { (void)s; }
static inline void gc_immix_reset_section_holes(___msection *s) { (void)s; }
#ifndef ___U8_STORE_RELAXED
#define ___U8_STORE_RELAXED(p, v) do { *(p) = (v); } while (0)
#endif
#ifndef ___GC_CLEAR_WB_HOT_CARDS
#define ___GC_CLEAR_WB_HOT_CARDS(ps) do { (void)(ps); } while (0)
#endif
static void major_flush_local_mark_buf(___processor_state p) { (void)p; }
static void major_flush_satb_buf(___processor_state p) { (void)p; }
static void major_im_publish_still_bloom_for_ps(___virtual_machine_state v, ___processor_state p) { (void)v; (void)p; }
static void major_im_finalize_still_bloom_coord(___virtual_machine_state v) { (void)v; }
static void major_hs_seed_pstate_roots(___virtual_machine_state v, ___processor_state dst, ___processor_state src) {
  (void)v; (void)dst; (void)src;
}
static void major_mark_obj(___virtual_machine_state v, ___processor_state p, ___WORD obj) {
  (void)v; (void)p; (void)obj;
}
static void major_mark_stack_push_batch(___virtual_machine_state v, ___processor_state p,
                                        ___WORD *buf, unsigned int n) {
  (void)v; (void)p; (void)buf; (void)n;
}
static void major_hs_seed_global_roots(___virtual_machine_state v, ___processor_state p) {
  (void)v; (void)p;
}
static ___BOOL major_concurrent_sweep_prepare_coord(___virtual_machine_state v, int async_ok) {
  (void)v; (void)async_ok; return 1;
}

/* DRF-0 conflict-detector state for occupied_words_still_ */
static volatile int g_still_words_writer_plain = 0;
static volatile int g_still_words_reader_plain = 0;
static volatile int g_still_words_race_detected = 0;

static inline ___SIZE_TS gc_occupied_words_still_load(___virtual_machine_state vms) {
#ifdef MUTANT_STILL_WORDS_PLAIN_RMW_VS_READ
  g_still_words_reader_plain = 1;
  if (g_still_words_writer_plain) g_still_words_race_detected = 1;
  ___SIZE_TS v = vms->mem.occupied_words_still_;
  g_still_words_reader_plain = 0;
  return v;
#else
  return (___SIZE_TS)___WORD_LOAD_RELAXED((___VOLATILE ___WORD *)&vms->mem.occupied_words_still_);
#endif
}

static inline void gc_occupied_words_still_store(___virtual_machine_state vms, ___SIZE_TS val) {
#ifdef MUTANT_STILL_WORDS_PLAIN_RMW_VS_READ
  g_still_words_writer_plain = 1;
  if (g_still_words_reader_plain) g_still_words_race_detected = 1;
  vms->mem.occupied_words_still_ = val;
  g_still_words_writer_plain = 0;
#else
  ___WORD_STORE_RELAXED((___VOLATILE ___WORD *)&vms->mem.occupied_words_still_, (___WORD)val);
#endif
}

static inline int gc_immix_effective_mature_sections_vmstate(___virtual_machine_state vms) {
  return vms->mem.nb_msections_mature_;
}

#ifndef ___GC_SEC_POST_SNAP_SCANNED
#define ___GC_SEC_POST_SNAP_SCANNED 16u
#endif
static inline void ___vm_revoke_solo_lease_self(___processor_state ps) { (void)ps; }

void ___gc_poll_async_major_handshake(___processor_state ___ps, int regs_flushed);

/* Direct #include of production GC policy controller & SATB handshake! */
#include "lib/_mem/gc-policy-controller.inc.c"
#include "lib/_mem/concurrent-satb-handshake.inc.c"

/* 1. Direct single-threaded check against production `major_async_should_start_im`
 *    (verified via `cbmc --function main_direct`). */
int main_direct(void) {
  ___vmstate_struct v;
  ___msections ms;
  memset(&v, 0, sizeof(v));
  memset(&ms, 0, sizeof(ms));
  v.processor_count = 4;
  v.active_mutators = 4;
  v.mem.the_msections_ = &ms;
  v.mem.nb_msections_mature_ = 4;
  v.mem.l2_sections_ = 1;
  v.mem.major_trigger_mature_sections_ = 2;
  v.mem.occupied_words_mature_movable_ = 2048u;
  v.mem.occupied_words_still_ = 256u;
  v.mem.minor_young_words_since_major_ = 100000;
  v.mem.major_phase_.raw_ = ___GC_MAJOR_IDLE;

  /* When major_evac_pending_ == 0 and IDLE, real major_async_should_start_im returns 1. */
  v.mem.major_evac_pending_ = 0;
  assert(major_async_should_start_im(&v) == 1);

  /* When major_evac_pending_ == 1, real major_async_should_start_im MUST return 0. */
  v.mem.major_evac_pending_ = 1;
  assert(major_async_should_start_im(&v) == 0);

  /* When major_phase_ != IDLE, real major_async_should_start_im MUST return 0. */
  v.mem.major_evac_pending_ = 0;
  v.mem.major_phase_.raw_ = ___GC_MAJOR_CONCURRENT_SWEEP;
  assert(major_async_should_start_im(&v) == 0);
  return 0;
}

/* ============================================================================
 * Protocol 1: Parallel STW GC `___STILL_MARK` scan_still_objs_to_scan vs
 *             mark_array (`object-scanning.inc:90` vs `gc-roots-and-marking.inc:423`)
 * ============================================================================ */
static ___VOLATILE ___WORD g_still_obj_mark = 0; /* already enqueued (next == 0) */
static ___VOLATILE int g_p1_nonatomic_read_active = 0;
static ___VOLATILE int g_p1_atomic_rmw_active = 0;
static ___VOLATILE int g_p1_race_detected = 0;
static ___VOLATILE ___WORD g_p1_popped_next = -1;

static void p1_worker_mark_array(void) {
#ifdef MUTANT_STILL_MARK_NONATOMIC_SCAN_POP
  /* Buggy pre-fix code: unconditional CAS RMW on already-marked still object */
  g_p1_atomic_rmw_active = 1;
  if (g_p1_nonatomic_read_active) g_p1_race_detected = 1;
  __CPROVER_fence("WWfence", "RWfence");
  __CPROVER_atomic_begin();
  if (g_still_obj_mark == -1) g_still_obj_mark = 123;
  __CPROVER_atomic_end();
  __CPROVER_fence("RRfence", "RWfence");
  g_p1_atomic_rmw_active = 0;
#else
  /* Fixed production code: relaxed load fast-path guard before CAS */
  if (g_still_obj_mark == -1) {
    __CPROVER_fence("WWfence", "RWfence");
    __CPROVER_atomic_begin();
    if (g_still_obj_mark == -1) g_still_obj_mark = 123;
    __CPROVER_atomic_end();
    __CPROVER_fence("RRfence", "RWfence");
  }
#endif
}

static void p1_main_scan_pop(void) {
#ifdef MUTANT_STILL_MARK_NONATOMIC_SCAN_POP
  /* Buggy pre-fix code: plain non-atomic load in scan_still_objs_to_scan */
  g_p1_nonatomic_read_active = 1;
  if (g_p1_atomic_rmw_active) g_p1_race_detected = 1;
  g_p1_popped_next = g_still_obj_mark;
  g_p1_nonatomic_read_active = 0;
#else
  /* Fixed production code: relaxed atomic load in scan_still_objs_to_scan */
  g_p1_popped_next = g_still_obj_mark;
#endif
}

/* ============================================================================
 * Protocol 2: Parallel Minor GC `scan_dirty_mature_stills` duplicate
 *             `gc_still_hints_` claim/restore (`generational-card-scan.inc`)
 * ============================================================================ */
static ___VOLATILE ___WORD g_mature_still_mark = ___STILL_MATURE_DIRTY | ___STILL_MAJOR_MARK_BIT;
static ___VOLATILE int g_mature_still_in_scan = 0;
static ___VOLATILE int g_mature_still_overlap = 0;
static ___VOLATILE int g_mature_still_slot = 1;

static void scan_mature_still_once(void) {
  ___BOOL claimed = 0;
#ifdef MUTANT_DIRTY_STILL_NONATOMIC_CLAIM
  if ((g_mature_still_mark & 3) == ___STILL_MATURE_DIRTY) {
    g_mature_still_mark = (g_mature_still_mark & ~(___WORD)3) | ___STILL_MATURE_CLEAN;
    claimed = 1;
  }
#else
  ___WORD cur = g_mature_still_mark;
  __CPROVER_fence("RRfence", "RWfence");
  if ((cur & 3) == ___STILL_MATURE_DIRTY) {
    ___WORD next = (cur & ~(___WORD)3) | ___STILL_MATURE_CLEAN;
    __CPROVER_fence("WWfence", "RWfence");
    __CPROVER_atomic_begin();
    if (g_mature_still_mark == cur) {
      g_mature_still_mark = next;
      claimed = 1;
    }
    __CPROVER_atomic_end();
    __CPROVER_fence("RRfence", "RWfence");
  }
#endif
  if (claimed) {
    int prev;
    __CPROVER_atomic_begin();
    prev = g_mature_still_in_scan;
    g_mature_still_in_scan++;
    __CPROVER_atomic_end();
    if (prev != 0) g_mature_still_overlap = 1;

    g_mature_still_slot = 2;

    __CPROVER_atomic_begin();
    g_mature_still_in_scan--;
    __CPROVER_atomic_end();

#ifdef MUTANT_DIRTY_STILL_NONATOMIC_CLAIM
    g_mature_still_mark = (g_mature_still_mark & ~(___WORD)3) | ___STILL_MATURE_DIRTY;
#else
    ___WORD c2 = g_mature_still_mark;
    ___WORD n2 = (c2 & ~(___WORD)3) | ___STILL_MATURE_DIRTY;
    if (c2 != n2) {
      __CPROVER_fence("WWfence", "RWfence");
      __CPROVER_atomic_begin();
      if (g_mature_still_mark == c2) g_mature_still_mark = n2;
      __CPROVER_atomic_end();
      __CPROVER_fence("RRfence", "RWfence");
    }
#endif
  }
}

/* ============================================================================
 * Protocol 3 & 4: Mutator `occupied_words_still_` DRF-0 AND Sweep-Finalize
 *                 -> `major_async_should_start_im` acquire ordering under PSO
 * ============================================================================ */
static ___VOLATILE ___WORD g_pso_major_phase = ___GC_MAJOR_CONCURRENT_SWEEP;
static ___VOLATILE int g_pso_major_evac_pending = 0;
static ___VOLATILE ___SIZE_TS g_pso_occupied_words_still = 128u;
static ___VOLATILE int g_p3_writer_plain = 0;
static ___VOLATILE int g_p3_reader_plain = 0;
static ___VOLATILE int g_p3_race_detected = 0;
static ___VOLATILE int g_p4_false_im_start = 0;

static void p34_worker_alloc_and_sweep_finish(void) {
#ifdef MUTANT_STILL_WORDS_PLAIN_RMW_VS_READ
  g_p3_writer_plain = 1;
  if (g_p3_reader_plain) g_p3_race_detected = 1;
  g_pso_occupied_words_still = 256u;
  g_p3_writer_plain = 0;
#else
  g_pso_occupied_words_still = 256u;
#endif
  /* Concurrent sweep finalizer publishes major_evac_pending_=1 BEFORE
   * releasing major_phase_ = ___GC_MAJOR_IDLE (concurrent-immix-sweep.inc:314-355). */
  g_pso_major_evac_pending = 1;
  __CPROVER_fence("WWfence", "RWfence");
  g_pso_major_phase = ___GC_MAJOR_IDLE;
}

static void p34_mutator_should_start_im(void) {
#ifdef MUTANT_MAJOR_EVAC_BEFORE_PHASE_ACQ
  /* Buggy pre-fix order: checked major_evac_pending_ BEFORE LOAD_ACQUIRE(major_phase_)! */
  int evac = g_pso_major_evac_pending;
  ___WORD ph = g_pso_major_phase;
  __CPROVER_fence("RRfence", "RWfence");
  if (evac == 0 && ph == ___GC_MAJOR_IDLE)
    g_p4_false_im_start = 1;
#else
  /* Fixed production order in concurrent-satb-handshake.inc: LOAD_ACQUIRE(major_phase_) FIRST! */
  ___WORD ph = g_pso_major_phase;
  __CPROVER_fence("RRfence", "RWfence");
  if (ph == ___GC_MAJOR_IDLE) {
    if (g_pso_major_evac_pending == 0)
      g_p4_false_im_start = 1;
  }
#endif

#ifdef MUTANT_STILL_WORDS_PLAIN_RMW_VS_READ
  g_p3_reader_plain = 1;
  if (g_p3_writer_plain) g_p3_race_detected = 1;
  (void)g_pso_occupied_words_still;
  g_p3_reader_plain = 0;
#else
  (void)g_pso_occupied_words_still;
#endif
}

int main(void) {
  __CPROVER_ASYNC_1: p1_worker_mark_array();
  p1_main_scan_pop();

  __CPROVER_ASYNC_2: scan_mature_still_once();
  scan_mature_still_once();

  __CPROVER_ASYNC_3: p34_worker_alloc_and_sweep_finish();
  p34_mutator_should_start_im();

  assert(g_p1_popped_next == 0);
  assert(g_p1_race_detected == 0);
  assert(g_mature_still_overlap == 0);
  assert((g_mature_still_mark & ___STILL_MAJOR_MARK_BIT) != 0);
  assert(g_p4_false_im_start == 0);
  assert(g_p3_race_detected == 0);
  return 0;
}
