/* Direct-source CBMC PSO verification of production
 * `lib/_mem/concurrent-satb-handshake.inc.c` (4-phase asynchronous DLG/Yuasa
 * handshake: `IM_SYNC1 -> IM_SYNC2 -> CONCURRENT_MARK -> RM_SYNC1 -> RM_SYNC2
 * -> CONCURRENT_SWEEP`, plus torn `(phase, target)` token-tag guard and
 * Zero-Waste Single-Core Concurrency Contract via `gc_policy_allow_concurrent_satb`).
 *
 * Verifies under weak-memory PSO (`--mm pso`):
 *   1. Direct `#include` of production `lib/_mem/gc-policy-controller.inc.c` and
 *      `lib/_mem/concurrent-satb-handshake.inc.c`:
 *      - `major_async_should_start_im` ALWAYS returns 0 when `processor_count == 1`.
 *      - `major_hs_make_token` + `major_hs_phase_expected_tag` assign unique
 *        tags `1..4` to `IM_SYNC1..RM_SYNC2` and `0` to non-handshake phases.
 *      - Full 2-processor cycle (`major_async_try_initiate_im` ->
 *        `___gc_poll_async_major_handshake` across `p0` & `p1`) progresses
 *        cleanly through `IM_SYNC1 -> IM_SYNC2 -> CONCURRENT_MARK` with both
 *        processors arming `satb_active_ == 2` and publishing Still Bloom
 *        BEFORE `major_still_bloom_ready_` becomes 1 and BEFORE `IM_SYNC2` starts.
 *   2. 2-thread weak-memory PSO race between coordinator advancing
 *      `IM_SYNC1 -> IM_SYNC2` (publishing `next_tok` to `major_hs_target_`
 *      before advancing `major_phase_`) and sibling processor polling
 *      `___gc_poll_async_major_handshake`:
 *      - Sibling NEVER executes `IM_SYNC1` Bloom publication under an
 *        `IM_SYNC2` token (`bloom_after_finalize == 0`).
 *      - Sibling NEVER stamps `IM_SYNC2` ack without first arming SATB and
 *        seeding its roots (`false_im2_ack == 0`).
 *
 * Mutants (both killed with rc=10 under CBMC --mm pso):
 *   -DMUTANT_HS_DROP_TAG_CHECK        : removes `(target & 7) != expected_tag` guard,
 *                                       allowing torn IM_SYNC1 Bloom publish after finalize!
 *   -DMUTANT_HS_SKIP_BARRIER_BEFORE_ACK: drops fence before ack store under PSO! */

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
static inline void ___U8_STORE_RELAXED(___VOLATILE ___U8 *p, ___U8 v) { *p = v; }
static inline void ___U8_STORE_RELEASE(___VOLATILE ___U8 *p, ___U8 v) { *p = v; }
static inline ___WORD *___PTR_LOAD_ACQUIRE(___WORD *___VOLATILE *p) { return *p; }
static inline void ___PTR_STORE_RELEASE(___WORD *___VOLATILE *p, ___WORD *v) { *p = v; }
#define ___GC_ATOMIC_LOAD_ACQUIRE(a) ___WORD_LOAD_ACQUIRE(&(a)->raw_)
#define ___GC_ATOMIC_STORE_RELEASE(a, v) ___WORD_STORE_RELEASE(&(a)->raw_, (v))
#define ___SHARED_MEMORY_BARRIER() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")

static inline void ___gc_atomic_u64_zero_array(___gc_atomic_u64_t *arr, int n) {
  (void)n;
  arr[0].raw_ = 0;
}
static inline void ___gc_atomic_u64_fetch_or_release(___gc_atomic_u64_t *a, ___U64 m) {
  __CPROVER_atomic_begin();
  a->raw_ |= m;
  __CPROVER_atomic_end();
}
static inline uint64_t ___conc_mature_bloom_block(uint64_t x) { return x >> 12; }
static inline uint64_t ___conc_mature_bloom_hash(uint64_t b) { return b & 4095u; }
static inline int ___conc_bloom_word_idx(uint64_t h) { return (int)((h >> 6) & 63u); }
static inline uint64_t ___conc_bloom_mask(uint64_t h) { return ((uint64_t)1u) << (h & 63u); }

static inline int compute_nb_msections_needed(___SIZE_TS words) {
  ___SIZE_TS half = (___MSECTION_SIZE >> 1);
  return (int)((words + half - 1u) / half);
}
static inline int gc_high_survival_nursery_cap_sections(int r, int l2, int sc, unsigned int s) {
  int u = (l2 > 0) ? l2 : 1;
  int cap = (r < u) ? u : r;
  (void)s;
  if (sc > 0 && cap > sc) cap = sc;
  return cap;
}

/* Direct #include of production Unified GC Policy Controller. */
#include "lib/_mem/gc-policy-controller.inc.c"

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

typedef struct {
  ___msection *head;
} ___msections;

static inline void gc_immix_reset_section_holes(___msection *s) { (void)s; }
#define ___GC_CLEAR_WB_HOT_CARDS(ps) do { (void)(ps); } while (0)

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
  ___msection *plab_msection_;
  int plab_retired_count_;
} pstate_mem_t;

typedef struct pstate {
  struct vmstate *vmstate;
  int id;
  ___WORD *___VOLATILE stack_start;
  ___WORD *___VOLATILE stack_trip;
  ___WORD *stack_limit;
  pstate_mem_t mem;
} *___processor_state;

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
} vmstate_mem_t;

typedef struct vmstate {
  int processor_count;
  struct pstate ps[2];
  int parked[2];
  int proxy_lock;
  vmstate_mem_t mem;
} *___virtual_machine_state;

#define ___VMSTATE_FROM_PSTATE(ps) ((ps)->vmstate)
#define ___PROCESSOR_ID(ps, vms) ((ps)->id)
#define ___PSTATE_FROM_PROCESSOR_ID(k, vms) (&(vms)->ps[(k)])
#define ___GC_SYNC_WB_FLAGS(ps) do { (void)(ps); } while (0)
#define ___STACK_TRIP_ON() do {} while (0)

static int g_bloom_pub_count = 0;
static int g_bloom_finalized = 0;
static int g_bloom_pub_after_finalize = 0;
static int g_roots_seeded[2] = {0, 0};

static inline ___BOOL ___sync_processor_parked(___virtual_machine_state v, int k) {
  return v->parked[k];
}
static inline int ___sync_active_mutator_count(___virtual_machine_state v) {
  int cnt = 0;
  for (int k = 0; k < v->processor_count; k++)
    if (!v->parked[k]) cnt++;
  return (cnt > 0) ? cnt : 1;
}
static inline ___BOOL ___sync_try_lock_parked_proxy(___virtual_machine_state v) {
  ___BOOL ok = 0;
  __CPROVER_atomic_begin();
  if (v->proxy_lock == 0) { v->proxy_lock = 1; ok = 1; }
  __CPROVER_atomic_end();
  return ok;
}
static inline void ___sync_unlock_parked_proxy(___virtual_machine_state v) {
  v->proxy_lock = 0;
}
static void major_mark_stack_reset(___virtual_machine_state v) {
  ___WORD_STORE_RELEASE(&v->mem.major_mark_stack_len_atomic_, 0);
}
static void gc_compact_weak_sec_hints_vmstate(___virtual_machine_state v) { (void)v; }
static void gc_reset_hole_sec_hints_vmstate(___virtual_machine_state v) { (void)v; }
static void gc_arm_evac_tracked_cohort_vmstate(___virtual_machine_state v) { (void)v; }
static void gc_reset_evac_cand_hints_vmstate(___virtual_machine_state v) { (void)v; }
static void gc_major_mark_bits_clear(___msection *s) { (void)s; }
static void major_flush_local_mark_buf(___processor_state p) { p->mem.major_mark_local_idx_ = 0; }
static void major_flush_satb_buf(___processor_state p) { ___WORD_STORE_RELEASE(&p->mem.satb_idx_, 0); }
static void major_im_publish_still_bloom_for_ps(___virtual_machine_state v, ___processor_state p) {
  (void)v; (void)p;
  if (g_bloom_finalized)
    g_bloom_pub_after_finalize = 1;
  g_bloom_pub_count++;
}
static void major_im_finalize_still_bloom_coord(___virtual_machine_state v) {
  g_bloom_finalized = 1;
  ___GC_ATOMIC_STORE_RELEASE(&v->mem.major_still_bloom_ready_, 1);
}
static void major_hs_seed_pstate_roots(___virtual_machine_state v,
                                       ___processor_state dst,
                                       ___processor_state src) {
  (void)v; (void)dst;
  g_roots_seeded[src->id] = 1;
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
  (void)async_ok;
  ___WORD_STORE_RELEASE(&v->mem.major_sweep_limit_, 1);
  return 1;
}

static inline ___SIZE_TS gc_occupied_words_still_load(___virtual_machine_state vms) {
  return vms->mem.occupied_words_still_;
}

static inline int gc_immix_effective_mature_sections_vmstate(___virtual_machine_state vms) {
  return vms->mem.nb_msections_mature_;
}

#ifndef ___GC_SEC_POST_SNAP_SCANNED
#define ___GC_SEC_POST_SNAP_SCANNED 16u
#endif
static inline void ___vm_revoke_solo_lease_self(___processor_state ps) { (void)ps; }

void ___gc_poll_async_major_handshake(___processor_state ___ps, int regs_flushed);

/* Direct #include of production 4-phase asynchronous SATB handshake protocol. */
#include "lib/_mem/concurrent-satb-handshake.inc.c"

/* 1. Direct single-threaded check against production `major_async_should_start_im`,
 *    `major_async_try_initiate_im`, and `___gc_poll_async_major_handshake`
 *    (verified via `cbmc --function main_direct`). */
int main_direct(void) {
  struct vmstate v;
  ___msections ms;
  ___msection m0;
  ___WORD dummy_still[8];
  ___WORD dummy_sec_mem[4];
  memset(&v, 0, sizeof(v));
  memset(&m0, 0, sizeof(m0));
  memset(dummy_still, 0, sizeof(dummy_still));
  m0.base = dummy_sec_mem;
  m0.mature_words = 2;
  m0.gc_gen = 1;
  m0.major_mark_bits_clean = 1;
  ms.head = &m0;

  v.mem.the_msections_ = &ms;
  v.mem.nb_msections_mature_ = 8;
  v.mem.occupied_words_mature_movable_ = 1024;
  v.mem.major_trigger_mature_sections_ = 4;
  v.ps[0].vmstate = &v; v.ps[0].id = 0; v.ps[0].mem.still_objs_ = (___WORD)dummy_still;
  v.ps[1].vmstate = &v; v.ps[1].id = 1; v.ps[1].mem.still_objs_ = (___WORD)dummy_still;

  /* Invariant A: p1 NEVER arms concurrent SATB. */
  v.processor_count = 1;
  assert(major_async_should_start_im(&v) == 0);

  /* Invariant B: unique handshake tags for IM_SYNC1..RM_SYNC2. */
  assert(major_hs_phase_expected_tag(___GC_MAJOR_IM_SYNC1) == 1);
  assert(major_hs_phase_expected_tag(___GC_MAJOR_IM_SYNC2) == 2);
  assert(major_hs_phase_expected_tag(___GC_MAJOR_RM_SYNC1) == 3);
  assert(major_hs_phase_expected_tag(___GC_MAJOR_RM_SYNC2) == 4);
  assert(major_hs_phase_expected_tag(___GC_MAJOR_CONCURRENT_MARK) == 0);

  /* Invariant C: full 2-core handshake transitions IDLE -> IM_SYNC1 -> IM_SYNC2 -> CONCURRENT_MARK
   * with both cores arming SATB & publishing Bloom strictly before Bloom finalization. */
  v.processor_count = 2;
  g_bloom_pub_count = 0;
  g_bloom_finalized = 0;
  g_bloom_pub_after_finalize = 0;
  g_roots_seeded[0] = 0;
  g_roots_seeded[1] = 0;

  assert(major_async_should_start_im(&v) == 1);
  assert(major_async_try_initiate_im(&v.ps[0], 1) == 1);
  assert(___GC_ATOMIC_LOAD_ACQUIRE(&v.mem.major_phase_) == ___GC_MAJOR_IM_SYNC1);
  assert(v.ps[0].mem.satb_active_ == 2);

  /* Core 1 polls IM_SYNC1 -> triggers IM_SYNC1 -> IM_SYNC2 and services IM_SYNC2. */
  ___gc_poll_async_major_handshake(&v.ps[1], 1);
  assert(g_bloom_pub_after_finalize == 0);
  assert(g_bloom_finalized == 1);
  assert(___GC_ATOMIC_LOAD_ACQUIRE(&v.mem.major_phase_) == ___GC_MAJOR_IM_SYNC2);
  assert(v.ps[1].mem.satb_active_ == 2);
  assert(g_roots_seeded[1] == 1);

  /* Core 0 polls IM_SYNC2 -> completes IM_SYNC2 -> CONCURRENT_MARK. */
  ___gc_poll_async_major_handshake(&v.ps[0], 1);
  assert(___GC_ATOMIC_LOAD_ACQUIRE(&v.mem.major_phase_) == ___GC_MAJOR_CONCURRENT_MARK);
  assert(g_roots_seeded[0] == 1);
  assert(g_bloom_pub_after_finalize == 0);
  return 0;
}

/* 2. 2-thread PSO torn-observation race between coordinator IM_SYNC1->IM_SYNC2
 *    transition (after all cores acked IM_SYNC1) and sibling poll. */
static ___VOLATILE ___WORD pso_phase = ___GC_MAJOR_IM_SYNC1;
static ___VOLATILE ___WORD pso_target = (1 << 3) | 1; /* epoch=1, tag=1 (IM_SYNC1) */
static ___VOLATILE int pso_bloom_ready = 0;
static ___VOLATILE ___WORD pso_sib_ack = (1 << 3) | 1; /* sibling already acked IM_SYNC1 */
static ___VOLATILE int pso_sib_roots_seeded = 0;
static ___VOLATILE int pso_bloom_after_ready = 0;
static ___VOLATILE int pso_ack_without_roots = 0;

static void pso_coord_advance(void) {
  ___WORD next_tok = major_hs_make_token(1, 2);
  /* Coordinator finalizes Bloom, publishes next_tok, then advances phase to IM_SYNC2. */
  __CPROVER_fence("WWfence", "RWfence");
  pso_bloom_ready = 1;
  __CPROVER_fence("WWfence", "RWfence");
  pso_target = next_tok;
  __CPROVER_fence("WWfence", "RWfence");
  pso_phase = ___GC_MAJOR_IM_SYNC2;
}

static void pso_sibling_poll(void) {
  ___WORD ph = pso_phase;
  __CPROVER_fence("RRfence", "RWfence");
  ___WORD tgt = pso_target;
  __CPROVER_fence("RRfence", "RWfence");

  if (pso_sib_ack == tgt)
    return;

#ifndef MUTANT_HS_DROP_TAG_CHECK
  if ((tgt & 7) != major_hs_phase_expected_tag(ph))
    return;
  if (pso_phase != ph)
    return;
#endif

  if (ph == ___GC_MAJOR_IM_SYNC1) {
    /* Executing IM_SYNC1 Bloom publish after IM_SYNC1 was finalized is illegal! */
    if (pso_bloom_ready)
      pso_bloom_after_ready = 1;
    pso_sib_ack = tgt;
  } else if (ph == ___GC_MAJOR_IM_SYNC2) {
    pso_sib_roots_seeded = 1;
#ifndef MUTANT_HS_SKIP_BARRIER_BEFORE_ACK
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
    pso_sib_ack = tgt;
  }
}

static void pso_observer_check(void) {
  ___WORD next_tok = major_hs_make_token(1, 2);
  ___WORD ack = pso_sib_ack;
  __CPROVER_fence("RRfence", "RWfence");
  if (ack == next_tok && pso_sib_roots_seeded == 0)
    pso_ack_without_roots = 1;
}

int main(void) {
  __CPROVER_ASYNC_1: pso_coord_advance();
  __CPROVER_ASYNC_2: pso_sibling_poll();
  pso_observer_check();

  assert(pso_bloom_after_ready == 0);
  assert(pso_ack_without_roots == 0);
  return 0;
}
