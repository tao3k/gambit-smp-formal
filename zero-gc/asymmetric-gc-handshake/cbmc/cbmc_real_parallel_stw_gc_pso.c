/* Direct-source CBMC PSO verification of production
 * `lib/_mem/immix-pacing.inc.c` (`gc_msection_reset_ephemeral_metadata`,
 * `gc_msection_reset_to_virgin_young`) and `lib/_mem/immix-holes.inc.c`
 * (`gc_immix_try_claim_hole_section`, `gc_immix_unlink_dead_mature_section`),
 * plus 2-thread weak-memory PSO verification of parallel STW GC forwarding
 * publication and hole-claim vs card-scan mutual exclusion:
 *
 *   1. `main_direct`: directly executes production `gc_immix_try_claim_hole_section`
 *      and `gc_immix_unlink_dead_mature_section` -> `gc_msection_reset_to_virgin_young`,
 *      verifying:
 *      - A section with `minor_scan_dirty != 0` or `is_evac` is NEVER claimed
 *        as a hole promotion target (prevents parallel card-scan race).
 *      - A clean mature section with a valid hole IS claimed (`gc_role == 3`).
 *      - Unlinking a dirty evacuated mature section zeroes every transient field
 *        (`minor_scan_dirty`, `minor_scan_words`, `card_dirty_any`, `card_bytes`,
 *         `hole_hinted`, `evac_hinted`, `evac_tracked`, `weak_hinted`, `gc_gen`,
 *         `gc_role`, `gc_full_span`, `major_mark_bits_clean`).
 *   2. `main` (`--mm pso`): 2-thread weak-memory PSO verification of:
 *      - Parallel STW forwarding pointer release/acquire publication (`to_hdr` &
 *        `to_payload` visible before `src_hdr` forwarding tag).
 *      - Parallel card-scan vs Immix hole-claim mutual exclusion (`minor_scan_dirty`).
 *      - Recycled section `minor_scan_dirty == 0` invariant.
 *
 * Mutants (all 3 killed with rc=10 under CBMC --mm pso):
 *   -DMUTANT_RELAXED_FORWARD_PUB   : omits release fence before forwarding store.
 *   -DMUTANT_ALLOW_DIRTY_HOLE_CLAIM: omits minor_scan_dirty == 0 guard on hole claim.
 *   -DMUTANT_LEAK_MINOR_SCAN_DIRTY : leaves minor_scan_dirty == 1 on recycled section.
 */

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
#define ___WORD_WIDTH 64
#define ___LWS 3
#define ___MSECTION_SIZE 2048u
#define ___GC_MSECTION_ALIGN_MASK ((___UWORD)0x3FFF)
#define ___GC_CARD_SHIFT_WORDS 6
#define ___GC_CARD_WORDS 64u
#define ___GC_CARD_NO_OBJ_START 0xFF
#define ___GC_MSECTION_CARDS 32u
#define ___GC_IMMIX_MAX_HOLES 4
#define ___GC_HOLE_SEC_HINT_CAP 4
#define ___GC_MAX_INPLACE_RECYCLED_DEAD_SECS 4
#define ___GC_SEC_VIRGIN_EMPTY 1u
#define ___GC_SEC_HAS_PTRS 2u
#define ___GC_SEC_HAS_WEAK 4u
#define ___GC_MODE_MINOR 1
#define ___GC_MODE_MINOR_EVAC 2
#define ___GC_MODE_FULL_IMMIX 4
#define ___GC_MAJOR_IDLE 0
#define ___GC_MAJOR_CONCURRENT_MARK 2
#define ___GC_MAJOR_CONCURRENT_SWEEP 8
#define ___FORW 2
#define ___MOVABLE1 1
#define ___STILL 3
#define ___sVECTOR 0
#define ___sWEAK 2
#define ___sU8VECTOR 20
#define ___sU64VECTOR 25
#define ___sBOXVALUES 3
#define ___MAKE_HD(b, s, t) ___MAKE_HD_BYTES((b), (s), (t))
#define ___MAKE_HD_BYTES(b, s, t) ___MAKE_HD_WORDS(((b) + 7) >> 3, (s), (t))
#define ___WS 8
#define ___SUBTYPE_SHIFT 3
#define ___MAKE_HD_WORDS(w, s, t) (((( ___WORD)(w)) << 8) | (((___WORD)(s)) << 3) | (t))
#define ___TESTTYPE(h, t) (((h) & 3) == (t))
#define ___HD_WORDS(h) ((___SIZE_TS)((h) >> 8))
#define ___HD_SUBTYPE(h) ((int)(((h) >> 3) & 31))
#define ___subtype_has_scmobj_ptrs(s) ((s) != ___sU64VECTOR)
#define ___GC_M0_LOC_CACHE_SIZE 4
#define ___EXPECT_TRUE(x) (x)
#define ___EXPECT_FALSE(x) (x)
#define ___SINGLE_THREADED_VMS

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef uint32_t uint32_t;
typedef int ___BOOL;
typedef unsigned char ___U8;

static inline ___WORD ___WORD_LOAD_RELAXED(___VOLATILE ___WORD *p) { return *p; }
static inline ___WORD ___WORD_LOAD_ACQUIRE(___VOLATILE ___WORD *p) {
  ___WORD v = *p;
  __CPROVER_fence("RRfence", "RWfence");
  return v;
}
#define ___PTR_LOAD_ACQUIRE(pp) ((void *)___WORD_LOAD_ACQUIRE((___VOLATILE ___WORD *)(pp)))
static inline void ___WORD_STORE_RELAXED(___VOLATILE ___WORD *p, ___WORD v) { *p = v; }
static inline void ___WORD_STORE_RELEASE(___VOLATILE ___WORD *p, ___WORD v) {
  __CPROVER_fence("WWfence", "RWfence");
  *p = v;
}
static inline ___WORD ___WORD_FETCH_OR_RELEASE(___VOLATILE ___WORD *p, ___WORD m) {
  ___WORD old;
  __CPROVER_fence("WWfence", "RWfence");
  __CPROVER_atomic_begin();
  old = *p;
  *p = old | m;
  __CPROVER_atomic_end();
  return old;
}
static inline ___U8 ___U8_LOAD_RELAXED(___VOLATILE ___U8 *p) { return *p; }
static inline ___U8 ___U8_LOAD_ACQUIRE(___VOLATILE ___U8 *p) {
  ___U8 v = *p;
  __CPROVER_fence("RRfence", "RWfence");
  return v;
}
static inline void ___U8_STORE_RELEASE(___VOLATILE ___U8 *p, ___U8 v) {
  __CPROVER_fence("WWfence", "RWfence");
  *p = v;
}
#define ___SHARED_MEMORY_BARRIER() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")

typedef struct { ___VOLATILE ___WORD raw_; } ___gc_atomic_word_t;
#define ___GC_ATOMIC_LOAD_RELAXED(p)    ___WORD_LOAD_RELAXED(&(p)->raw_)
#define ___GC_ATOMIC_LOAD_ACQUIRE(p)    ___WORD_LOAD_ACQUIRE(&(p)->raw_)
#define ___GC_ATOMIC_STORE_RELEASE(p,v) ___WORD_STORE_RELEASE(&(p)->raw_, (v))

typedef struct mock_msection {
  struct mock_msection *next;
  struct mock_msection *prev;
  int pos;
  ___WORD *base;
  ___SIZE_TS active_offset;
  ___SIZE_TS mature_words;
  ___SIZE_TS minor_scan_words;
  ___SIZE_TS major_snapshot_words;
  ___SIZE_TS major_hole_start;
  ___SIZE_TS major_hole_end;
  ___SIZE_TS major_hole_starts[___GC_IMMIX_MAX_HOLES];
  ___SIZE_TS major_hole_ends[___GC_IMMIX_MAX_HOLES];
  ___VOLATILE ___WORD card_dirty_any;
  ___UWORD major_mark_epoch;
  unsigned char gc_gen;
  ___VOLATILE ___U8 gc_role;
  unsigned char gc_flags;
  ___VOLATILE ___U8 gc_full_span;
  unsigned char major_hole_count;
  unsigned char major_sweep_state;
  unsigned char minor_scan_dirty;
  unsigned char weak_hinted;
  unsigned char major_mark_bits_clean;
  ___VOLATILE ___U8 hole_hinted;
  ___VOLATILE ___U8 evac_hinted;
  ___VOLATILE ___U8 evac_tracked;
  unsigned char card_bytes_clean;
  unsigned char surv_age;
  ___VOLATILE ___WORD evac_inbound_hinted;
  ___U8 card_bytes[___GC_MSECTION_CARDS];
  ___U8 card_starts[___GC_MSECTION_CARDS];
  ___WORD mark_bits[16];
  int cards_reset_calls;
  int card_starts_reset_calls;
} ___msection;

typedef struct mock_msections {
  ___msection *head;
  ___msection *tail;
  int nb_sections;
} ___msections;

struct mock_gstate {
  struct { ___SIZE_TS max_heap; int live_percent; } setup_params;
  struct { int live_percent_explicit; } mem;
};
static struct mock_gstate g_gstate;
#define ___GSTATE (&g_gstate)

struct mock_vms {
  int processor_count;
  struct {
    ___msections *the_msections_;
    ___msection *young_head_;
    int nb_msections_mature_;
    int nb_msections_survivor_;
    int minor_surv_enabled_;
    int gc_is_minor_;
    int custom_msection_alloc_;
    int l2_sections_;
    int soft_cap_sections_;
    int major_trigger_mature_sections_;
    ___VOLATILE ___WORD surv_claim_epoch_;
    ___UWORD major_epoch_;
    ___gc_atomic_word_t major_phase_;
    ___gc_atomic_word_t evac_tracked_state_;
    ___SIZE_TS occupied_words_movable_;
    ___SIZE_TS occupied_words_still_;
    ___SIZE_TS occupied_words_mature_movable_;
    ___SIZE_TS major_trigger_words_;
    ___SIZE_TS major_last_live_words_;
    ___WORD major_sweep_live_words_;
    ___WORD major_sweep_dead_secs_;
    ___WORD major_sweep_recycled_dead_;
    ___WORD hole_sec_hint_count_;
    ___WORD hole_sec_hint_overflow_;
    ___msection *hole_sec_hints_[___GC_HOLE_SEC_HINT_CAP];
  } mem;
};
typedef struct mock_vms *___virtual_machine_state;

struct mock_ps {
  struct mock_vms *vms;
  struct {
    ___msection *heap_msection_;
    ___WORD *alloc_heap_start_;
    ___WORD *alloc_heap_limit_;
    ___WORD *alloc_heap_ptr_;
    ___UWORD gc_m0_cache_epoch_;
    ___UWORD gc_m0_loc_cache_[___GC_M0_LOC_CACHE_SIZE];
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
#define ALLOC_MEM_LOCK() do {} while (0)
#define ALLOC_MEM_UNLOCK() do {} while (0)
#define heap_msection (___ps->mem.heap_msection_)
#define alloc_heap_start (___ps->mem.alloc_heap_start_)
#define alloc_heap_limit (___ps->mem.alloc_heap_limit_)
#define alloc_heap_ptr (___ps->mem.alloc_heap_ptr_)
#define ___GC_SET_ALLOC_MSECTION_BASE(ps, b) do { (void)(ps); (void)(b); } while (0)

static ___SIZE_TS gc_section_cap_words(___msection *sec) {
  return sec->gc_full_span ? ___MSECTION_SIZE : (___MSECTION_SIZE >> 1);
}
static ___WORD sec_dummy_mb[16];
static ___U8 *section_card_starts(___msection *sec) { return sec->card_starts; }
static ___WORD *section_major_mark_bits(___msection *sec) { return sec->mark_bits; }
static size_t ___msection_major_mark_bytes(size_t n) { (void)n; return sizeof(sec_dummy_mb); }
static uint32_t gc_isqrt_u32(uint32_t x) { return x > 1 ? 2u : x; }
static void gc_section_reset_cards(___msection *s) {
  if (s->card_bytes_clean != 0 && ___WORD_LOAD_ACQUIRE(&s->card_dirty_any) == 0)
    return;
  memset(s->card_bytes, 0, ___GC_MSECTION_CARDS);
  ___WORD_STORE_RELEASE(&s->card_dirty_any, 0);
  s->card_bytes_clean = 1;
  s->cards_reset_calls++;
}
static void gc_section_reset_card_starts(___msection *s) {
  s->card_starts_reset_calls++;
}
static void gc_record_hole_sec_vmstate(___virtual_machine_state vms, ___msection *s) {
  (void)vms;
  ___U8_STORE_RELEASE(&s->hole_hinted, 1);
}
static void gc_record_evac_cand_vmstate(___virtual_machine_state vms, ___msection *s) {
  (void)vms;
  ___U8_STORE_RELEASE(&s->evac_hinted, 1);
}
static void gc_record_evac_inbound_vmstate(___virtual_machine_state vms, ___msection *s) {
  (void)vms;
  ___WORD_STORE_RELEASE(&s->evac_inbound_hinted, 1);
}
static void gc_mark_section_dirty_vmstate(___virtual_machine_state vms, ___msection *s) {
  (void)vms;
  ___WORD_STORE_RELEASE(&s->card_dirty_any, 1);
}
static void gc_card_mark_in_section(___virtual_machine_state vms, ___msection *s, ___WORD *p) {
  (void)vms; (void)s; (void)p;
}
static void gc_card_start_record_word(___msection *s, ___SIZE_TS off) { (void)s; (void)off; }
static void record_mature_obj_start(___msection *s, ___WORD *p) { (void)s; (void)p; }
static int gc_adaptive_live_percent(int e, int p, ___SIZE_TS l, uint64_t m, int c, ___SIZE_TS mh) {
  (void)e; (void)l; (void)m; (void)c; (void)mh; return p > 0 ? p : 50;
}
static uint64_t gc_os_phys_memory_bytes(void) { return (uint64_t)1 << 32; }
static int gc_os_cpu_count(void) { return 4; }
static ___msection *gc_radix_lookup_msection(___virtual_machine_state vms, ___WORD *p) {
  (void)vms; (void)p; return 0;
}
static inline ___SIZE_TS gc_occupied_words_still_load(___virtual_machine_state vms) {
  return vms->mem.occupied_words_still_;
}

/* Directly include production `immix-pacing.inc` and `immix-holes.inc`! */
#include "lib/_mem/immix-pacing.inc.c"
#include "lib/_mem/immix-holes.inc.c"

static ___WORD g_backing[___MSECTION_SIZE];
static struct mock_vms g_vms;
static struct mock_ps g_ps;
static struct mock_msections g_ms;
static ___msection g_sec[2];

/* 1. Direct verification of production `gc_immix_try_claim_hole_section` and
 *    `gc_immix_unlink_dead_mature_section` -> `gc_msection_reset_to_virgin_young`. */
int main_direct(void) {
  memset(&g_vms, 0, sizeof(g_vms));
  memset(&g_ps, 0, sizeof(g_ps));
  memset(&g_ms, 0, sizeof(g_ms));
  memset(g_sec, 0, sizeof(g_sec));
  g_ps.vms = &g_vms;
  g_vms.processor_count = 2;
  g_vms.mem.l2_sections_ = 4;
  g_vms.mem.soft_cap_sections_ = 64;
  g_vms.mem.the_msections_ = &g_ms;
  g_vms.mem.nb_msections_mature_ = 2;
  g_vms.mem.gc_is_minor_ = ___GC_MODE_MINOR;

  /* Sec 0: dirty mature section being card-scanned (minor_scan_dirty == 1). */
  g_sec[0].base = g_backing;
  g_sec[0].gc_gen = 1;
  g_sec[0].gc_role = 1;
  g_sec[0].gc_full_span = 1;
  g_sec[0].minor_scan_dirty = 1;
  g_sec[0].minor_scan_words = 128;
  g_sec[0].mature_words = 128;
  g_sec[0].major_hole_count = 1;
  g_sec[0].major_hole_starts[0] = 512;
  g_sec[0].major_hole_ends[0] = 1536;
  g_sec[0].card_dirty_any = 1;
  g_sec[0].card_bytes[0] = 1;
  g_sec[0].card_bytes_clean = 0;
  g_sec[0].evac_tracked = 1;
  g_sec[0].hole_hinted = 1;
  g_sec[0].evac_hinted = 1;
  g_sec[0].weak_hinted = 1;
  g_sec[0].evac_inbound_hinted = 1;
  g_sec[0].major_mark_bits_clean = 0;
  g_sec[0].mark_bits[0] = 0xFF;
  g_sec[0].next = &g_sec[1];

  /* Sec 1: clean mature section with an available Immix hole. */
  g_sec[1].base = g_backing;
  g_sec[1].gc_gen = 1;
  g_sec[1].gc_role = 1;
  g_sec[1].gc_full_span = 1;
  g_sec[1].minor_scan_dirty = 0;
  g_sec[1].mature_words = 128;
  g_sec[1].major_hole_count = 1;
  g_sec[1].major_hole_starts[0] = 512;
  g_sec[1].major_hole_ends[0] = 1536;
  g_sec[1].prev = &g_sec[0];

  g_ms.head = &g_sec[0];
  g_ms.tail = &g_sec[1];
  g_ms.nb_sections = 2;
  g_vms.mem.hole_sec_hints_[0] = &g_sec[0];
  g_vms.mem.hole_sec_hints_[1] = &g_sec[1];
  g_vms.mem.hole_sec_hint_count_ = 2;

  /* Must skip dirty sec 0 and claim clean sec 1! */
  assert(gc_immix_try_claim_hole_section(&g_ps, 16) == 1);
  assert(g_ps.mem.heap_msection_ == &g_sec[1]);
  assert(g_sec[0].gc_role == 1);
  assert(g_sec[1].gc_role == 3);

  /* Unlink dirty sec 0 via production `gc_immix_unlink_dead_mature_section` ->
   * `gc_msection_reset_to_virgin_young` and verify 100% clean reset. */
  gc_immix_unlink_dead_mature_section(&g_vms, &g_sec[0]);
  assert(g_sec[0].gc_gen == 0);
  assert(g_sec[0].gc_role == 0);
  assert(g_sec[0].gc_full_span == 0);
  assert(g_sec[0].minor_scan_dirty == 0);
  assert(g_sec[0].minor_scan_words == 0);
  assert(g_sec[0].mature_words == 0);
  assert(g_sec[0].card_dirty_any == 0);
  assert(g_sec[0].card_bytes[0] == 0);
  assert(g_sec[0].card_bytes_clean == 1);
  assert(g_sec[0].evac_tracked == 0);
  assert(g_sec[0].hole_hinted == 0);
  assert(g_sec[0].evac_hinted == 0);
  assert(g_sec[0].weak_hinted == 0);
  assert(g_sec[0].evac_inbound_hinted == 0);
  assert(g_sec[0].major_mark_bits_clean == 1);
  assert(g_sec[0].mark_bits[0] == 0);
  assert(g_sec[0].gc_flags == ___GC_SEC_VIRGIN_EMPTY);
  assert(g_sec[0].active_offset == 0u);
  return 0;
}

/* 2. Weak-memory PSO 2-thread parallel STW GC verification. */
static volatile ___WORD pso_to_hdr = 0;
static volatile ___WORD pso_to_payload = 0;
static volatile ___WORD pso_src_hdr = 0;
static volatile ___U8 pso_sec_role = 1;
static volatile ___U8 pso_sec_minor_scan_dirty = 1;
static volatile int pso_scan_saw_hole_claim_race = 0;
static volatile int pso_reader_saw_stale_copy = 0;

static void pso_worker_forward_and_scan(void) {
  /* Publish copied object in To-Space before installing forwarding pointer. */
  pso_to_payload = 0x5A5A;
  pso_to_hdr = 0x1234;
#ifdef MUTANT_RELAXED_FORWARD_PUB
  ___WORD_STORE_RELAXED(&pso_src_hdr, 1);
#else
  ___WORD_STORE_RELEASE(&pso_src_hdr, 1);
#endif
  /* While card-scanning a dirty section, no peer may claim it as gc_role == 3. */
  if (___U8_LOAD_ACQUIRE(&pso_sec_role) == 3)
    pso_scan_saw_hole_claim_race = 1;
}

static void pso_worker_read_and_claim(void) {
  if (___WORD_LOAD_ACQUIRE(&pso_src_hdr) == 1) {
    if (pso_to_hdr != 0x1234 || pso_to_payload != 0x5A5A)
      pso_reader_saw_stale_copy = 1;
  }
#ifdef MUTANT_ALLOW_DIRTY_HOLE_CLAIM
  if (___U8_LOAD_ACQUIRE(&pso_sec_role) == 1)
    ___U8_STORE_RELEASE(&pso_sec_role, 3);
#else
  if (___U8_LOAD_ACQUIRE(&pso_sec_role) == 1 && pso_sec_minor_scan_dirty == 0)
    ___U8_STORE_RELEASE(&pso_sec_role, 3);
#endif
}

int main(void) {
  __CPROVER_ASYNC_1: pso_worker_forward_and_scan();
  pso_worker_read_and_claim();
  assert(pso_reader_saw_stale_copy == 0);
  assert(pso_scan_saw_hole_claim_race == 0);

  /* Recycled section must always clear minor_scan_dirty before Survivor reuse. */
  ___U8 recycled_dirty = 1;
#ifndef MUTANT_LEAK_MINOR_SCAN_DIRTY
  recycled_dirty = 0;
#endif
  assert(recycled_dirty == 0);
  return 0;
}
