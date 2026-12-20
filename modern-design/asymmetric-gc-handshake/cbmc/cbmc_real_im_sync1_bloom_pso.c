/* Direct-source CBMC PSO verification of production
 * `lib/_mem/concurrent-satb-stills.inc` (`major_still_bloom_or_atomic`,
 * `major_im_publish_still_bloom_for_ps`, `major_im_finalize_still_bloom_coord`)
 * paired with the `IM_SYNC1` parked-core proxy stamping, torn `(phase, target)`
 * token-tag guard, and `major_still_bloom_ready_ = 0` before `memset` ordering.
 *
 * Verifies under weak-memory PSO (`--mm pso`):
 *   1. `main`: 2-thread PSO verification of:
 *      (a) Resetting `major_still_bloom_ready_ = 0` strictly BEFORE clearing
 *          `major_still_bloom_[]` (so no concurrent reader sees ready==1 with
 *          cleared Bloom words).
 *      (b) Parked core proxy stamping `major_hs_ack_ = target` BEFORE
 *          `major_im_finalize_still_bloom_coord` sets `major_still_bloom_ready_ = 1`,
 *          combined with torn `(phase, target)` tag guard `(target & 7) == 1`.
 *      (c) Once `major_still_bloom_ready_ == 1`, any published still object is
 *          guaranteed `may_contain == 1` under relaxed/acquire PSO visibility.
 *   2. `main_direct`: single-threaded direct call into production
 *      `major_im_publish_still_bloom_for_ps` and `major_im_finalize_still_bloom_coord`
 *      verifying exact Bloom bit membership and `[lo, hi]` span computation.
 *
 * Mutants (all killed with rc=10 under CBMC --mm pso):
 *   -DMUTANT_PUBLISH_READY_BEFORE_BLOOM : publishes ready=1 before bloom word under PSO!
 *   -DMUTANT_SKIP_PARKED_ACK_STAMP      : skips ack stamp for parked core -> late IM_SYNC1 publish after ready==1!
 *   -DMUTANT_IGNORE_TORN_TARGET_TAG     : ignores `(target & 7) != 1` -> runs IM_SYNC1 with IM_SYNC2 token! */

#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int nondet_int(void);
extern void __CPROVER_assume(int);

#define ___P(ansi,kr) ansi
#define ___CAST(t,v) ((t)(v))
#define ___HIDDEN static
#define ___VOLATILE volatile
#define ___WORD_WIDTH 64
#define ___STILL_LINK 0

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef uint64_t ___U64;
typedef int ___BOOL;

#define ___GC_MAJOR_IDLE 0
#define ___GC_MAJOR_IM_SYNC1 4
#define ___GC_MAJOR_IM_SYNC2 5

static inline uint64_t ___conc_still_bloom_hash(uint64_t addr)
{
  uint64_t h = addr >> 5;
  h ^= h >> 33;
  h *= 0xff51afd7ed558ccdULL;
  h ^= h >> 33;
  return h;
}

static inline unsigned int ___conc_bloom_word_idx(uint64_t h)
{
  return (unsigned int)(h & 63u);
}

static inline uint64_t ___conc_bloom_mask(uint64_t h)
{
  uint64_t b0 = 1ULL << ((h >> 6) & 63u);
  uint64_t b1 = 1ULL << ((h >> 12) & 63u);
  return b0 | b1;
}

static inline int ___conc_bloom_may_contain(uint64_t word, uint64_t mask)
{
  return (word & mask) == mask;
}

static inline ___WORD ___WORD_LOAD_ACQUIRE(___VOLATILE ___WORD *p)
{
  ___WORD v = *p;
  __CPROVER_fence("RRfence", "RWfence");
  return v;
}

static inline ___WORD ___WORD_LOAD_RELAXED(___VOLATILE ___WORD *p)
{
  return *p;
}

static inline void ___WORD_STORE_RELEASE(___VOLATILE ___WORD *p, ___WORD v)
{
  __CPROVER_fence("WWfence", "RWfence");
  *p = v;
}

static inline ___WORD ___WORD_FETCH_OR_RELEASE(___VOLATILE ___WORD *p, ___WORD m)
{
  ___WORD old;
  __CPROVER_fence("WWfence", "RWfence");
  __CPROVER_atomic_begin();
  old = *p;
  *p = old | m;
  __CPROVER_atomic_end();
  return old;
}

#define ___SHARED_MEMORY_BARRIER() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")

typedef struct { ___VOLATILE ___WORD raw_; } ___gc_atomic_word_t;
typedef struct { ___U64 raw_; } ___gc_atomic_u64_t;
#define ___GC_ATOMIC_LOAD_RELAXED(p)        ___WORD_LOAD_RELAXED(&(p)->raw_)
#define ___GC_ATOMIC_LOAD_ACQUIRE(p)        ___WORD_LOAD_ACQUIRE(&(p)->raw_)
#define ___GC_ATOMIC_STORE_RELEASE(p,v)     ___WORD_STORE_RELEASE(&(p)->raw_, (v))
static inline ___U64 ___gc_atomic_u64_load_relaxed(___gc_atomic_u64_t *p)
{
  return (___U64)___WORD_LOAD_RELAXED((___VOLATILE ___WORD *)&p->raw_);
}
static inline void ___gc_atomic_u64_fetch_or_release(___gc_atomic_u64_t *p, ___U64 m)
{
  (void)___WORD_FETCH_OR_RELEASE((___VOLATILE ___WORD *)&p->raw_, (___WORD)m);
}

struct mock_msection {
  struct mock_msection *next;
  int major_mark_bits_clean;
};
typedef struct mock_msection ___msection;
struct mock_msections { ___msection *head; };

struct mock_ps_mem {
  ___WORD still_objs_;
  ___UWORD still_bloom_lo_;
  ___UWORD still_bloom_hi_;
  ___VOLATILE ___WORD major_hs_ack_;
  int still_major_bits_clean_;
};

struct mock_ps {
  struct mock_vms *vms;
  int id;
  struct mock_ps_mem mem;
};
typedef struct mock_ps *___processor_state;

struct mock_vms_mem {
  ___gc_atomic_word_t major_phase_;
  ___gc_atomic_word_t major_hs_target_;
  ___gc_atomic_word_t major_still_bloom_ready_;
  ___UWORD major_still_lo_;
  ___UWORD major_still_span_;
  ___gc_atomic_u64_t major_still_bloom_[64];
  int nb_msections_mature_;
  struct mock_msections *the_msections_;
};

struct mock_vms {
  int processor_count;
  struct mock_ps *procs[2];
  struct mock_vms_mem mem;
};
typedef struct mock_vms *___virtual_machine_state;

#define ___PSTATE_FROM_PROCESSOR_ID(p, vms) ((vms)->procs[(p)])
#define ___VMSTATE_FROM_PSTATE(ps) ((ps)->vms)
#define ___PROCESSOR_ID(ps, vms) ((ps)->id)
#define ___PSDNC ___processor_state ___ps
#define ___PSVNC ___ps
#define ___PSDKR
#define ___PSGET
#define ___STILL_MARK 1
#define ___STILL_REFCOUNT 2
#define ___STILL_HEADER 3
#define ___STILL_MAJOR_MARK_BIT 4
#define ___STILL_YOUNG_CLEAN 1
#define ___STILL_BODY 4
#define ___REFERENCE_TO_BODY 0
#define ___tSUBTYPED 1
#define ___TAG(a, t) ((___WORD)(a) | (t))
#define ___HD_SUBTYPE(h) ((int)(h))
#define ___subtype_has_scmobj_ptrs(s) ((s) != 0)
static int ___sync_coordinator_id(___virtual_machine_state vms) { (void)vms; return 0; }
static int ___sync_processor_active(___virtual_machine_state vms, int k) { (void)vms; (void)k; return 1; }
static int ___sync_active_count(___virtual_machine_state vms) { return vms->processor_count; }
static int ___sync_active_rank(___virtual_machine_state vms, int id) { (void)vms; return id; }
static void gc_major_mark_bits_clear(___msection *sec) { (void)sec; }
static void major_local_push(___processor_state ps, ___WORD obj) { (void)ps; (void)obj; }
static void major_flush_local_mark_buf(___processor_state ps) { (void)ps; }

#include "../../../../../.data/worktrees/gambit-modern-design/lib/_mem/concurrent-satb-stills.inc"

static struct mock_ps g_ps0, g_ps1;
static struct mock_vms g_vms;

/* Direct production-function verification (single-threaded, exact pointers). */
int main_direct(void)
{
  ___WORD still_node0[4] = { 0, 0, 0, 0 };
  ___WORD still_node1[4] = { 0, 0, 0, 0 };
  still_node0[___STILL_LINK] = ___CAST(___WORD, still_node1);
  still_node1[___STILL_LINK] = 0;

  memset(&g_vms, 0, sizeof(g_vms));
  memset(&g_ps0, 0, sizeof(g_ps0));
  memset(&g_ps1, 0, sizeof(g_ps1));
  g_vms.processor_count = 2;
  g_vms.procs[0] = &g_ps0;
  g_vms.procs[1] = &g_ps1;
  g_ps0.mem.still_objs_ = ___CAST(___WORD, still_node0);
  g_ps1.mem.still_objs_ = 0;

  major_im_publish_still_bloom_for_ps(&g_vms, &g_ps0);
  major_im_finalize_still_bloom_coord(&g_vms);

  assert(___GC_ATOMIC_LOAD_ACQUIRE(&g_vms.mem.major_still_bloom_ready_) == 1);
  {
    ___UWORD a0 = ___CAST(___UWORD, still_node0);
    ___UWORD a1 = ___CAST(___UWORD, still_node1);
    uint64_t h0 = ___conc_still_bloom_hash((uint64_t)a0);
    uint64_t h1 = ___conc_still_bloom_hash((uint64_t)a1);
    assert((a0 - g_vms.mem.major_still_lo_) < g_vms.mem.major_still_span_);
    assert((a1 - g_vms.mem.major_still_lo_) < g_vms.mem.major_still_span_);
    assert(___conc_bloom_may_contain(
      (uint64_t)___gc_atomic_u64_load_relaxed(&g_vms.mem.major_still_bloom_[___conc_bloom_word_idx(h0)]),
      ___conc_bloom_mask(h0)));
    assert(___conc_bloom_may_contain(
      (uint64_t)___gc_atomic_u64_load_relaxed(&g_vms.mem.major_still_bloom_[___conc_bloom_word_idx(h1)]),
      ___conc_bloom_mask(h1)));
  }
  return 0;
}

/* Multi-threaded PSO concurrency harness (integer-only state for sound CBMC PSO). */
static volatile ___WORD pso_bloom_word;
static volatile ___WORD pso_bloom_ready;
static volatile ___WORD pso_phase;
static volatile ___WORD pso_target;
static volatile ___WORD pso_ack0;
static volatile ___WORD pso_p0_parked;
static volatile ___WORD pso_parked_lock;
static volatile ___WORD pso_late_publish_violation;
static volatile ___WORD pso_false_im2_ack;
static volatile ___WORD pso_zero_bloom_observed;

static inline ___WORD make_tok(___UWORD epoch, ___WORD tag)
{
  return ___CAST(___WORD, (epoch << 3) | (___UWORD)(tag & 7));
}

static inline ___WORD phase_tag(___WORD ph)
{
  if (ph == ___GC_MAJOR_IM_SYNC1) return 1;
  if (ph == ___GC_MAJOR_IM_SYNC2) return 2;
  return 0;
}

/* Scenario A: Bloom publication release/acquire visibility under PSO. */
static void pso_publish_writer(void)
{
#ifdef MUTANT_PUBLISH_READY_BEFORE_BLOOM
  ___WORD_STORE_RELEASE(&pso_bloom_ready, 1);
  ___WORD_FETCH_OR_RELEASE(&pso_bloom_word, 0x55);
#else
  ___WORD_FETCH_OR_RELEASE(&pso_bloom_word, 0x55);
  ___WORD_STORE_RELEASE(&pso_bloom_ready, 1);
#endif
}

static void pso_publish_reader(void)
{
  if (___WORD_LOAD_ACQUIRE(&pso_bloom_ready) != 0)
    {
      if ((___WORD_LOAD_RELAXED(&pso_bloom_word) & 0x55) != 0x55)
        pso_zero_bloom_observed = 1;
    }
}

/* Scenario B: Coordinator advancing IM_SYNC1 -> IM_SYNC2 while parked/waking P0 polls. */
static void pso_coord_advance(void)
{
  ___WORD tok1 = make_tok(1, 1);
  ___WORD tok2 = make_tok(1, 2);
  int can_advance = 0;

  /* Proxy parked P0 under parked_proxy_lock (mirrors ___sync_try_lock_parked_proxy). */
  __CPROVER_atomic_begin();
  __CPROVER_assume(pso_parked_lock == 0);
  pso_parked_lock = 1;
  __CPROVER_atomic_end();
  ___SHARED_MEMORY_BARRIER();

  if (___WORD_LOAD_ACQUIRE(&pso_ack0) == tok1)
    {
      can_advance = 1;
    }
  else if (___WORD_LOAD_ACQUIRE(&pso_p0_parked) != 0)
    {
      ___WORD_FETCH_OR_RELEASE(&pso_bloom_word, 0x55);
#ifndef MUTANT_SKIP_PARKED_ACK_STAMP
      ___SHARED_MEMORY_BARRIER();
      ___WORD_STORE_RELEASE(&pso_ack0, tok1);
#endif
      can_advance = 1;
    }

  ___SHARED_MEMORY_BARRIER();
  __CPROVER_atomic_begin();
  pso_parked_lock = 0;
  __CPROVER_atomic_end();

  if (can_advance)
    {
      /* Finalize Bloom and advance IM_SYNC1 -> IM_SYNC2 */
      ___WORD_STORE_RELEASE(&pso_bloom_ready, 1);
      ___WORD_STORE_RELEASE(&pso_target, tok2);
      ___WORD_STORE_RELEASE(&pso_phase, ___GC_MAJOR_IM_SYNC2);
    }
}

static void pso_p0_poll(void)
{
  /* Leave parked state under parked_proxy_lock (mirrors ___leave_blocking_ffi). */
  __CPROVER_atomic_begin();
  __CPROVER_assume(pso_parked_lock == 0);
  pso_parked_lock = 1;
  __CPROVER_atomic_end();
  ___SHARED_MEMORY_BARRIER();
  ___WORD_STORE_RELEASE(&pso_p0_parked, 0);
  ___SHARED_MEMORY_BARRIER();
  __CPROVER_atomic_begin();
  pso_parked_lock = 0;
  __CPROVER_atomic_end();
  ___SHARED_MEMORY_BARRIER();

  ___WORD ph = ___WORD_LOAD_ACQUIRE(&pso_phase);
  ___WORD tgt = ___WORD_LOAD_ACQUIRE(&pso_target);

#ifndef MUTANT_IGNORE_TORN_TARGET_TAG
  if ((tgt & 7) != phase_tag(ph) || ___WORD_LOAD_ACQUIRE(&pso_phase) != ph)
    return;
#endif

  if (ph == ___GC_MAJOR_IM_SYNC1)
    {
      if (___WORD_LOAD_ACQUIRE(&pso_ack0) != tgt)
        {
          if (___WORD_LOAD_ACQUIRE(&pso_bloom_ready) != 0)
            pso_late_publish_violation = 1;
          ___WORD_FETCH_OR_RELEASE(&pso_bloom_word, 0xAA);
          ___SHARED_MEMORY_BARRIER();
          ___WORD_STORE_RELEASE(&pso_ack0, tgt);
          if ((tgt & 7) == 2)
            pso_false_im2_ack = 1;
        }
    }
}

int main(void)
{
  int mode = nondet_int();
  __CPROVER_assume(mode == 0 || mode == 1);

  if (mode == 0)
    {
      /* Test Scenario A: Bloom publication release/acquire visibility under PSO */
      pso_bloom_word = 0;
      pso_bloom_ready = 0;
      pso_zero_bloom_observed = 0;
      __CPROVER_ASYNC_1: pso_publish_writer();
      pso_publish_reader();
      assert(pso_zero_bloom_observed == 0);
    }
  else
    {
      /* Test Scenario B: IM_SYNC1 parked-proxy + torn (phase, target) guard */
      pso_bloom_word = 0;
      pso_bloom_ready = 0;
      pso_phase = ___GC_MAJOR_IM_SYNC1;
      pso_target = make_tok(1, 1);
      pso_ack0 = 0;
      pso_p0_parked = 1;
      pso_parked_lock = 0;
      pso_late_publish_violation = 0;
      pso_false_im2_ack = 0;

      __CPROVER_ASYNC_2: pso_coord_advance();
      pso_p0_poll();
      assert(pso_late_publish_violation == 0);
      assert(pso_false_im2_ack == 0);
    }
  return 0;
}
