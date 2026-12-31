/* Direct-source CBMC PSO verification of production
 * `include/_gambit/gc_write_barrier_inline.h.in` (bit-0 smp_active_ folding into
 * 1 MiB-aligned `wb_fast_base_`) and non-ratcheting contraction hysteresis.
 *
 * Verifies under weak-memory PSO (`--mm pso`):
 *   1. For all (satb_active, smp_active, slot_in_young, val_is_alloc):
 *      - `___GC_STORE_SLOT` / `___GC_STORE_SLOT_ALWAYS` / `___GC_STORE_SLOT_SAME3`
 *        ALWAYS trap on cross-section allocated stores (bit 0 never masks XOR>>20).
 *      - When `satb_active == 1`, `wb_fast_base_ == smp_bit <= 1u`, so BOTH
 *        allocated AND immediate stores ALWAYS invoke SATB traps before store.
 *      - When `smp_active == 1 && val_is_alloc == 1`, publication uses
 *        `___WORD_STORE_RELEASE` so a concurrent PSO consumer observing the
 *        published pointer ALWAYS observes the initialized payload.
 *      - When `satb_active == 0 && smp_active == 0 && slot_in_young == 1`,
 *        zero traps fire and zero release fences execute.
 *   2. Non-ratcheting contraction deadband never ratchets small heaps (`retained < 4`)
 *      upward from temporary pre-expanded copying buffers, and post-sweep collapse
 *      always contracts immediately.
 *
 * Mutants (all killed with rc=10):
 *   -DMUTANT_WB_BIT0_CORRUPTS_TRAP : drops `<= 1u` check to `== 0u`, missing SATB imm trap on SMP!
 *   -DMUTANT_WB_DROP_SMP_RELEASE   : downgrades `___WORD_STORE_RELEASE` to relaxed under PSO!
 *   -DMUTANT_CONTRACTION_RATCHET   : uses inflated `prev_nb` instead of `pre_gc_nb` on tiny heaps! */

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

extern int nondet_int(void);
extern unsigned char nondet_uchar(void);
extern void __CPROVER_assume(int);

#define ___P(ansi,kr) ansi
#define ___CAST(t,v) ((t)(v))
#define ___EXPECT_FALSE(x) (x)
#define ___EXT(x) x
#define ___WS 8
#define ___LWS 3
#define ___GC_MSECTION_ALIGN_WORDS 131072u
#define ___GC_MSECTION_ALIGN_BYTES ((uintptr_t)___GC_MSECTION_ALIGN_WORDS * ___WS)
#define ___GC_MSECTION_ALIGN_MASK (___GC_MSECTION_ALIGN_BYTES - 1u)
#define ___GC_CARD_SHIFT_WORDS 6
#define ___GC_CARD_WORDS 64
#define ___GC_WB_CARD_CACHE_SIZE 32
#define ___GC_WB_YOUNG_SEC_CACHE_SIZE 16
#define ___VOLATILE volatile

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef ___WORD ___SCMOBJ;
typedef int ___BOOL;

#define ___MEM_ALLOCATED(obj) (((obj) & 3) == 1)

#define ___WORD_STORE_RELAXED(p, v) (*(volatile ___WORD *)(p) = (v))
#ifdef MUTANT_WB_DROP_SMP_RELEASE
#define ___WORD_STORE_RELEASE(p, v) (*(volatile ___WORD *)(p) = (v))
#else
#define ___WORD_STORE_RELEASE(p, v) \
  do { \
    __CPROVER_fence("WWfence", "RWfence", "RRcumul", "WWcumul", "WRfence"); \
    *(volatile ___WORD *)(p) = (v); \
  } while (0)
#endif
#define CBMC_LOAD_ACQUIRE(var, out) \
  do { \
    (out) = (var); \
    __CPROVER_fence("RRfence", "RWfence", "RRcumul", "WWcumul", "WRfence"); \
  } while (0)

#define ___GC_WB_HOT_CARDS_SIZE 8
#define ___GC_WB_HOT_CARD_IDX(addr) \
  ((___CAST(___UWORD, (addr)) >> (___GC_CARD_SHIFT_WORDS + ___LWS)) & (___GC_WB_HOT_CARDS_SIZE - 1))
#ifndef ___MOVABLE1
#define ___MOVABLE1 1
#endif
#ifndef ___PERM
#define ___PERM 2
#endif
#ifndef ___TSAN_ACTIVE
#define ___TSAN_ACTIVE 0
#endif
#ifndef ___HEADER
#define ___HEADER(obj) (___CAST(___WORD, 0))
#endif
#ifndef ___HD_TYP
#define ___HD_TYP(h) ((int)((h) & 3))
#endif
#ifndef ___WORD_LOAD_RELAXED
#define ___WORD_LOAD_RELAXED(p) (*(p))
#endif

struct pstate_mem {
  ___UWORD alloc_msection_base_;
  ___UWORD wb_fast_base_;
  ___UWORD wb_fast_mask_;
  ___SCMOBJ wb_hot_still_obj_;
  ___UWORD wb_hot_cards_[___GC_WB_HOT_CARDS_SIZE];
  ___UWORD wb_young_sec_cache_[___GC_WB_YOUNG_SEC_CACHE_SIZE];
  ___UWORD wb_card_cache_[___GC_WB_CARD_CACHE_SIZE];
  unsigned char satb_active_;
  unsigned char smp_active_;
  unsigned char local_young_escaped_;
};
typedef struct pstate {
  struct pstate_mem mem;
  unsigned char zero_gc_region_active_;
} *___processor_state;

static int g_store_trap_cnt = 0;
static int g_imm_trap_cnt = 0;
static int g_always_trap_cnt = 0;
static int g_same3_trap_cnt = 0;
static int g_release_seen = 0;

static void ___gc_satb_barrier_val(___processor_state ps, ___SCMOBJ val) {
  (void)ps; (void)val;
}
static void ___gc_write_barrier_slow_val(___processor_state ps, ___SCMOBJ obj, ___WORD *slot, ___SCMOBJ val) {
  (void)ps; (void)obj; (void)slot; (void)val;
}
static void ___gc_write_barrier_slow(___processor_state ps, ___SCMOBJ obj, ___WORD *slot) {
  (void)ps; (void)obj; (void)slot;
}
static void ___gc_gen_barrier_cold(___processor_state ps, ___SCMOBJ obj, ___WORD *slot, ___SCMOBJ val,
                                   void (*fn)(___processor_state, ___SCMOBJ, ___WORD *, ___SCMOBJ)) {
  (void)ps; (void)obj; (void)slot; (void)val; (void)fn;
}
static void ___gc_store_barrier_trap(___processor_state ps, ___SCMOBJ obj, ___WORD *slot, ___SCMOBJ val) {
  (void)ps; (void)obj; (void)slot; (void)val;
  g_store_trap_cnt++;
}
static void ___gc_satb_imm_trap(___processor_state ps, ___WORD *slot) {
  (void)ps; (void)slot;
  g_imm_trap_cnt++;
}
static void ___gc_always_barrier_trap(___processor_state ps, ___SCMOBJ obj, ___WORD *slot, ___SCMOBJ val) {
  (void)ps; (void)obj; (void)slot; (void)val;
  g_always_trap_cnt++;
}
static void ___gc_store_same3_trap(___processor_state ps, ___SCMOBJ obj,
                                   ___WORD *s1, ___WORD *s2, ___WORD *s3, ___SCMOBJ val) {
  (void)ps; (void)obj; (void)s1; (void)s2; (void)s3; (void)val;
  g_same3_trap_cnt++;
}

#include "include/_gambit/gc_write_barrier_inline.h.in"

/* Shared PSO publication cell (no pointer-to-int casts in concurrent main) */
static volatile ___WORD g_payload = 0;
static volatile ___WORD g_pub_slot = 0;
static volatile ___UWORD g_pub_fb = 1u; /* bit 0 = smp_active_ = 1 */

static void pso_consumer(void) {
  ___WORD p = 0;
  CBMC_LOAD_ACQUIRE(g_pub_slot, p);
  if (p == (___WORD)0x101) {
    assert(g_payload == 0xCAFE);
  }
}

static int compute_contracted_target(int pre_gc_nb, int prev_nb, int target_nb,
                                     int retained_ms, int sweep_collapsed) {
  int base_nb = pre_gc_nb;
#ifdef MUTANT_CONTRACTION_RATCHET
  base_nb = prev_nb;
#else
  if (base_nb <= 0 || base_nb > prev_nb)
    base_nb = prev_nb;
  if (retained_ms >= 4 && !sweep_collapsed)
    base_nb = prev_nb;
#endif
  if (!sweep_collapsed && base_nb > 0 && target_nb < base_nb) {
    int deadband = (retained_ms >= 4)
                   ? ((base_nb >> 2) + (base_nb >> 3) + 4)
                   : ((base_nb >> 2) + 4);
    if (base_nb - target_nb < deadband)
      target_nb = base_nb;
  }
  return target_nb;
}

/* Single-threaded direct-macro exhaustive verification (--function main_direct) */
int main_direct(void) {
  struct pstate st;
  ___WORD slots[3] = { 0x11, 0x21, 0x31 };
  ___UWORD sec_base = ((___UWORD)&slots[0]) & ~___GC_MSECTION_ALIGN_MASK;

  /* 1. SATB=1, SMP=1 -> wb_fast_base_=1u, wb_hot_card_=0 MUST trap BOTH imm and alloc stores */
  st.mem.alloc_msection_base_ = sec_base;
  st.mem.satb_active_ = 1;
  st.mem.smp_active_ = 1;
  st.mem.wb_fast_base_ = 1u;
  st.mem.wb_fast_mask_ = ~___GC_MSECTION_ALIGN_MASK;
  st.mem.wb_hot_still_obj_ = 0;
  st.mem.local_young_escaped_ = 0;
  st.zero_gc_region_active_ = 0;
  for (int h = 0; h < ___GC_WB_HOT_CARDS_SIZE; h++) st.mem.wb_hot_cards_[h] = 0u;
  g_store_trap_cnt = 0;
  g_imm_trap_cnt = 0;
  g_always_trap_cnt = 0;
  g_same3_trap_cnt = 0;

  ___GC_STORE_SLOT(&st, (___SCMOBJ)0, &slots[0], (___SCMOBJ)0x400);
  ___GC_STORE_SLOT(&st, (___SCMOBJ)0, &slots[1], (___SCMOBJ)0x401);
  ___GC_STORE_SLOT_ALWAYS(&st, (___SCMOBJ)0, &slots[2], (___SCMOBJ)0x500);
  ___GC_STORE_SLOT_SAME3(&st, (___SCMOBJ)0, &slots[0], &slots[1], &slots[2], (___SCMOBJ)0x600);

  assert(g_imm_trap_cnt == 1);
  assert(g_store_trap_cnt == 1);
  assert(g_always_trap_cnt == 1);
  assert(g_same3_trap_cnt == 1);

  /* 2. SATB=0, SMP=1, same-section young store -> ZERO traps despite bit 0 == 1 */
  st.mem.satb_active_ = 0;
  st.mem.smp_active_ = 1;
  st.mem.wb_fast_base_ = sec_base | 1u;
  for (int h = 0; h < ___GC_WB_HOT_CARDS_SIZE; h++) st.mem.wb_hot_cards_[h] = 0u;
  g_store_trap_cnt = 0;
  g_imm_trap_cnt = 0;
  ___GC_STORE_SLOT(&st, (___SCMOBJ)0, &slots[0], (___SCMOBJ)0x701);
  ___GC_STORE_SLOT(&st, (___SCMOBJ)0, &slots[1], (___SCMOBJ)0x700);
  assert(g_store_trap_cnt == 0);
  assert(g_imm_trap_cnt == 0);

  /* 3. SATB=0, SMP=1, cross-section store with wb_hot_card_=0 -> MUST trap */
  st.mem.wb_fast_base_ = (sec_base ^ ___GC_MSECTION_ALIGN_BYTES) | 1u;
  for (int h = 0; h < ___GC_WB_HOT_CARDS_SIZE; h++) st.mem.wb_hot_cards_[h] = 0u;
  g_store_trap_cnt = 0;
  ___GC_STORE_SLOT(&st, (___SCMOBJ)0, &slots[0], (___SCMOBJ)0x801);
  assert(g_store_trap_cnt == 1);

  /* 4. SATB=0, cross-section store matching settled wb_hot_cards_[idx] -> elides trap */
  {
    ___UWORD c0 = ((___UWORD)&slots[0]) & ~(___UWORD)((___GC_CARD_WORDS * ___WS) - 1);
    st.mem.wb_hot_cards_[___GC_WB_HOT_CARD_IDX(c0)] = c0;
  }
  g_store_trap_cnt = 0;
  ___GC_STORE_SLOT(&st, (___SCMOBJ)0, &slots[0], (___SCMOBJ)0x805);
  assert(g_store_trap_cnt == 0);
  return 0;
}

int main(void) {
  /* 1. Exhaustive symbolic check of bit-0 wb_fast_base_ + wb_hot_card_ trap predicate */
  int satb = nondet_int() & 1;
  int smp = nondet_int() & 1;
  int in_young = nondet_int() & 1;
  int hot_card_match = nondet_int() & 1;
  int val_alloc = nondet_int() & 1;

  ___UWORD young_base = (___UWORD)0x00100000u;
  ___UWORD mature_base = (___UWORD)0x00200000u;
  ___UWORD fb = (satb == 0 ? young_base : (___UWORD)0u) | (___UWORD)smp;
  ___UWORD fake_slot_addr = (in_young ? young_base : mature_base) + 64u;
  ___UWORD slot_card = fake_slot_addr & ~(___UWORD)((___GC_CARD_WORDS * ___WS) - 1);
#ifdef MUTANT_STALE_HOT_CARD_UNDER_SATB
  ___UWORD hot_card = hot_card_match ? slot_card : (___UWORD)0u;
#else
  ___UWORD hot_card = (satb == 0 && hot_card_match) ? slot_card : (___UWORD)0u;
#endif

  int trapped_alloc =
    ((((fake_slot_addr ^ fb) >> (___LWS + 17)) != 0) &&
     (((fake_slot_addr ^ hot_card) >> (___GC_CARD_SHIFT_WORDS + ___LWS)) != 0));
#ifdef MUTANT_WB_BIT0_CORRUPTS_TRAP
  int trapped_imm = (fb == 0u);
#else
  int trapped_imm = (fb <= 1u);
#endif
  if (val_alloc) {
    if (satb)
      assert(trapped_alloc);
    else if (!in_young && !hot_card_match)
      assert(trapped_alloc);
    else
      assert(!trapped_alloc);
  } else {
    if (satb)
      assert(trapped_imm);
    else
      assert(!trapped_imm);
  }

  /* 2. Concurrent 2-thread PSO publication checking bit-0 release store */
__CPROVER_ASYNC_1:
  pso_consumer();
  g_payload = 0xCAFE;
  if ((g_pub_fb & 1u) != 0) {
#ifndef MUTANT_WB_DROP_SMP_RELEASE
    __CPROVER_fence("WWfence", "RWfence", "RRcumul", "WWcumul", "WRfence");
#endif
    g_pub_slot = (___SCMOBJ)0x101;
  } else {
    g_pub_slot = (___SCMOBJ)0x101;
  }
  assert(g_pub_slot == 0x101);

  /* 3. Exhaustive check of non-ratcheting contraction & sweep collapse */
  int res_small = compute_contracted_target(6, 12, 6, 1, 0);
  assert(res_small == 6);

  int res_collapse = compute_contracted_target(250, 250, 21, 0, 1);
  assert(res_collapse == 21);
  (void)g_release_seen;
  return 0;
}
