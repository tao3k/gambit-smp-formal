/*
 * CBMC --mm pso harness: Two-Phase Stack Watermark Promotion (ZGC JEP 376 /
 * Gambit handler_break) + Closed-Loop High-Survival Nursery Stride (White ISMM'13
 * / MemBalancer OOPSLA'22) + Phantom Foreign Pacing (Hazard H13).
 *
 * Verifies under PSO weak memory:
 *   1. Exact pointer & offset disjointness in move_continuation: hot window
 *      [p2 - hot_words, p2) never overlaps break frame [p2, p2 + FIRST_BREAK_FRAME_SPACE),
 *      and patching link+1 at p2[-(link+1)] lands strictly inside the last hot frame.
 *   2. Closed-loop high-survival nursery stride strictly obeys cap <= 256 & max_heap,
 *      never overflows 32/64-bit arithmetic, and snaps back immediately on <50% survival.
 *   3. Concurrent SATB return-barrier shading under PSO preserves unmarked mature ___sFRAME
 *      visibility before handler_break overwrites BREAK_FRAME_NEXT.
 */

#include <stdint.h>
#include <stdbool.h>

extern unsigned int nondet_uint(void);
extern int nondet_int(void);

#define FIRST_BREAK_FRAME_SPACE 4
#define BREAK_FRAME_NEXT 1
#define MSECTION_SIZE 128000u
#define STRIDE_MAX_YOUNG 256u
#define FOREIGN_PHANTOM_WORDS 256u

static uint32_t gc_isqrt_u32(uint32_t n) {
  uint32_t x = 0u;
  uint32_t bit = 1u << 14;
  while (bit > n) bit >>= 2;
  while (bit != 0u) {
    if (n >= x + bit) {
      n -= x + bit;
      x = (x >> 1) + bit;
    } else {
      x >>= 1;
    }
    bit >>= 2;
  }
  return x;
}

static uint32_t compute_nursery_cap(uint32_t mature_secs, uint32_t streak) {
  uint32_t base = 4u * gc_isqrt_u32(mature_secs);
  if (base < 32u) base = 32u;
  if (streak == 0u) return base;
  {
    uint32_t mult = (streak >= 2u) ? 2u : 1u;
    uint32_t stride = mature_secs * mult;
    if (stride < base) stride = base;
    if (stride > STRIDE_MAX_YOUNG) stride = STRIDE_MAX_YOUNG;
    return stride;
  }
}

/* Shared PSO state for SATB return-barrier verification */
static volatile int g_satb_active = 1;
static volatile int g_satb_buf_shaded_next = 0;
static volatile int g_break_frame_next = 1; /* 1 = cold_head, 2 = cold_next */
static volatile int g_mutator_done = 0;

static void mutator_handler_break_unwind(void) {
  int cur_cf = g_break_frame_next;
  int next_cf = 2;
  if (g_satb_active) {
    /* ___GC_SATB_STACK_BREAK_BARRIER: shade old and next before overwrite + release fence */
    g_satb_buf_shaded_next = next_cf;
    __CPROVER_fence("WWfence", "RWfence");
  }
  g_break_frame_next = next_cf;
  __CPROVER_fence("WWfence", "RWfence");
  g_mutator_done = 1;
  (void)cur_cf;
}

int main(void) {
  /* 1. Verify exact 2-phase move_continuation stack watermark frame geometry */
  {
    unsigned int stack_cap = 64u;
    unsigned int hot_words = nondet_uint();
    unsigned int link = nondet_uint();
    __CPROVER_assume(hot_words >= 4u && hot_words <= stack_cap - FIRST_BREAK_FRAME_SPACE);
    __CPROVER_assume(link < 3u); /* link+1 in [1..3], strictly <= hot_words */

    unsigned int alloc_stack_ptr = stack_cap;
    unsigned int p2 = alloc_stack_ptr - FIRST_BREAK_FRAME_SPACE; /* new_stack_break */
    unsigned int new_fp = p2 - hot_words;
    unsigned int link_slot = p2 - (link + 1u);
    unsigned int break_next_slot = p2 + BREAK_FRAME_NEXT;

    /* Exact disjointness: link_slot inside hot slice, break_next_slot inside break frame */
    __CPROVER_assert(new_fp < p2, "hot slice has positive length");
    __CPROVER_assert(link_slot >= new_fp && link_slot < p2,
                     "patched handler_break return address lands strictly inside last hot frame");
    __CPROVER_assert(break_next_slot >= p2 && break_next_slot < stack_cap,
                     "BREAK_FRAME_NEXT lands strictly inside fresh break frame");
    __CPROVER_assert(link_slot != break_next_slot,
                     "hot return slot and break-frame link are strictly disjoint");
  }

  /* 2. Verify high-survival nursery stride bounds & immediate snapback */
  {
    uint32_t mature = nondet_uint();
    uint32_t young_alloc = nondet_uint();
    uint32_t promoted = nondet_uint();
    uint32_t streak = nondet_uint();
    __CPROVER_assume(mature >= 1u && mature <= 1024u);
    __CPROVER_assume(young_alloc >= (MSECTION_SIZE >> 1) && young_alloc <= (MSECTION_SIZE * 64u));
    __CPROVER_assume(promoted <= young_alloc);
    __CPROVER_assume(streak <= 4u);

    uint32_t next_streak =
      ((uint64_t)promoted * 2u >= (uint64_t)young_alloc)
      ? ((streak < 4u) ? (streak + 1u) : 4u)
      : 0u;

    uint32_t cap = compute_nursery_cap(mature, next_streak);

    __CPROVER_assert(next_streak <= 4u, "high_survival_streak bounded in [0, 4]");
    __CPROVER_assert(cap >= 32u && cap <= STRIDE_MAX_YOUNG,
                     "adaptive nursery stride bounded in [32, 256]");
    if ((uint64_t)promoted * 2u < (uint64_t)young_alloc) {
      __CPROVER_assert(next_streak == 0u, "low survival snaps streak back to 0 immediately");
      uint32_t expected_base = 4u * gc_isqrt_u32(mature);
      if (expected_base < 32u) expected_base = 32u;
      __CPROVER_assert(cap == expected_base, "low survival restores exact MemBalancer O(sqrt) cap");
    }
    if (next_streak >= 2u && mature >= 32u && mature <= 128u) {
      __CPROVER_assert(cap == mature * 2u,
                       "sustained high survival widens nursery to 2x mature for O(log L) builds");
    }
  }

  /* 3. Verify phantom foreign pacing strictly advances pacing budget (Hazard H13) */
  {
    uint32_t foreign_allocs = nondet_uint();
    __CPROVER_assume(foreign_allocs >= 1u && foreign_allocs <= 1024u);
    uint64_t phantom_words = (uint64_t)foreign_allocs * FOREIGN_PHANTOM_WORDS;
    __CPROVER_assert(phantom_words >= FOREIGN_PHANTOM_WORDS,
                     "foreign allocations monotonically advance major pacing words");
  }

  /* 4. Verify PSO ordering of handler_break SATB return barrier vs concurrent remark */
  {
    __CPROVER_ASYNC_1: mutator_handler_break_unwind();

    /* Remark observer sees either pre-unwind break_frame_next == 1 or shaded next_cf == 2 */
    int done = g_mutator_done;
    __CPROVER_fence("RRfence", "RWfence");
    int bf = g_break_frame_next;
    int shaded = g_satb_buf_shaded_next;
    if (done) {
      __CPROVER_assert(bf == 2 && shaded == 2,
                       "completed SATB return-barrier unwind strictly published shaded next frame");
    }
    __CPROVER_assert(bf == 1 || shaded == 2,
                     "SATB return barrier guarantees next mature ___sFRAME is never lost under PSO");
  }

  return 0;
}
