/*
 * CBMC --mm pso weak-memory & bit-exact alignment contract harness for
 * Paper Prototype A:
 *   1 MiB self-aligned ___msection + inline atomic byte card table +
 *   inline ___STILL_MARK dirty-bit elision.
 *
 * Safe mode: MUST PASS under `cbmc --mm pso`.
 * Mutants (-DMUTANT_SKIP_CARD_DIRTY_ANY, -DMUTANT_SKIP_STILL_CAS,
 *          -DMUTANT_DROP_RELEASE_FENCE): MUST FAIL under `cbmc --mm pso`.
 */
#include <assert.h>
#include <stdint.h>

extern uint64_t nondet_uint64(void);
extern unsigned int nondet_uint(void);

#define WS_BYTES            8u
#define LOG_WS              3u
#define CARD_SHIFT_WORDS    6u
#define CARD_WORDS          (1u << CARD_SHIFT_WORDS)
#define CARD_BYTES          (CARD_WORDS * WS_BYTES)            /* 512 bytes */
#define ALIGN_WORDS         131072u                            /* 1 << 17 words */
#define ALIGN_BYTES         ((uint64_t)ALIGN_WORDS * WS_BYTES) /* 1 MiB */
#define ALIGN_MASK          (ALIGN_BYTES - 1ULL)
#define CARDS_PER_BLOCK     (ALIGN_WORDS >> CARD_SHIFT_WORDS)  /* 2048 */
#define META_BYTES          16384u                             /* 32 cards = 2048 words */
#define META_WORDS          (META_BYTES / WS_BYTES)            /* 2048 words */
#define MSECTION_WORDS      (ALIGN_WORDS - META_WORDS)         /* 129024 words */
#define HALF_WORDS          (MSECTION_WORDS >> 1)              /* 64512 words = 1008 cards */
#define BASE_OFFSET_BYTES   2560u                              /* 5 cards (512B aligned) */
#define BASE_CARD_IDX       (BASE_OFFSET_BYTES / CARD_BYTES)   /* 5 */

#define STILL_YOUNG_CLEAN   0ULL
#define STILL_MATURE_CLEAN  1ULL
#define STILL_MATURE_DIRTY  2ULL
#define STILL_MAJOR_BIT     4ULL

/* Shared state under PSO store-buffer reordering */
static uint8_t g_card_byte_0 = 0u;
static uint8_t g_card_byte_1 = 0u;
static uint8_t g_card_byte_2 = 0u;
static uint64_t g_card_dirty_any = 0ULL;

static uint64_t g_still_mark = STILL_MATURE_CLEAN;
static uint64_t g_still_dirty_any = 0ULL;
static uint64_t g_still_hint_count = 0ULL;

static int t1_done = 0;
static int t2_done = 0;
static int t3_done = 0;
static int obs_card_violation = 0;
static int obs_still_violation = 0;

static void release_fence(void) {
#ifndef MUTANT_DROP_RELEASE_FENCE
  __CPROVER_fence("WWfence", "RWfence");
#endif
}

static void acquire_fence(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

static void full_stw_handshake_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static void inline_card_barrier_1(void) {
  if (g_card_byte_1 == 0u) {
    release_fence();
    g_card_byte_1 = 1u;
#ifndef MUTANT_SKIP_CARD_DIRTY_ANY
    if (g_card_dirty_any == 0ULL) {
      release_fence();
      g_card_dirty_any = 1ULL;
    }
#endif
  }
}

static void inline_card_barrier_2(void) {
  if (g_card_byte_2 == 0u) {
    release_fence();
    g_card_byte_2 = 1u;
#ifndef MUTANT_SKIP_CARD_DIRTY_ANY
    if (g_card_dirty_any == 0ULL) {
      release_fence();
      g_card_dirty_any = 1ULL;
    }
#endif
  }
}

static void inline_still_barrier(void) {
  uint64_t cur = g_still_mark;
  if ((cur & 3ULL) == STILL_MATURE_CLEAN) {
#ifndef MUTANT_SKIP_STILL_CAS
    int won = 0;
    __CPROVER_atomic_begin();
    if ((g_still_mark & 3ULL) == STILL_MATURE_CLEAN) {
      g_still_mark = (g_still_mark & ~3ULL) | STILL_MATURE_DIRTY;
      won = 1;
    }
    __CPROVER_atomic_end();
    if (won) {
      __CPROVER_atomic_begin();
      g_still_hint_count++;
      __CPROVER_atomic_end();
      release_fence();
      g_still_dirty_any = 1ULL;
    }
#endif
  }
}

static void mutator_t1(void) {
  inline_card_barrier_1();
  /* Repeated hit on already-dirty card takes zero-write fast path */
  inline_card_barrier_1();
  inline_still_barrier();
  full_stw_handshake_fence();
  t1_done = 1;
}

static void mutator_t2(void) {
  inline_card_barrier_2();
  inline_still_barrier();
  full_stw_handshake_fence();
  t2_done = 1;
}

static void concurrent_satb_marker_t3(void) {
  /* Concurrent SATB marker sets orthogonal bit 2 (STILL_MAJOR_BIT) atomically */
  __CPROVER_atomic_begin();
  g_still_mark |= STILL_MAJOR_BIT;
  __CPROVER_atomic_end();
  full_stw_handshake_fence();
  t3_done = 1;
}

static void concurrent_observer_t4(void) {
  /* Lock-free PSO observer verifying release/acquire publication order:
   * observing card_dirty_any==1 MUST imply at least one dirty card byte is visible,
   * and observing still_dirty_any==1 MUST imply STILL_MATURE_DIRTY is visible. */
  if (g_card_dirty_any == 1ULL) {
    acquire_fence();
    if (g_card_byte_1 == 0u && g_card_byte_2 == 0u)
      obs_card_violation = 1;
  }
  if (g_still_dirty_any == 1ULL) {
    acquire_fence();
    if ((g_still_mark & 3ULL) != STILL_MATURE_DIRTY)
      obs_still_violation = 1;
  }
}

int main(void) {
  /* 1. Bit-exact 1 MiB alignment, total footprint <= 1 MiB, and card-index bijection */
  uint64_t total_bytes =
      (uint64_t)BASE_OFFSET_BYTES
      + (uint64_t)MSECTION_WORDS * WS_BYTES
      + (uint64_t)CARDS_PER_BLOCK                          /* card_starts */
      + (uint64_t)(ALIGN_WORDS / (2u * 64u)) * WS_BYTES;   /* major_mark_bits */
  assert(total_bytes <= ALIGN_BYTES);
  assert((BASE_OFFSET_BYTES % CARD_BYTES) == 0u);
  assert((HALF_WORDS % CARD_WORDS) == 0u);

  uint64_t block_num = nondet_uint64();
  __CPROVER_assume(block_num >= 1ULL && block_num < (1ULL << 26));
  uint64_t sec_addr = block_num * ALIGN_BYTES;
  assert((sec_addr & ALIGN_MASK) == 0ULL);

  unsigned int half_sel = nondet_uint() & 1u;
  uint64_t active_off = half_sel ? (uint64_t)HALF_WORDS : 0ULL;
  uint64_t word_off = (uint64_t)(nondet_uint() % HALF_WORDS);

  uint64_t half_base = sec_addr + (uint64_t)BASE_OFFSET_BYTES + active_off * WS_BYTES;
  uint64_t slot_addr = half_base + word_off * WS_BYTES;

  uint64_t recovered_sec = slot_addr & ~ALIGN_MASK;
  uint64_t cidx = (slot_addr & ALIGN_MASK) >> (CARD_SHIFT_WORDS + LOG_WS);
  uint64_t expected_cidx = (uint64_t)BASE_CARD_IDX
                         + (active_off >> CARD_SHIFT_WORDS)
                         + (word_off >> CARD_SHIFT_WORDS);
  uint64_t in_card = (slot_addr >> LOG_WS) & (CARD_WORDS - 1u);

  assert(recovered_sec == sec_addr);
  assert(cidx == expected_cidx);
  assert(cidx < CARDS_PER_BLOCK);
  assert(in_card == (word_off & (CARD_WORDS - 1u)));

  uint64_t card_lo = recovered_sec + (cidx << (CARD_SHIFT_WORDS + LOG_WS));
  assert(card_lo <= slot_addr && slot_addr < card_lo + CARD_BYTES);
  assert(card_lo + in_card * WS_BYTES == slot_addr);

  /* 2 & 3. PSO multi-core byte card marking + concurrent ___STILL_MARK CAS + SATB bit */
  __CPROVER_ASYNC_1: mutator_t1();
  __CPROVER_ASYNC_2: mutator_t2();
  __CPROVER_ASYNC_3: concurrent_satb_marker_t3();
  concurrent_observer_t4();

  /* STW GC safepoint rendezvous models full handshake before Minor GC scan */
  __CPROVER_assume(t1_done == 1 && t2_done == 1 && t3_done == 1);
  full_stw_handshake_fence();

  /* Concurrent release/acquire observer MUST NEVER see dirty_any==1 before card/still bit */
  assert(obs_card_violation == 0);
  assert(obs_still_violation == 0);

  /* If Minor GC observes card_dirty_any == 1, it MUST see BOTH dirty card bytes */
  assert(g_card_dirty_any == 1ULL);
  assert(g_card_byte_1 == 1u);
  assert(g_card_byte_2 == 1u);
  assert(g_card_byte_0 == 0u);

  /* Concurrent ___STILL_MARK CAS + orthogonal SATB bit 2 MUST preserve both bits
   * and enqueue the still object into still hints exactly once! */
  assert(g_still_dirty_any == 1ULL);
  assert((g_still_mark & 3ULL) == STILL_MATURE_DIRTY);
  assert((g_still_mark & STILL_MAJOR_BIT) == STILL_MAJOR_BIT);
  assert(g_still_hint_count == 1ULL);

  return 0;
}
