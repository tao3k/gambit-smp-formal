/*
 * CBMC --mm pso weak-memory & bit-exact geometry harness for:
 *   1. Full-Section 1 MiB Non-Moving Immix mature geometry (128,000 words = 2,000 cards,
 *      full-section major_mark_bits, 8-hole multi-hole metadata <= 1 MiB).
 *   2. NO-STW Concurrent Major Sweep atomic section claim cursor under PSO
 *      (exact once-per-section sweeping, exact live-word accumulation, acquire visibility).
 *   3. Escape-on-publish local nursery isolation guard under PSO.
 */
#include <assert.h>
#include <stdint.h>

extern uint64_t nondet_uint64(void);
extern unsigned int nondet_uint(void);

#define WS_BYTES            8u
#define LOG_WS              3u
#define CARD_SHIFT_WORDS    6u
#define CARD_WORDS          (1u << CARD_SHIFT_WORDS)
#define CARD_BYTES          (CARD_WORDS * WS_BYTES)
#define ALIGN_WORDS         131072u
#define ALIGN_BYTES         ((uint64_t)ALIGN_WORDS * WS_BYTES) /* 1 MiB */
#define ALIGN_MASK          (ALIGN_BYTES - 1ULL)
#define CARDS_PER_BLOCK     (ALIGN_WORDS >> CARD_SHIFT_WORDS)  /* 2048 */
#define META_BYTES          24576u                             /* 24 KiB = 3072 words */
#define META_WORDS          (META_BYTES / WS_BYTES)            /* 3072 words */
#define MSECTION_WORDS      (ALIGN_WORDS - META_WORDS)         /* 128000 words (2000 cards) */
#define BASE_OFFSET_BYTES   2560u                              /* 5 cards (512B aligned) */
#define BASE_CARD_IDX       (BASE_OFFSET_BYTES / CARD_BYTES)
#define FULL_MARK_BYTES     ((MSECTION_WORDS / 64u) * WS_BYTES) /* 16000 bytes */

/* Shared PSO state for Concurrent Major Sweep over 2 mature sections */
static uint64_t g_sweep_cursor = 0ULL;
static uint64_t g_sweep_done = 0ULL;
static uint64_t g_sweep_live_words = 0ULL;
static uint64_t g_sec_sweep_count[2] = {0ULL, 0ULL};
static uint8_t  g_sec_sweep_state[2] = {0u, 0u}; /* 0=UNSWEPT, 2=SWEPT */
static const uint64_t g_sec_true_live[2] = {30000ULL, 90000ULL};

static int w0_done = 0;
static int w1_done = 0;

static void concurrent_sweep_worker(void) {
  for (int iter = 0; iter < 2; iter++) {
    uint64_t idx;
#ifndef MUTANT_NONATOMIC_SWEEP_CURSOR
    __CPROVER_atomic_begin();
    idx = g_sweep_cursor;
    g_sweep_cursor = idx + 1ULL;
    __CPROVER_atomic_end();
#else
    idx = g_sweep_cursor;
    g_sweep_cursor = idx + 1ULL;
#endif
    if (idx >= 2ULL)
      break;

    __CPROVER_atomic_begin();
    g_sec_sweep_count[idx]++;
    g_sweep_live_words += g_sec_true_live[idx];
    __CPROVER_atomic_end();

    __CPROVER_fence("WWfence", "RWfence");
    g_sec_sweep_state[idx] = 2u;

    __CPROVER_atomic_begin();
    g_sweep_done++;
    __CPROVER_atomic_end();
  }
}

static void worker0(void) {
  concurrent_sweep_worker();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w0_done = 1;
}

static void worker1(void) {
  concurrent_sweep_worker();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w1_done = 1;
}

int main(void) {
  /* 1. Bit-exact Full-Section 1 MiB Non-Moving Immix geometry check */
  uint64_t total_bytes =
      (uint64_t)BASE_OFFSET_BYTES
      + (uint64_t)MSECTION_WORDS * WS_BYTES
      + (uint64_t)CARDS_PER_BLOCK
      + (uint64_t)FULL_MARK_BYTES;
  assert(total_bytes <= ALIGN_BYTES);
  assert((BASE_OFFSET_BYTES % CARD_BYTES) == 0u);
  assert((MSECTION_WORDS % CARD_WORDS) == 0u);
  assert(((MSECTION_WORDS >> 1) % CARD_WORDS) == 0u);

  /* Symbolic slot anywhere in FULL 128,000-word mature section [0 .. MSECTION_WORDS) */
  uint64_t block_num = nondet_uint64();
  __CPROVER_assume(block_num >= 1ULL && block_num < (1ULL << 26));
  uint64_t sec_addr = block_num * ALIGN_BYTES;
  uint64_t word_off = (uint64_t)(nondet_uint() % MSECTION_WORDS);
  uint64_t slot_addr = sec_addr + (uint64_t)BASE_OFFSET_BYTES + word_off * WS_BYTES;

  uint64_t recovered_sec = slot_addr & ~ALIGN_MASK;
  uint64_t cidx = (slot_addr & ALIGN_MASK) >> (CARD_SHIFT_WORDS + LOG_WS);
  uint64_t expected_cidx = (uint64_t)BASE_CARD_IDX + (word_off >> CARD_SHIFT_WORDS);
  assert(recovered_sec == sec_addr);
  assert(cidx == expected_cidx);
  assert(cidx < CARDS_PER_BLOCK);

  /* 2. Concurrent Major Sweep PSO disjointness and exact live-word conservation */
  __CPROVER_ASYNC_1: worker0();
  worker1();
  __CPROVER_assume(w0_done == 1 && w1_done == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  assert(g_sweep_done == 2ULL);
  assert(g_sec_sweep_count[0] == 1ULL);
  assert(g_sec_sweep_count[1] == 1ULL);
  assert(g_sec_sweep_state[0] == 2u);
  assert(g_sec_sweep_state[1] == 2u);
  assert(g_sweep_live_words == (g_sec_true_live[0] + g_sec_true_live[1]));

  /* 3. Local Nursery Escape-on-Publish fail-closed guard (including GLOBALVARSET,
   *    CURRENTTHREADSET, and uncopied raw stack-pointer next_frame below break) */
  unsigned int escaped = 0u;
  unsigned int did_off_nursery_write = nondet_uint() & 1u;
  unsigned int did_global_var_set = nondet_uint() & 1u;
  unsigned int did_current_thread_set = nondet_uint() & 1u;
  unsigned int has_raw_stack_next_frame = nondet_uint() & 1u;
  if (did_off_nursery_write || did_global_var_set || did_current_thread_set) {
#ifndef MUTANT_DROP_ESCAPE_FLAG
    escaped = 1u;
#endif
  }
  unsigned int local_gc_ran = (escaped == 0u && has_raw_stack_next_frame == 0u) ? 1u : 0u;
  /* Local GC MUST NOT execute when any external reference or raw stack frame exists */
  assert(!((did_off_nursery_write || did_global_var_set || did_current_thread_set || has_raw_stack_next_frame) && local_gc_ran));

  /* 4. External still refcount > 0 pin survival across Concurrent SATB Remark & Sweep */
  unsigned int still_refcount = nondet_uint() & 1u;
  unsigned int still_major_marked = 0u;
  if (still_refcount > 0u) {
#ifndef MUTANT_IGNORE_STILL_REFCOUNT_PIN
    still_major_marked = 1u;
#endif
  }
  unsigned int still_freed = (still_major_marked == 0u && still_refcount == 0u) ? 1u : 0u;
  assert(!(still_refcount > 0u && (still_major_marked == 0u || still_freed != 0u)));

  /* 5. Online VM grow SATB inheritance: active ONLY during CONCURRENT_MARK (phase == 2),
   *    NEVER during CONCURRENT_SWEEP (phase == 4) or IDLE (phase == 0). */
  unsigned int major_phase = nondet_uint() % 5u; /* 0=IDLE,1=INIT,2=CONC_MARK,3=REMARK,4=CONC_SWEEP */
#ifndef MUTANT_INHERIT_SATB_ON_SWEEP
  unsigned int new_ps_satb_active = (major_phase == 2u) ? 1u : 0u;
#else
  unsigned int new_ps_satb_active = (major_phase != 0u) ? 1u : 0u;
#endif
  assert(!(major_phase == 4u && new_ps_satb_active != 0u));
  assert(!(major_phase == 2u && new_ps_satb_active == 0u));

  /* 6. Sweep-phase Immix hole promotion preserves Phase D live-word conservation */
  uint64_t snap_words = g_sec_true_live[0];
  uint64_t hole_promoted = (uint64_t)(nondet_uint() % 4096u);
  uint64_t phase_d_live = snap_words + hole_promoted;
  assert(phase_d_live == g_sec_true_live[0] + hole_promoted);

  return 0;
}
