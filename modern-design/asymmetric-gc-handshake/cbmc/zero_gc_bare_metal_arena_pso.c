/*
 * CBMC Weak-Memory PSO (--mm pso) Harness for Freestanding Static-Arena
 * C99 Runtime Header (`gambit_zgc_bare.h` — `-target c99-zero-gc`).
 *
 * Models general freestanding static-arena execution (bare-metal, HFT kernel,
 * DSP, embedded control, or RTOS integration):
 *   1. Overflow-safe static arena bump allocation + 8-byte alignment rounding.
 *   2. Typed fixed-slice bounds checks (`zgc_f64_slice_t` / `zgc_u8_slice_t`).
 *   3. Signed 64-bit wraparound arithmetic via `uint64_t` (zero C99 signed UB).
 *   4. Scenario Case (RTOS/Interrupt Handoff): single-producer ISR -> consumer
 *      task lock-free handoff over static memory under PSO (`release`/`acquire`).
 *
 * 6 Negative Mutants (all MUST fail under `--mm pso`, rc=10):
 *   - MUTANT_BARE_SKIP_ALIGN_CAP_CHECK
 *   - MUTANT_BARE_SIZE_WRAP_OVERFLOW
 *   - MUTANT_BARE_SLICE_OOB_NO_CHECK
 *   - MUTANT_BARE_SKIP_WATERMARK_RESTORE
 *   - MUTANT_BARE_DROP_ISR_RELEASE_FENCE
 *   - MUTANT_BARE_DROP_DEKKER_WR_FENCE
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>

extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_release(void) { __CPROVER_fence("WWfence", "RWfence"); }
static inline void fence_acquire(void) { __CPROVER_fence("RRfence", "RWfence"); }
static inline void fence_seqcst(void)  { __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence"); }

static size_t g_arena_cap = 64u;
static size_t g_arena_hp  = 0u;
static uint32_t g_slice[4] = {0u, 0u, 0u, 0u};

static int bare_arena_alloc(size_t nbytes) {
#ifdef MUTANT_BARE_SIZE_WRAP_OVERFLOW
  size_t aligned = (nbytes + 7u) & ~(size_t)7u;
  if (g_arena_hp + aligned > g_arena_cap)
    return 0;
#elif defined(MUTANT_BARE_SKIP_ALIGN_CAP_CHECK)
  if (nbytes > g_arena_cap - g_arena_hp)
    return 0;
  size_t aligned = (nbytes + 7u) & ~(size_t)7u;
#else
  if (nbytes > g_arena_cap)
    return 0;
  size_t rem = nbytes & 7u;
  size_t pad = rem ? (8u - rem) : 0u;
  if (pad > g_arena_cap - nbytes)
    return 0;
  size_t aligned = nbytes + pad;
  if (aligned > g_arena_cap - g_arena_hp)
    return 0;
#endif
  g_arena_hp += aligned;
  return 1;
}

static int bare_slice_write_u32(size_t idx, uint32_t val) {
#ifdef MUTANT_BARE_SLICE_OOB_NO_CHECK
  g_slice[idx] = val;
  return 1;
#else
  if (idx >= 4u)
    return 0;
  g_slice[idx] = val;
  return 1;
#endif
}

/* Overflow-free two's-complement 64-bit add matching Scheme unboxed s64 */
static inline int64_t bare_s64_add_wrap(int64_t a, int64_t b) {
  return (int64_t)((uint64_t)a + (uint64_t)b);
}

/* Scenario Case: Lock-free ISR -> consumer task single-slot handoff & Dekker wakeup under PSO */
volatile uint32_t g_sensor_payload = 0u;
volatile uint32_t g_sensor_ready   = 0u;
volatile uint32_t g_task_waiting   = 0u;
volatile uint32_t g_isr_woke       = 0u;
volatile uint32_t g_isr_done       = 0u;
volatile uint32_t g_task_consumed  = 0u;

static void isr_producer(void) {
  g_sensor_payload = 0xCAFEu;
#ifndef MUTANT_BARE_DROP_ISR_RELEASE_FENCE
  fence_release();
#endif
  g_sensor_ready = 1u;
  fence_seqcst();
  if (g_task_waiting == 1u)
    g_isr_woke = 1u;
  fence_release();
  g_isr_done = 1u;
}

static void consumer_task(void) {
  g_task_waiting = 1u;
#ifndef MUTANT_BARE_DROP_DEKKER_WR_FENCE
  fence_seqcst();
#endif
  if (g_sensor_ready == 1u) {
    fence_acquire();
    assert(g_sensor_payload == 0xCAFEu);
    g_task_consumed = 1u;
  }
}

int main(void) {
  g_arena_cap = 64u;
  g_arena_hp  = 0u;

  /* 1. Overflow-safe huge allocation (size_t wraparound) */
  assert(bare_arena_alloc((size_t)-1) == 0);
  assert(g_arena_hp == 0u);

  /* 2. Exact watermark save/restore across ticks & alignment cap check */
  size_t wm = g_arena_hp;
  assert(bare_arena_alloc(60u) == 1);
  assert(g_arena_hp == 64u);
  assert(g_arena_hp <= g_arena_cap);
  assert(bare_arena_alloc(1u) == 0);
  assert(g_arena_hp <= g_arena_cap);
#ifndef MUTANT_BARE_SKIP_WATERMARK_RESTORE
  g_arena_hp = wm;
#endif
  assert(g_arena_hp == 0u);

  /* Alignment near exact cap boundary: 4 bytes left, requesting 3 bytes rounds to 8 -> must fail */
  g_arena_hp = 60u;
  assert(bare_arena_alloc(3u) == 0);
  assert(g_arena_hp <= g_arena_cap);
  g_arena_hp = 0u;

  /* 3. Slice OOB fail-closed check */
  assert(bare_slice_write_u32(3u, 99u) == 1);
  assert(bare_slice_write_u32(4u, 77u) == 0);

  /* 4. Wraparound s64 arithmetic (INT64_MAX + 1 == INT64_MIN, zero UB) */
  int64_t wrapped = bare_s64_add_wrap(INT64_MAX, 1);
  assert(wrapped == INT64_MIN);

  /* 5. Scenario Case: Concurrent ISR -> consumer task PSO visibility & zero lost wakeup */
  __CPROVER_ASYNC_1: isr_producer();
  consumer_task();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  if (g_isr_done == 1u && g_sensor_ready == 1u && g_task_waiting == 1u)
    assert(g_task_consumed == 1u || g_isr_woke == 1u);

  return 0;
}
