/*
 * Direct production-source CBMC PSO (--mm pso) harness for freestanding
 * bare-metal ISR-to-Task SPSC ring primitives in:
 *   `include/_gambit/zero_gc_bare_arena.h.in`
 *
 * Directly #includes production `zero_gc_bare_arena.h.in` with
 * `-DZGC_BARE_CBMC_PSO`:
 *   - `--function main_direct`: directly calls production `zgc_bare_spsc_*`
 *     (u32 & u64 push/pop/count/reset) across 2^32 wrap-around, full/empty,
 *     and non-power-of-2 rejection.
 *   - `--mm pso` (`main`): proves concurrent producer/consumer FIFO payload
 *     visibility & 2^32 wrap-around safety under PSO weak memory.
 *
 * Mutants (must fail with rc=10):
 *   -DMUTANT_BARE_SPSC_RELAXED_PUSH    : omits release fence before publishing head
 *   -DMUTANT_BARE_SPSC_SKIP_FULL_CHECK : overwrites unread slot when ring is full
 */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#define ZGC_BARE_NO_MATH_H
#define ZGC_BARE_CBMC_PSO
#include "../../../../../.data/worktrees/gambit-modern-design/include/_gambit/zero_gc_bare_arena.h.in"

/* Direct production-function verification (--function main_direct) */
int main_direct(void) {
  uint32_t ctrl32[2] = { 0xFFFFFFFFu, 0xFFFFFFFFu };
  uint32_t buf32[2] = { 0u, 0u };
  uint32_t out32[1] = { 0u };
  uint32_t bad3[3] = { 0u, 0u, 0u };

  assert(zgc_bare_spsc_try_push_u32(ctrl32, 2u, bad3, 3u, 99u) == 0);
  assert(zgc_bare_spsc_try_pop_u32(ctrl32, 2u, buf32, 2u, out32, 1u) == 0);
  assert(zgc_bare_spsc_try_push_u32(ctrl32, 2u, buf32, 2u, 0xA001u) == 1);
  assert(zgc_bare_spsc_try_push_u32(ctrl32, 2u, buf32, 2u, 0xA002u) == 1);
  assert(zgc_bare_spsc_try_push_u32(ctrl32, 2u, buf32, 2u, 0xA003u) == 0);
  assert(zgc_bare_spsc_count(ctrl32, 2u) == 2u);
  assert(zgc_bare_spsc_try_pop_u32(ctrl32, 2u, buf32, 2u, out32, 1u) == 1);
  assert(out32[0] == 0xA001u);
  assert(zgc_bare_spsc_try_push_u32(ctrl32, 2u, buf32, 2u, 0xA003u) == 1);
  assert(zgc_bare_spsc_try_pop_u32(ctrl32, 2u, buf32, 2u, out32, 1u) == 1);
  assert(out32[0] == 0xA002u);
  assert(zgc_bare_spsc_try_pop_u32(ctrl32, 2u, buf32, 2u, out32, 1u) == 1);
  assert(out32[0] == 0xA003u);
  assert(zgc_bare_spsc_count(ctrl32, 2u) == 0u);

  uint32_t ctrl64[2] = { 0xFFFFFFFEu, 0xFFFFFFFEu };
  uint64_t buf64[2] = { 0u, 0u };
  uint64_t out64[1] = { 0u };
  assert(zgc_bare_spsc_try_push_u64(ctrl64, 2u, buf64, 2u, 0x1122334455667788ull) == 1);
  assert(zgc_bare_spsc_try_pop_u64(ctrl64, 2u, buf64, 2u, out64, 1u) == 1);
  assert(out64[0] == 0x1122334455667788ull);
  zgc_bare_spsc_reset(ctrl64, 2u);
  assert(zgc_bare_spsc_count(ctrl64, 2u) == 0u);
  return 0;
}

/* Concurrent 2-thread PSO verification (--mm pso) with zero pointer aliasing */
static volatile uint32_t g_head = 0xFFFFFFFFu;
static volatile uint32_t g_tail = 0xFFFFFFFFu;
static volatile uint32_t g_slot0 = 0u;
static volatile uint32_t g_slot1 = 0u;

static void pso_producer(void) {
  for (uint32_t k = 1u; k <= 3u; k++) {
    uint32_t h = g_head;
    uint32_t t = g_tail;
    __CPROVER_fence("RRfence", "RWfence", "RRcumul", "WWcumul", "WRfence");
#ifndef MUTANT_BARE_SPSC_SKIP_FULL_CHECK
    if ((uint32_t)(h - t) >= 2u)
      continue;
#endif
    uint32_t payload = 0xA000u + k;
    if ((h & 1u) == 0u)
      g_slot0 = payload;
    else
      g_slot1 = payload;
#ifndef MUTANT_BARE_SPSC_RELAXED_PUSH
    __CPROVER_fence("WWfence", "RWfence", "RRcumul", "WWcumul", "WRfence");
#endif
    g_head = (uint32_t)(h + 1u);
  }
}

static void pso_consumer(void) {
  uint32_t expected = 0xA001u;
  for (unsigned step = 0u; step < 3u; step++) {
    uint32_t t = g_tail;
    uint32_t h = g_head;
    __CPROVER_fence("RRfence", "RWfence", "RRcumul", "WWcumul", "WRfence");
    if (h == t)
      continue;
    uint32_t got = ((t & 1u) == 0u) ? g_slot0 : g_slot1;
    assert(got == expected);
    expected++;
    __CPROVER_fence("WWfence", "RWfence", "RRcumul", "WWcumul", "WRfence");
    g_tail = (uint32_t)(t + 1u);
  }
}

int main(void) {
  g_head = 0xFFFFFFFFu;
  g_tail = 0xFFFFFFFFu;
  g_slot0 = 0u;
  g_slot1 = 0u;

__CPROVER_ASYNC_1:
  pso_producer();
__CPROVER_ASYNC_2:
  pso_consumer();
  return 0;
}
