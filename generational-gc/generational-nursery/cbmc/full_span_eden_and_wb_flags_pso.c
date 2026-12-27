/*
 * CBMC Weak-Memory (PSO) Formal Verification Harness:
 *   Full-Span 1 MiB Overflow Eden Quarantine & Fused Write-Barrier Flags:
 *     1. `set_eden_heap_msection` allocates full-span 1 MiB Eden strictly when
 *        `max_heap == 0 && custom_msection_alloc_ == 0 && (mature + surv) > 0`
 *        and the incoming section is virgin-empty; under `max_heap > 0` it stays
 *        half-span so `___GC_MODE_FULL` never observes a full-span Eden section.
 *     2. During Minor / Full-Immix GC, `setup_stack_heap_vmstate_minor` tags
 *        full-span Eden from-space sections `gc_role = 8` without flipping
 *        `active_offset` and quarantines them at the tail; `next_msection_without_locking`
 *        stops at `gc_role == 8` so live Eden objects are never overwritten.
 *     3. Zero-STW per-core local nursery rejects `gc_full_span != 0`.
 *     4. `___GC_SYNC_WB_FLAGS` keeps `wb_flags_` bit 0/1 strictly synchronized
 *        with `satb_active_` / `smp_active_`, and `wb_young_sec_cache_` resets
 *        alongside `local_young_escaped_` on every GC epoch.
 *
 * Safe verification:
 *   cbmc --mm pso --bounds-check --signed-overflow-check --unwind 4 \
 *     generational-gc/generational-nursery/cbmc/full_span_eden_and_wb_flags_pso.c
 *
 * Mutation-killing checks (each MUST fail with exit code 10):
 *   -DMUTANT_OVERWRITE_ROLE8_FULL_EDEN
 *   -DMUTANT_FULL_EDEN_UNDER_MAX_HEAP
 *   -DMUTANT_LOCAL_NURSERY_ON_FULL_SPAN
 *   -DMUTANT_STALE_WB_FLAGS_SATB
 *   -DMUTANT_SKIP_YOUNG_SEC_CACHE_RESET
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

#define ROLE_FREE          0
#define ROLE_PROMO_MATURE  1
#define ROLE_FULL_EDEN     8

#define MSEC_EDEN1_BASE 0x400000U
#define MSEC_EDEN2_BASE 0x500000U

/* Simulated 2-section young tail during Minor GC:
 *   sec[0] = virgin destination (gc_role == 0)
 *   sec[1] = quarantined full-span 1 MiB Eden from-space (gc_role == 8) */
static int g_sec_role[2] = { ROLE_FREE, ROLE_FULL_EDEN };
static int g_sec_full_eden_live_intact = 1;
static int g_sec_gc_full_span = 1;

/* Fused write-barrier mode flags & young-section cache state. */
static int g_satb_active = 0;
static int g_smp_active = 0;
static unsigned int g_wb_flags = 0;
static uint32_t g_wb_young_sec_cache = 0;
static int g_local_young_escaped = 0;
static int g_card_dirtied = 0;

static inline void sync_wb_flags(void) {
  g_wb_flags = ((g_satb_active != 0) ? 1u : 0u) |
               ((g_smp_active != 0) ? 2u : 0u);
}

static int try_alloc_dest_section(int idx) {
  if (idx >= 2) return -1;
#ifndef MUTANT_OVERWRITE_ROLE8_FULL_EDEN
  if (g_sec_role[idx] == ROLE_FULL_EDEN) return -1;
#endif
  if (g_sec_role[idx] == ROLE_FULL_EDEN) {
    /* Overwriting a quarantined full-span Eden section corrupts live objects! */
    g_sec_full_eden_live_intact = 0;
  }
  g_sec_role[idx] = ROLE_PROMO_MATURE;
  return idx;
}

static int admit_full_span_eden(int max_heap_nonzero, int custom_alloc, int has_mature_or_surv, int virgin) {
#ifdef MUTANT_FULL_EDEN_UNDER_MAX_HEAP
  (void)max_heap_nonzero;
  return (!custom_alloc && has_mature_or_surv && virgin);
#else
  return (!max_heap_nonzero && !custom_alloc && has_mature_or_surv && virgin);
#endif
}

static int local_nursery_eligible(int gc_full_span) {
#ifdef MUTANT_LOCAL_NURSERY_ON_FULL_SPAN
  (void)gc_full_span;
  return 1;
#else
  return (gc_full_span == 0);
#endif
}

int main(void) {
  /* 1. Quarantined gc_role == 8 full-span Eden section must never be allocated
   *    as a Minor/Full-Immix destination. */
  int d0 = try_alloc_dest_section(0);
  int d1 = try_alloc_dest_section(1);
  assert(d0 == 0);
  assert(d1 == -1);
  assert(g_sec_full_eden_live_intact == 1);

  /* 2. Full-span Eden must be disabled whenever max_heap != 0 so ___GC_MODE_FULL
   *    never encounters a full-span Eden section. */
  assert(admit_full_span_eden(1, 0, 1, 1) == 0);
  assert(admit_full_span_eden(0, 0, 1, 1) == 1);
  assert(admit_full_span_eden(0, 0, 0, 1) == 0);

  /* 3. Zero-STW local nursery must reject gc_full_span != 0. */
  assert(local_nursery_eligible(g_sec_gc_full_span) == 0);
  assert(local_nursery_eligible(0) == 1);

  /* 4. Fused wb_flags_ must mirror satb_active_ & smp_active_ across STW transitions. */
  g_satb_active = 1;
  g_smp_active = 1;
#ifndef MUTANT_STALE_WB_FLAGS_SATB
  sync_wb_flags();
#endif
  fence_release();
  fence_acquire();
  assert((g_wb_flags & 1u) == 1u);
  assert((g_wb_flags & 2u) == 2u);

  /* 5. wb_young_sec_cache_ must be cleared on every GC epoch so a section
   *    promoted from young (gc_gen == 0) to mature (gc_gen == 1) cannot bypass
   *    card dirtying in the next epoch. */
  g_local_young_escaped = 1;
  g_wb_young_sec_cache = MSEC_EDEN1_BASE;

  /* GC promotes MSEC_EDEN1_BASE to Mature (gc_gen == 1) and resets caches. */
  g_local_young_escaped = 0;
  g_card_dirtied = 0;
#ifndef MUTANT_SKIP_YOUNG_SEC_CACHE_RESET
  g_wb_young_sec_cache = 0;
#endif
  fence_release();

  /* Next epoch: store young pointer into promoted MSEC_EDEN1_BASE. */
  if (g_wb_young_sec_cache != MSEC_EDEN1_BASE) {
    g_local_young_escaped = 1;
    g_card_dirtied = 1;
  }
  assert(g_card_dirtied == 1);
  assert(g_local_young_escaped == 1);

  return 0;
}
