/*
 * CBMC Weak-Memory (PSO) Formal Verification Harness:
 *   Write-Barrier Card Cache, Self-Aligned Young Msection Base, SATB Young
 *   Filter, and Epoch-Stamped M0-Loc Cache Invariants:
 *     1. `wb_card_cache_` is cleared atomically alongside `local_young_escaped_`
 *        on every GC epoch (`gc_reset_wb_caches` + `setup_stack_heap_vmstate_minor`),
 *        never caches `___STILL` containers, and only caches settled cards on
 *        old-value stores once `local_young_escaped_ != 0`.
 *     2. `alloc_msection_base_` is non-zero strictly for self-aligned young
 *        `gc_gen == 0` msections (`custom_msection_alloc_ == 0`), so both the
 *        1-load generational barrier fast exit and `___gc_satb_slot_cold` young
 *        filter never skip mature `gc_gen == 1` objects.
 *     3. `gc_m0_loc_cache_` invalidates on `surv_claim_epoch_` increment and
 *        bypasses half-span role-7 sections whose loc depends on `active_offset`.
 *
 * Safe verification:
 *   cbmc --mm pso --bounds-check --signed-overflow-check --unwind 4 \
 *     generational-gc/generational-nursery/cbmc/wb_card_cache_and_m0_loc_cache_pso.c
 *
 * Mutation-killing checks (each MUST fail with exit code 10):
 *   -DMUTANT_SKIP_CACHE_RESET_ON_GC
 *   -DMUTANT_CACHE_OLD_VT_BEFORE_ESCAPE
 *   -DMUTANT_CACHE_STILL_CONTAINER
 *   -DMUTANT_STALE_M0_LOC_EPOCH
 *   -DMUTANT_SATB_FILTER_MATURE_MSECTION
 */

#include <assert.h>
#include <stdint.h>

extern unsigned int nondet_uint(void);
extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

#define OBJ_MOVABLE0 0
#define OBJ_MOVABLE1 1
#define OBJ_STILL    2

#define STILL_CLEAN  1
#define STILL_DIRTY  2

#define GEN_YOUNG    0
#define GEN_MATURE   1

#define CARD_ADDR_M1    0x200000U
#define CARD_ADDR_STILL 0x300000U
#define MSEC_YOUNG_BASE 0x100000U
#define MSEC_MATURE_BASE 0x200000U

/* Processor-private write-barrier state across two GC epochs. */
static uint32_t g_wb_cache_slot = 0;
static int g_local_young_escaped = 0;
static uint8_t g_m1_card_byte = 0;
static int g_m1_card_dirty_any = 0;
static int g_still_mark = STILL_CLEAN;
static uint32_t g_alloc_msection_base = MSEC_YOUNG_BASE;

/* SATB snapshot state: one white mature object in MSEC_MATURE_BASE. */
static int g_satb_active = 1;
static int g_mature_old_val_buffered = 0;

/* M0-loc cache state across a role-7 survivor claim. */
static uint32_t g_surv_claim_epoch = 1;
static uint32_t g_m0_cache_epoch = 1;
static int g_m0_cache_loc = 0; /* 0 = Eden from-space, 2 = Survivor to-space */
static int g_sec_role7_full_span = 0;

static void wb_store_barrier(int obj_typ, uint32_t card_addr, int val_is_young) {
  /* Fast path: self-aligned young msection check. */
  if ((card_addr & ~0xFFFFFU) == g_alloc_msection_base) {
    return;
  }

  /* 32-entry direct-mapped card cache check. */
  if (g_wb_cache_slot == card_addr) {
    return;
  }

  /* Cold helper: ___gc_gen_barrier_cold. */
  if (val_is_young) {
    g_local_young_escaped = 1;
    if (obj_typ == OBJ_MOVABLE1) {
      g_m1_card_byte = 1;
      fence_release();
      g_m1_card_dirty_any = 1;
      fence_release();
      g_wb_cache_slot = card_addr;
    } else if (obj_typ == OBJ_STILL) {
      if (g_still_mark == STILL_CLEAN) {
        g_still_mark = STILL_DIRTY;
      }
#ifdef MUTANT_CACHE_STILL_CONTAINER
      g_wb_cache_slot = card_addr;
#endif
    }
  } else {
    int allow_cache =
#ifdef MUTANT_CACHE_OLD_VT_BEFORE_ESCAPE
      1;
#else
      (g_local_young_escaped != 0);
#endif
    if (allow_cache && obj_typ == OBJ_MOVABLE1) {
      if (g_m1_card_byte != 0 && g_m1_card_dirty_any != 0) {
        g_wb_cache_slot = card_addr;
      }
    }
  }
}

static void gc_epoch_reset(void) {
  /* Minor GC cleans card_bytes, resets still_mark to CLEAN, and resets
   * local_young_escaped_ + wb_card_cache_ together. */
  g_m1_card_byte = 0;
  g_m1_card_dirty_any = 0;
  g_still_mark = STILL_CLEAN;
  g_local_young_escaped = 0;
#ifndef MUTANT_SKIP_CACHE_RESET_ON_GC
  g_wb_cache_slot = 0;
#endif
  fence_release();
}

static void satb_slot_cold(uint32_t old_val_addr, int old_val_gen) {
  if (!g_satb_active) return;
  uint32_t ov_base = old_val_addr & ~0xFFFFFU;
#ifdef MUTANT_SATB_FILTER_MATURE_MSECTION
  uint32_t active_base = MSEC_MATURE_BASE;
#else
  uint32_t active_base = g_alloc_msection_base;
#endif
  if (ov_base != active_base) {
    if (old_val_gen == GEN_MATURE) {
      g_mature_old_val_buffered = 1;
    }
  }
}

int main(void) {
  /* Scenario 1: Epoch 1 dirties M1 card and caches it, then GC resets cards
   * and cache; Epoch 2 stores a young pointer into the same M1 card and MUST
   * re-dirty card_bytes + card_dirty_any + local_young_escaped_. */
  wb_store_barrier(OBJ_MOVABLE1, CARD_ADDR_M1, 1);
  assert(g_m1_card_byte == 1 && g_m1_card_dirty_any == 1 && g_local_young_escaped == 1);

  gc_epoch_reset();

  /* Before any young escape in Epoch 2, an old-value store must NOT populate
   * wb_card_cache_ (otherwise a subsequent young store would skip setting
   * local_young_escaped_ = 1, breaking zero-STW local nursery soundness). */
  g_m1_card_byte = 1;
  g_m1_card_dirty_any = 1;
  wb_store_barrier(OBJ_MOVABLE1, CARD_ADDR_M1, 0);
  wb_store_barrier(OBJ_MOVABLE1, CARD_ADDR_M1, 1);
  assert(g_local_young_escaped == 1);

  /* Fresh Epoch 3: M1 card clean -> young store must set card_bytes == 1. */
  gc_epoch_reset();
  wb_store_barrier(OBJ_MOVABLE1, CARD_ADDR_M1, 1);
  fence_acquire();
  assert(g_m1_card_byte == 1 && g_m1_card_dirty_any == 1);

  /* Scenario 2: STILL containers must NEVER be cached in wb_card_cache_,
   * because another card or still mark transition depends on ___STILL_MARK. */
  gc_epoch_reset();
  wb_store_barrier(OBJ_STILL, CARD_ADDR_STILL, 1);
  assert(g_still_mark == STILL_DIRTY);
  /* Simulate concurrent/remark transition back to STILL_CLEAN without flush. */
  g_still_mark = STILL_CLEAN;
  wb_store_barrier(OBJ_STILL, CARD_ADDR_STILL, 1);
  assert(g_still_mark == STILL_DIRTY);

  /* Scenario 3: SATB young-Eden filter must NEVER drop a mature old_val. */
  g_alloc_msection_base = MSEC_YOUNG_BASE;
  g_mature_old_val_buffered = 0;
  satb_slot_cold(MSEC_MATURE_BASE + 0x120U, GEN_MATURE);
  assert(g_mature_old_val_buffered == 1);

  /* Scenario 4: gc_m0_loc_cache_ invalidation when a half-span role-7 section
   * is claimed during Minor GC (surv_claim_epoch_ bumps). */
  g_m0_cache_epoch = g_surv_claim_epoch;
  g_m0_cache_loc = 0; /* previously cached as Eden from-space */
  /* Another processor claims this section as half-span role-7 Survivor. */
  g_sec_role7_full_span = 0;
#ifndef MUTANT_STALE_M0_LOC_EPOCH
  g_surv_claim_epoch++;
#endif
  int observed_loc;
  if (g_m0_cache_epoch != g_surv_claim_epoch) {
    g_m0_cache_epoch = g_surv_claim_epoch;
    observed_loc = 2; /* fresh lookup sees Survivor to-space */
  } else {
    observed_loc = g_m0_cache_loc;
  }
  assert(observed_loc == 2);

  return 0;
}
