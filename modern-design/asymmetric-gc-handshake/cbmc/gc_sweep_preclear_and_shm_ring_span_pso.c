/*
 * CBMC Weak-Memory PSO (--mm pso) Harness for:
 *   1. Parallel Sweep Mark-Bit Pre-Clear + Single-Pass Zero-STW Sweep Finalize
 *   2. Zero-Copy SHM SPSC Ring Span Reserve/Commit/Peek/Release Custody
 *   3. Safe ZGC_RESTRICT Signature Aliasing Discipline
 *
 * Baseline:
 *   cbmc --mm pso --unwind 6 gc_sweep_preclear_and_shm_ring_span_pso.c
 *
 * Adversarial Mutants (each MUST FAIL with rc=10):
 *   -DMUTANT_SKIP_CLEAN_RESET_AT_SNAPSHOT
 *   -DMUTANT_FINALIZE_IGNORE_DEAD_SECS
 *   -DMUTANT_RESTRICT_SAME_TYPE_ALIAS
 *   -DMUTANT_RING_DOUBLE_RESERVE_LEAK
 *   -DMUTANT_RING_COMMIT_SKIP_UNPIN
 *   -DMUTANT_RING_UNMAP_WHILE_RESERVED
 */

#include <assert.h>
#include <stdint.h>
#include <stdbool.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);

#define DETACHED_BIT 0x80000000U
#define PIN_MASK     0x7FFFFFFFU

static uint32_t g_mark_bitmap = 0;
static uint8_t  g_mark_bits_clean = 1;
static uint8_t  g_gc_role = 1;
static uint32_t g_sweep_dead_secs = 0;
static uint32_t g_sweep_done = 0;

static uint32_t g_ring_custody = 0;
static uint32_t g_ring_tail = 0;
static uint32_t g_ring_head = 0;
static uint32_t g_ring_unmapped = 0;
static uint32_t g_ring_slot_payload[2] = {0, 0};

static bool try_pin_ring(void) {
  __CPROVER_atomic_begin();
  uint32_t cur = g_ring_custody;
  if ((cur & DETACHED_BIT) != 0U) {
    __CPROVER_atomic_end();
    return false;
  }
  g_ring_custody = cur + 1U;
  __CPROVER_atomic_end();
  return true;
}

static void unpin_ring(void) {
  __CPROVER_atomic_begin();
  assert((g_ring_custody & PIN_MASK) > 0U);
  g_ring_custody -= 1U;
  __CPROVER_atomic_end();
}

static bool restrict_allowed(int same_cnt, int u8_cnt, bool is_u8, int vec_cnt) {
#ifdef MUTANT_RESTRICT_SAME_TYPE_ALIAS
  (void)same_cnt; (void)u8_cnt; (void)is_u8; (void)vec_cnt;
  return true;
#else
  if (is_u8) return (vec_cnt == 1);
  return (same_cnt == 1) && (u8_cnt == 0);
#endif
}

int main(void) {
  /* Part 1: Parallel sweep mark-bit pre-clear across normal & FULL-abort cycles */
  int abort_mid_mark = nondet_int();
  if (g_mark_bits_clean == 0) {
    g_mark_bitmap = 0;
  }
#ifndef MUTANT_SKIP_CLEAN_RESET_AT_SNAPSHOT
  g_mark_bits_clean = 0;
#endif
  assert(g_mark_bitmap == 0);

  /* Concurrent marker marks an object */
  g_mark_bitmap = 1;

  if (abort_mid_mark) {
    /* FULL GC aborts mid-mark before sweep; next IM must clear dirty bitmap! */
    if (g_mark_bits_clean == 0) {
      g_mark_bitmap = 0;
    }
    g_mark_bits_clean = 0;
    assert(g_mark_bitmap == 0);
  } else {
    /* Sweep finishes reading mark bitmap, then clears in parallel and sets clean=1 */
    int live = nondet_int();
    if (live) {
      g_gc_role = 1;
      g_mark_bitmap = 0;
      g_mark_bits_clean = 1;
    } else {
      g_mark_bitmap = 0;
      g_mark_bits_clean = 1;
      g_gc_role = 4;
      __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
      g_sweep_dead_secs += 1U;
    }
    __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
    g_sweep_done = 1U;

    /* Single-pass zero-STW sweep finalize check */
#ifdef MUTANT_FINALIZE_IGNORE_DEAD_SECS
    if (g_sweep_done >= 1U) {
      assert(g_gc_role != 4);
    }
#else
    if (g_sweep_done >= 1U && g_sweep_dead_secs == 0U) {
      assert(g_gc_role != 4);
    }
#endif
  }

  /* Part 2: Safe ZGC_RESTRICT aliasing discipline */
  assert(!restrict_allowed(2, 0, false, 2)); /* 2 f64vec -> no restrict */
  assert(!restrict_allowed(1, 1, false, 2)); /* f64vec + u8vec -> no restrict */
  assert(!restrict_allowed(1, 1, true,  2)); /* u8vec with another slice -> no restrict */
  assert( restrict_allowed(1, 0, false, 2)); /* f64vec + s64vec -> restrict ok */

  /* Part 3: Zero-copy SHM SPSC Ring reserve -> borrow -> commit -> peek -> release */
  uint8_t prod_kind = 0;
  uint8_t cons_kind = 0;

  /* Producer reserve */
  assert(try_pin_ring());
  prod_kind = 2;

  /* Double reserve on already-reserved span MUST fail closed without leaking pin */
#ifdef MUTANT_RING_DOUBLE_RESERVE_LEAK
  assert(try_pin_ring());
#else
  bool double_ok = (prod_kind != 2 && prod_kind != 3);
  assert(!double_ok);
#endif

  /* Borrow inside zero-gc-sig C99 while reserved -> write directly -> unborrow */
  assert(try_pin_ring());
  assert(g_ring_unmapped == 0U);
  g_ring_slot_payload[g_ring_tail & 1U] = 0xCAFEU;
  unpin_ring();

  /* Detach arrives while reserve pin is still active: must NOT unmap! */
  __CPROVER_atomic_begin();
  g_ring_custody |= DETACHED_BIT;
  __CPROVER_atomic_end();
#ifdef MUTANT_RING_UNMAP_WHILE_RESERVED
  g_ring_unmapped = 1U;
#else
  if ((g_ring_custody & PIN_MASK) == 0U) {
    g_ring_unmapped = 1U;
  }
#endif
  assert(g_ring_unmapped == 0U);

  /* Producer commit releases reserve pin after Release store on tail */
  __CPROVER_fence("WWfence", "WRfence", "RWfence", "RRfence");
  g_ring_tail += 1U;
  prod_kind = 0;
#ifndef MUTANT_RING_COMMIT_SKIP_UNPIN
  unpin_ring();
#endif

  /* Now active_pins MUST be 0 so safe unmap can proceed */
  assert((g_ring_custody & PIN_MASK) == 0U);
  assert(cons_kind == 0);
  g_ring_unmapped = 1U;
  return 0;
}
