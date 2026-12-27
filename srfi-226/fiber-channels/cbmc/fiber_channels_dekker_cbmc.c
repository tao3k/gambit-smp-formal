/*
 * CBMC Bounded C Verification for Fiber Continuation Nursery Pool & LIFO Fairness:
 *  1. Nursery-only fiber continuation freelist recycling: unsigned range check
 *     (addr - lo < hi - lo), zero mature->young write barriers on fk.k = raw_k,
 *     SATB barrier preservation on stale mature pool flush, and pool bound <= 64.
 *  2. Unconditional fk.raw_k clearing to #f BEFORE oneshot stack reclamation
 *     (even on dropped mature fiber continuations): prevents Minor GC dirty-card
 *     scanning from dereferencing dangling pointers into reclaimed stack spans.
 *  3. Declined oneshot rollback unconditionally restores fk.raw_k and restores
 *     pool state iff recycled == true.
 *  4. Bounded 8-hop LIFO fairness with mandatory !dq_empty -> wake_one.
 *
 * Negative mutation tests (-DMUTANT=1..6):
 *   1: Recycle mature fk back into nursery pool
 *   2: Skip stale mature pool flush on pop after Minor GC
 *   3: Skip SATB barrier when flushing stale pool under satb_active
 *   4: Skip clearing fk.raw_k on mature dropped fk before stack reclamation
 *   5: Skip restoring fk.raw_k on declined oneshot return when !recycled
 *   6: Missing !dq_empty -> wake_one during bounded 8-hop LIFO switch
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern bool nondet_bool(void);

static bool is_in_nursery(uint32_t addr, uint32_t lo, uint32_t hi) {
  return (uint32_t)(addr - lo) < (uint32_t)(hi - lo);
}

static void verify_nursery_fk_pool_and_dirty_card_safety(void) {
  const uint32_t lo = 0x2000u;
  const uint32_t hi = 0x3000u;
  const uint32_t mature_fk = 0x1040u;
  const uint32_t young_fk  = 0x2100u;

  bool satb_active = nondet_bool();
  bool satb_recorded = false;
  int mature_wb_slow_calls = 0;

  bool consumed_is_young = nondet_bool();
  bool oneshot_succeeds = nondet_bool();
  uint32_t fk_addr = consumed_is_young ? young_fk : mature_fk;
  bool fk_on_dirty_card = !consumed_is_young;
  uint32_t fk_raw_k = 0xDEAD0001u;
  uint32_t saved_nk = fk_raw_k;

  int pool_len = nondet_int();
  __CPROVER_assume(pool_len >= 0 && pool_len <= 64);
  bool head_is_young = nondet_bool();
  uint32_t pool_head = (pool_len > 0) ? (head_is_young ? young_fk : mature_fk) : 0u;
  uint32_t orig_phead = pool_head;
  int orig_plen = pool_len;

  bool fk_young = is_in_nursery(fk_addr, lo, hi);
#if MUTANT == 1
  bool recycled = (pool_len < 64);
#else
  bool recycled = (pool_len < 64) && fk_young;
#endif

#if MUTANT == 4
  if (recycled) {
    fk_raw_k = 0u;
  }
#else
  fk_raw_k = 0u;
#endif

  if (recycled) {
    if (pool_head != 0u && !is_in_nursery(pool_head, lo, hi)) {
      pool_head = 0u;
      pool_len = 0;
    }
    orig_phead = pool_head;
    orig_plen = pool_len;
    pool_head = fk_addr;
    pool_len += 1;
  }

  if (oneshot_succeeds) {
    if (fk_on_dirty_card) {
      assert(fk_raw_k == 0u);
    }
    assert(pool_len >= 0 && pool_len <= 64);
    if (recycled) {
      assert(is_in_nursery(pool_head, lo, hi));
    }
  } else {
    if (recycled) {
      pool_head = orig_phead;
      pool_len = orig_plen;
    }
#if MUTANT == 5
    if (recycled) {
      fk_raw_k = saved_nk;
    }
#else
    fk_raw_k = saved_nk;
#endif
    assert(fk_raw_k == saved_nk);
  }

  uint32_t stale_head = nondet_bool() ? mature_fk : young_fk;
  int stale_len = 2;
  uint32_t popped_fk = 0u;

#if MUTANT == 2
  popped_fk = stale_head;
  stale_len -= 1;
#else
  if (is_in_nursery(stale_head, lo, hi)) {
    popped_fk = stale_head;
    stale_len -= 1;
  } else {
#if MUTANT != 3
    if (satb_active) satb_recorded = true;
#endif
    stale_head = 0u;
    stale_len = 0;
    popped_fk = young_fk;
  }
#endif

  if (!is_in_nursery(popped_fk, lo, hi)) {
    mature_wb_slow_calls += 1;
  }
  assert(mature_wb_slow_calls == 0);
  if (stale_head == 0u && satb_active) {
    assert(satb_recorded);
  }
}

static void verify_bounded_lifo_fairness(void) {
  int streak = nondet_int();
  __CPROVER_assume(streak >= 0 && streak <= 8);
  int dq_len = nondet_int();
  __CPROVER_assume(dq_len >= 0 && dq_len <= 12);
  int sleeping = nondet_int();
  __CPROVER_assume(sleeping >= 0 && sleeping <= 4);

  bool dq_empty = (dq_len == 0);
  int woken = 0;
#if MUTANT != 6
  if (!dq_empty && sleeping > 0) {
    woken = 1;
    sleeping -= 1;
  }
#endif
  if (!dq_empty) {
    assert(woken > 0 || sleeping == 0);
  }

  bool ok_lifo = (streak < 8) || dq_empty;
  if (!dq_empty && streak >= 8) {
    assert(!ok_lifo);
  }
}

int main(void) {
  verify_nursery_fk_pool_and_dirty_card_safety();
  verify_bounded_lifo_fairness();
  return 0;
}
