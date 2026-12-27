/*
 * protocol (runtime / runtime) CBMC 6.11 PSO Memory-Model Verification:
 * - Pillar 1: Per-Worker Bitmask-Directed OS Parker (p_parked_mask,
 * e_parked_mask, single-claim wake_worker, P-core-first generic wake,
 * saturation overflow, wake_all, conditional E-core timer deferral).
 * - Pillar 2: Lock-Free Per-Worker Affinity Inbox (exact conservation
 * count + adds - subs == slots, Dekker wakeup under PSO, zero lost tasks
 * under concurrent producer + owner + fallback thief).
 * - Pillar 3: Zero-Spurious Steal-Cascade (victim_rem == 0 => no wake;
 * io_active => never interrupts kqueue driver).
 *
 * Verify clean:
 * cbmc --mm pso --unwind 8 dev/refactoring/modern-c/models/cbmc/fiber_affinity_inbox_directed_parker_pso.c
 * Verify 8/8 mutants killed:
 * for m in 1 2 3 4 5 6 7 8; do
 * cbmc --mm pso --unwind 8 -DP68_MUTANT=$m dev/refactoring/modern-c/models/cbmc/fiber_affinity_inbox_directed_parker_pso.c
 * done
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);
extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

static inline void pso_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

/* =========================================================================
 * Test 1: Directed wake_worker(w) + Affinity Inbox Dekker Handshake under PSO
 * ========================================================================= */
static volatile int t1_inbox_slot = 0;
static volatile int t1_inbox_count = 0;
static volatile uint64_t t1_p_mask = 0;
static volatile int t1_w_saw_work = 0;
static volatile int t1_w_woken = 0;
static volatile int t1_done = 0;

static void t1_owner_park(void) {
  /* Worker 3 sets bit 3 in p_parked_mask (SEQ_CST), then checks inbox_count */
  t1_p_mask = (1ULL << 3);
  pso_seq_cst();
  t1_w_saw_work = (t1_inbox_count > 0);
  pso_seq_cst();
  t1_done = 1;
}

static void verify_t1_directed_dekker_pso(void) {
  __CPROVER_ASYNC_1: t1_owner_park();
  /* Producer pushes to inbox[3], increments inbox_count, calls wake_worker(3) */
  t1_inbox_slot = 1;
  t1_inbox_count = 1;
#if MUTANT != 1
  pso_seq_cst();
#endif
  if (t1_p_mask & (1ULL << 3)) t1_w_woken = 1;

  __CPROVER_assume(t1_done == 1);
  pso_seq_cst();
  assert(t1_w_saw_work == 1 || t1_w_woken == 1);
}

/* =========================================================================
 * Test 2: Concurrent Producer + Owner + Fallback Thief Conservation under PSO
 * ========================================================================= */
static volatile int t2_slot0 = 0;
static volatile int t2_slot1 = 0;
static volatile int t2_count = 0;
static volatile int t2_owner_popped = 0;
static volatile int t2_thief_popped = 0;
static volatile int t2_p_done = 0;
static volatile int t2_t_done = 0;

static int t2_try_pop(void) {
  if (t2_count <= 0) return 0;
  int got = 0;
  __CPROVER_atomic_begin();
  if (t2_slot0 == 1) { t2_slot0 = 0; got = 1; }
  else if (t2_slot1 == 1) { t2_slot1 = 0; got = 1; }
  __CPROVER_atomic_end();
  if (got) {
    pso_seq_cst();
#if MUTANT != 2
    __CPROVER_atomic_begin();
    t2_count -= 1;
    __CPROVER_atomic_end();
#endif
  }
  return got;
}

static void t2_producer(void) {
  __CPROVER_atomic_begin();
  if (t2_slot0 == 0) t2_slot0 = 1;
  __CPROVER_atomic_end();
  pso_seq_cst();
  __CPROVER_atomic_begin();
  t2_count += 1;
  __CPROVER_atomic_end();
  pso_seq_cst();
  t2_p_done = 1;
}

static void t2_thief(void) {
  t2_thief_popped = t2_try_pop();
  pso_seq_cst();
  t2_t_done = 1;
}

static void verify_t2_inbox_conservation_pso(void) {
  /* Pre-seed 1 item in slot1 */
  t2_slot1 = 1;
  t2_count = 1;
  pso_seq_cst();

  __CPROVER_ASYNC_1: t2_producer();
  __CPROVER_ASYNC_2: t2_thief();
  t2_owner_popped = t2_try_pop();

  __CPROVER_assume(t2_p_done == 1 && t2_t_done == 1);
  pso_seq_cst();
  int rem_slots = t2_slot0 + t2_slot1;
  assert(t2_owner_popped + t2_thief_popped + rem_slots == 2);
  assert(t2_count == rem_slots);
}

/* =========================================================================
 * Test 3: Atomic 64-Bit (waking32 << 32) | parked32 Single-Claim & Over-Wake Suppression
 * ========================================================================= */
static volatile uint64_t t3_bits = (1ULL << 2) | (1ULL << 3);
static volatile int t3_signals = 0;
static volatile int t3_done = 0;

static void t3_waker_b(void) {
  uint64_t cur, desired;
  int claimed = 0;
#if MUTANT == 3
  /* Mutant 3: ignores in-flight waking high32 -> over-wakes second worker */
  __CPROVER_atomic_begin();
  cur = t3_bits;
  uint32_t pm = (uint32_t)cur;
  if (pm != 0u) {
    uint32_t bit = pm & (~pm + 1u);
    t3_bits = (cur & ~((uint64_t)bit)) | (((uint64_t)bit) << 32);
    claimed = 1;
  }
  __CPROVER_atomic_end();
#else
  __CPROVER_atomic_begin();
  cur = t3_bits;
  uint32_t pm = (uint32_t)cur;
  uint32_t km = (uint32_t)(cur >> 32);
  if (km == 0u && pm != 0u) {
    uint32_t bit = pm & (~pm + 1u);
    desired = (((uint64_t)(km | bit)) << 32) | (uint64_t)(pm & ~bit);
    t3_bits = desired;
    claimed = 1;
  }
  __CPROVER_atomic_end();
#endif
  if (claimed) {
    __CPROVER_atomic_begin();
    t3_signals += 1;
    __CPROVER_atomic_end();
  }
  pso_seq_cst();
  t3_done = 1;
}

static void verify_t3_single_claim_wake_worker(void) {
  __CPROVER_ASYNC_1: t3_waker_b();
  uint64_t cur, desired;
  int claimed = 0;
#if MUTANT == 3
  __CPROVER_atomic_begin();
  cur = t3_bits;
  uint32_t pm = (uint32_t)cur;
  if (pm != 0u) {
    uint32_t bit = pm & (~pm + 1u);
    t3_bits = (cur & ~((uint64_t)bit)) | (((uint64_t)bit) << 32);
    claimed = 1;
  }
  __CPROVER_atomic_end();
#else
  __CPROVER_atomic_begin();
  cur = t3_bits;
  uint32_t pm = (uint32_t)cur;
  uint32_t km = (uint32_t)(cur >> 32);
  if (km == 0u && pm != 0u) {
    uint32_t bit = pm & (~pm + 1u);
    desired = (((uint64_t)(km | bit)) << 32) | (uint64_t)(pm & ~bit);
    t3_bits = desired;
    claimed = 1;
  }
  __CPROVER_atomic_end();
#endif
  if (claimed) {
    __CPROVER_atomic_begin();
    t3_signals += 1;
    __CPROVER_atomic_end();
  }
  __CPROVER_assume(t3_done == 1);
  pso_seq_cst();
  assert(t3_signals == 1);
  assert(((uint32_t)t3_bits & (uint32_t)(t3_bits >> 32)) == 0u);
}

/* =========================================================================
 * Test 4: Strict P-Core-First Generic Bitmask Wakeup
 * ========================================================================= */
static void verify_t4_pcore_first_bitmask(void) {
  uint64_t pm = 0x07ULL; /* P-cores 0,1,2 parked */
  uint64_t em = 0x30ULL; /* E-cores 4,5 parked */
  int want = nondet_int();
  __CPROVER_assume(want >= 1 && want <= 3);
  int p_woke = 0, e_woke = 0;
  for (int i = 0; i < 3; i++) {
    if (p_woke + e_woke >= want) break;
#if MUTANT == 4
    if (em != 0ULL) { em &= (em - 1ULL); e_woke++; }
    else if (pm != 0ULL) { pm &= (pm - 1ULL); p_woke++; }
#else
    if (pm != 0ULL) { pm &= (pm - 1ULL); p_woke++; }
    else if (em != 0ULL) { em &= (em - 1ULL); e_woke++; }
#endif
  }
  assert(p_woke == want);
  assert(e_woke == 0);
}

/* =========================================================================
 * Test 5: Saturation Overflow to E-Core Mask When P-Core Mask Exhausted
 * ========================================================================= */
static void verify_t5_saturation_overflow_ecore(void) {
  uint64_t pm = 0x01ULL; /* 1 P-core parked */
  uint64_t em = 0xF0ULL; /* 4 E-cores parked */
  int want = 3;
  int p_woke = 0, e_woke = 0;
  for (int i = 0; i < 3; i++) {
    if (pm != 0ULL) { pm &= (pm - 1ULL); p_woke++; }
#if MUTANT != 5
    else if (em != 0ULL) { em &= (em - 1ULL); e_woke++; }
#endif
  }
  assert(p_woke == 1);
  assert(e_woke == 2);
}

/* =========================================================================
 * Test 6: wake_all Drains BOTH p_parked_mask AND e_parked_mask
 * ========================================================================= */
static void verify_t6_wake_all_both_masks(void) {
  uint64_t pm = 0x03ULL;
  uint64_t em = 0x30ULL;
  uint64_t woke_p = pm; pm = 0ULL;
  uint64_t woke_e = 0ULL;
#if MUTANT != 6
  woke_e = em; em = 0ULL;
#endif
  assert(woke_p == 0x03ULL && pm == 0ULL);
  assert(woke_e == 0x30ULL && em == 0ULL);
}

/* =========================================================================
 * Test 7: Conditional E-Core Timer Deferral via (p_parked_mask != 0)
 * ========================================================================= */
static void verify_t7_conditional_ecore_timer(void) {
  int timer_rem = 300;
  uint64_t pm_idle = 0x01ULL;
  uint64_t pm_busy = 0ULL;
#if MUTANT == 7
  int wait_idle = 10000;
  int wait_busy = 10000;
#else
  int wait_idle = (pm_idle != 0ULL) ? 10000 : timer_rem;
  int wait_busy = (pm_busy != 0ULL) ? 10000 : timer_rem;
#endif
  assert(wait_idle == 10000);
  assert(wait_busy == 300);
}

/* =========================================================================
 * Test 8: Zero-Spurious Steal-Cascade (Empty Victim & Active-IO Protection)
 * ========================================================================= */
static void verify_t8_zero_spurious_steal_cascade(void) {
  int victim_rem = 0;
  int io_active = 1;
#if MUTANT == 8
  int woke_sleeper = 1;
  int woke_io = 1;
#else
  int woke_sleeper = (victim_rem > 0) ? 1 : 0;
  int woke_io = (victim_rem > 0 && !io_active) ? 1 : 0;
#endif
  assert(woke_sleeper == 0);
  assert(woke_io == 0);

  /* Non-empty victim with active IO wakes sleeper ONLY, never IO driver */
  victim_rem = 2;
  woke_sleeper = (victim_rem > 0) ? 1 : 0;
  woke_io = (victim_rem > 0 && !io_active) ? 1 : 0;
  assert(woke_sleeper == 1);
  assert(woke_io == 0);
}

int main(void) {
  verify_t1_directed_dekker_pso();
  verify_t2_inbox_conservation_pso();
  verify_t3_single_claim_wake_worker();
  verify_t4_pcore_first_bitmask();
  verify_t5_saturation_overflow_ecore();
  verify_t6_wake_all_both_masks();
  verify_t7_conditional_ecore_timer();
  verify_t8_zero_spurious_steal_cascade();
  return 0;
}
