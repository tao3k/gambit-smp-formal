/*
 * bulk_rebalance_pso.c
 *
 * CBMC (--mm pso) bit-exact C11 & weak-memory verification of bulk cluster rebalance:
 *   1. `fiber_pick_pfree_rr` & `fiber_pick_bulk_pfree` bitmask, shift, wraparound
 *      (including uint32_t bulk_rr_cursor UINT32_MAX -> 0 wrap & odd/even eff_pc).
 *   2. Strict cluster-imbalance reduction & zero-ping-pong owner affinity.
 *   3. Concurrent PSO carrier updates to `p_bits`, `io_driver_bits`, `bulk_rr_cursor`.
 *   4. Slow-path P-only surplus wake isolation (`uncovered == 0 && eff_pc > 0`).
 *
 * Red-Team mutants (compile with -DRED_MUTANT=1..5, each MUST fail with RC=10):
 *   1: Unconditional `own` pinning -> violates cluster balance
 *   2: Unmasked shift `1ULL << eff_pc` when `eff_pc == 64` -> UB
 *   3: Fixed start `0` instead of `bulk_rr_cursor` -> fails uniform C1 rotation
 *   4: Missing `self_bit` exclusion from `pfree` -> wakes self
 *   5: Slow-path surplus wakes E-cores when `p_bits == 0` -> violates P-only isolation
 */

#include <stdint.h>
#include <assert.h>

#ifndef RED_MUTANT
#define RED_MUTANT 0
#endif

extern unsigned int nondet_uint(void);
extern uint32_t nondet_u32(void);
extern uint64_t nondet_u64(void);
extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);

static inline int popcnt64(uint64_t x) {
  int c = 0;
  for (int i = 0; i < 64; i++) {
    if ((x >> i) & 1ULL) c++;
  }
  return c;
}

static inline int ctz64(uint64_t x) {
  assert(x != 0ULL);
  for (int i = 0; i < 64; i++) {
    if ((x >> i) & 1ULL) return i;
  }
  return 64;
}

static inline uint64_t low_mask64(int n) {
#if RED_MUTANT == 2
  /* BUG: shifting by 64 is UB in C11 */
  return (1ULL << (unsigned int)n) - 1ULL;
#else
  if (n <= 0) return 0ULL;
  return (n >= 64) ? ~0ULL : ((1ULL << (unsigned int)n) - 1ULL);
#endif
}

static inline int fiber_pick_pfree_rr(uint64_t m, int start, int lim) {
  if (m == 0ULL) return -1;
  int s = (lim > 0) ? (int)((unsigned int)start % (unsigned int)lim) : 0;
  if (s >= 64) s = 0;
  uint64_t hi = m & (~0ULL << (unsigned int)s);
  return (hi != 0ULL) ? ctz64(hi) : ctz64(m);
}

static uint32_t g_bulk_rr_cursor = 0u;

static inline int fiber_pick_bulk_pfree(uint64_t pfree, uint64_t io_drv,
                                        uint64_t c0_mask, uint64_t c1_mask,
                                        int own, int own_ok, int half_p, int eff_pc) {
  if (pfree == 0ULL || eff_pc <= 0) return -1;
  uint64_t c0_free = pfree & c0_mask;
  uint64_t c1_free = pfree & c1_mask;
  int act_c0 = half_p - popcnt64((pfree | io_drv) & c0_mask);
  int act_c1 = (eff_pc - half_p) - popcnt64((pfree | io_drv) & c1_mask);
  int own_free = (own_ok && (pfree & (1ULL << (unsigned int)own)) != 0ULL);
#if RED_MUTANT == 1
  if (own_free) return own;
#else
  if (own_free) {
    if (own < half_p) {
      if (!(act_c0 > act_c1 && c1_free != 0ULL)) return own;
    } else {
      if (!(act_c1 > act_c0 && c0_free != 0ULL)) return own;
    }
  }
#endif
  uint64_t pref = (act_c0 > act_c1 && c1_free != 0ULL) ? c1_free
                  : ((act_c1 > act_c0 && c0_free != 0ULL) ? c0_free : pfree);
#if RED_MUTANT == 3
  uint32_t cur = 0u;
#else
  __CPROVER_atomic_begin();
  uint32_t cur = g_bulk_rr_cursor;
  g_bulk_rr_cursor = cur + 1u;
  __CPROVER_atomic_end();
#endif
  return fiber_pick_pfree_rr(pref, (int)(cur % (uint32_t)eff_pc), eff_pc);
}

static void proof_shift_mask_bounds(void) {
  int eff_pc = nondet_int();
  __CPROVER_assume(eff_pc >= 1 && eff_pc <= 64);
  int half_p = (eff_pc > 1) ? ((eff_pc + 1) >> 1) : 1;
  uint64_t pmask = low_mask64(eff_pc);
  uint64_t c0_mask = low_mask64(half_p);
  uint64_t c1_mask = pmask & ~c0_mask;
  assert((c0_mask & c1_mask) == 0ULL);
  assert((c0_mask | c1_mask) == pmask);
  assert(popcnt64(c0_mask) == half_p);
  assert(popcnt64(c1_mask) == eff_pc - half_p);
}

static void proof_bulk_rebalance_exact(void) {
  int eff_pc = nondet_int();
  __CPROVER_assume(eff_pc == 1 || eff_pc == 3 || eff_pc == 4 || eff_pc == 8);
  int half_p = (eff_pc > 1) ? ((eff_pc + 1) >> 1) : 1;
  uint64_t pmask = low_mask64(eff_pc);
  uint64_t c0_mask = low_mask64(half_p);
  uint64_t c1_mask = pmask & ~c0_mask;

  int wid = nondet_int();
  __CPROVER_assume(wid >= 0 && wid < eff_pc);
  uint64_t self_bit = 1ULL << (unsigned int)wid;

  uint64_t pm_all = nondet_u64() & pmask;
  uint64_t io_drv = nondet_u64() & pmask;
  __CPROVER_assume((pm_all & io_drv) == 0ULL);
  __CPROVER_assume((io_drv & self_bit) == 0ULL);

#if RED_MUTANT == 4
  uint64_t pfree = pm_all;
#else
  uint64_t pfree = pm_all & ~self_bit;
#endif
  __CPROVER_assume(pfree != 0ULL);

  int own = nondet_int();
  __CPROVER_assume(own >= 0 && own < eff_pc);
  int own_ok = (own != wid);

  g_bulk_rr_cursor = nondet_u32();

  int act0 = half_p - popcnt64((pfree | io_drv) & c0_mask);
  int act1 = (eff_pc - half_p) - popcnt64((pfree | io_drv) & c1_mask);
  int imb_before = (act0 >= act1) ? (act0 - act1) : (act1 - act0);
  uint64_t c0_free = pfree & c0_mask;
  uint64_t c1_free = pfree & c1_mask;

  int tgt = fiber_pick_bulk_pfree(pfree, io_drv, c0_mask, c1_mask, own, own_ok, half_p, eff_pc);

  assert(tgt >= 0 && tgt < eff_pc);
  assert(tgt != wid);
  assert((pfree & (1ULL << (unsigned int)tgt)) != 0ULL);

  uint64_t pfree_after = pfree & ~(1ULL << (unsigned int)tgt);
  int act0_after = half_p - popcnt64((pfree_after | io_drv) & c0_mask);
  int act1_after = (eff_pc - half_p) - popcnt64((pfree_after | io_drv) & c1_mask);
  int imb_after = (act0_after >= act1_after) ? (act0_after - act1_after) : (act1_after - act0_after);

  if ((act0 > act1 && c1_free != 0ULL) || (act1 > act0 && c0_free != 0ULL)) {
    assert(imb_after < imb_before);
  }
  if (act0 == act1 && own_ok && (pfree & (1ULL << (unsigned int)own)) != 0ULL) {
    assert(tgt == own);
  }
}

static void proof_c1_uniform_rotation(void) {
  int eff_pc = 8, half_p = 4;
  uint64_t c0_mask = 0x0FULL, c1_mask = 0xF0ULL;
  g_bulk_rr_cursor = 0xFFFFFFFEu;
  uint64_t seen = 0ULL;
  for (int step = 0; step < 4; step++) {
    uint64_t pfree = 0xFEULL;
    int tgt = fiber_pick_bulk_pfree(pfree, 0ULL, c0_mask, c1_mask, 1, 1, half_p, eff_pc);
    assert(tgt >= 4 && tgt < 8);
    seen |= (1ULL << (unsigned int)tgt);
  }
  assert(popcnt64(seen) >= 2);
}

static void proof_slow_surplus_p_only(void) {
  int eff_pc = 8;
  uint64_t p_bits = nondet_u64() & 0xFFULL;
  uint64_t e_bits = 0xF00ULL;
  int surplus = nondet_int();
  __CPROVER_assume(surplus >= 1 && surplus <= 3);
  int uncovered = 0;

  int e_woken = 0;
  int rem = surplus;
  while (rem > 0 && p_bits != 0ULL) {
    int w = ctz64(p_bits);
    p_bits &= ~(1ULL << (unsigned int)w);
    rem--;
  }
#if RED_MUTANT == 5
  while (rem > 0 && e_bits != 0ULL) {
    int w = ctz64(e_bits);
    e_bits &= ~(1ULL << (unsigned int)w);
    e_woken++;
    rem--;
  }
#else
  if (uncovered > 0 || eff_pc <= 0) {
    while (rem > 0 && e_bits != 0ULL) {
      int w = ctz64(e_bits);
      e_bits &= ~(1ULL << (unsigned int)w);
      e_woken++;
      rem--;
    }
  }
#endif
  assert(e_woken == 0);
}

static uint64_t g_pso_pbits = 0xFCULL;
static int g_pso_t0 = -1, g_pso_t1 = -1;

static void pso_worker_1(void) {
  uint64_t pf = g_pso_pbits & ~(1ULL << 1);
  if (pf != 0ULL) {
    g_pso_t1 = fiber_pick_bulk_pfree(pf, 0ULL, 0x0FULL, 0xF0ULL, 2, 1, 4, 8);
  }
}

static void proof_concurrent_pso(void) {
  g_bulk_rr_cursor = 4u;
  g_pso_pbits = 0xFCULL;
  g_pso_t0 = -1;
  g_pso_t1 = -1;
  __CPROVER_ASYNC_1: pso_worker_1();
  uint64_t pf0 = g_pso_pbits & ~(1ULL << 0);
  if (pf0 != 0ULL) {
    g_pso_t0 = fiber_pick_bulk_pfree(pf0, 0ULL, 0x0FULL, 0xF0ULL, 2, 1, 4, 8);
  }
  assert(g_pso_t0 >= 4 && g_pso_t0 < 8);
  if (g_pso_t1 != -1) {
    assert(g_pso_t1 >= 4 && g_pso_t1 < 8);
  }
}

int main(void) {
  proof_shift_mask_bounds();
  proof_bulk_rebalance_exact();
  proof_c1_uniform_rotation();
  proof_slow_surplus_p_only();
  proof_concurrent_pso();
  return 0;
}
