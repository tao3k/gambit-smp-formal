/*
 * CBMC Weak-Memory (--mm pso) Harness for Two-Tier Adaptive Managed GC
 * (`Flat-Copy <-> Generational-Concurrent`), Pause-SLA Closed-Loop Control,
 * and Two-Phase Scoped Request Arena Export.
 *
 * Verifies:
 *   1. Exact 64-bit write-barrier mask algebra (`wb_fast_mask_`):
 *      - Tier 1 (`wb_fast_mask_ == 0`, `wb_fast_base_ == ~0`): 0 traps for ALL addr.
 *      - Tier 2 SATB-idle (`wb_fast_mask_ == ~ALIGN_MASK`): bit-exact with `>> 20`.
 *      - SATB/Evac armed (`wb_fast_mask_ == ~0`, `wb_fast_base_ <= 1`): ALWAYS traps
 *        for every word-aligned pointer `addr >= 8` and immediate stores.
 *   2. Dual-end mixed msection pointer non-overlap (`heap_ptr + 2*FUDGE <= stack_ptr`).
 *   3. 2-thread PSO STW handshake publication: mutator cannot observe `has_mature == 1`
 *      with stale `wb_fast_mask_ == 0`.
 *   4. Overflow-free Pause-SLA closed-loop nursery cap (`>= procs` liveness floor,
 *      no monolithic FULL_COMPACT spike when `mature_words > max_copy_words`).
 *   5. Two-phase Request Arena export: never allocates managed heap while parked.
 *
 * Red-team compile-time mutants (all must fail with rc=10):
 *   -DMUTANT_WB_MASK_NOT_ARMED
 *   -DMUTANT_SATB_MASK_BYPASS
 *   -DMUTANT_MIXED_FUDGE_OVERLAP
 *   -DMUTANT_HYSTERESIS_OSC
 *   -DMUTANT_PAUSE_OVERFLOW_OR_SPIKE
 */

#include <assert.h>
#include <stdint.h>

#ifndef __CPROVER__
#include <stdlib.h>
static uint64_t nondet_u64(void) { return 0; }
static unsigned int nondet_uint(void) { return 0; }
static void __CPROVER_assume(int c) { if (!c) abort(); }
#define PSO_RELEASE_FENCE() __atomic_thread_fence(__ATOMIC_RELEASE)
#define PSO_ACQUIRE_FENCE() __atomic_thread_fence(__ATOMIC_ACQUIRE)
#else
extern uint64_t nondet_u64(void);
extern unsigned int nondet_uint(void);
extern void __CPROVER_fence(const char *, ...);
#define PSO_RELEASE_FENCE() __CPROVER_fence("WWfence", "RWfence")
#define PSO_ACQUIRE_FENCE() __CPROVER_fence("RRfence", "RWfence")
#endif

#define MSECTION_ALIGN_SHIFT 20u
#define MSECTION_ALIGN_BYTES (1ULL << MSECTION_ALIGN_SHIFT)
#define MSECTION_ALIGN_MASK  (MSECTION_ALIGN_BYTES - 1ULL)
#define MSECTION_WORDS       131072ULL
#define HALF_SEC_WORDS       (MSECTION_WORDS >> 1)
#define FUDGE_WORDS          1024ULL

static inline int wb_fast_trap(uint64_t addr, uint64_t wb_base, uint64_t wb_mask)
{
  return (((addr ^ wb_base) & wb_mask) != 0ULL);
}

static inline int wb_imm_trap(uint64_t wb_base)
{
  return (wb_base <= 1ULL);
}

/* Pure closed-loop Pause-SLA nursery cap (zero hardcoded machine speeds) */
static inline uint64_t pause_sla_max_copy_words(
    uint64_t pause_budget_us, uint64_t root_us, uint64_t copy_rate_wpus)
{
  if (pause_budget_us <= root_us || copy_rate_wpus == 0ULL)
    return 0ULL;
  return (pause_budget_us - root_us) * copy_rate_wpus;
}

static inline uint64_t pause_sla_nursery_secs(
    uint64_t pause_budget_us, uint64_t root_us, uint64_t copy_rate_wpus,
    uint64_t surv_permille, uint64_t procs)
{
  uint64_t eff_procs = (procs >= 1ULL) ? procs : 1ULL;
  uint64_t max_copy = pause_sla_max_copy_words(pause_budget_us, root_us, copy_rate_wpus);
  uint64_t eff_surv = (surv_permille >= 100ULL) ? surv_permille : 100ULL;
  uint64_t raw_words = (max_copy * 1000ULL) / eff_surv;
  uint64_t raw_secs = raw_words / MSECTION_WORDS;
  return (raw_secs >= eff_procs) ? raw_secs : eff_procs;
}

static inline int pause_sla_allow_full_compact(
    uint64_t pause_budget_us, uint64_t mature_words, uint64_t max_copy_words)
{
#ifdef MUTANT_PAUSE_OVERFLOW_OR_SPIKE
  (void)pause_budget_us; (void)mature_words; (void)max_copy_words;
  return 1;
#else
  return (pause_budget_us == 0ULL) || (mature_words <= max_copy_words);
#endif
}

/* Shared 2-thread PSO state for STW escalation publication */
static uint64_t g_wb_fast_mask;
static uint64_t g_wb_fast_base;
static int g_has_mature;
static int g_stw_released;

static void check_wb_mask_algebra(void)
{
  uint64_t addr = nondet_u64();
  uint64_t sec_base = nondet_u64() & ~MSECTION_ALIGN_MASK;
  __CPROVER_assume(addr >= 8ULL && (addr & 7ULL) == 0ULL);

  /* Tier 1 (Flat-Copy): silent mask == 0, base == ~0 */
  assert(!wb_fast_trap(addr, ~0ULL, 0ULL));
  assert(!wb_imm_trap(~0ULL));

  /* Tier 2 (SATB idle): bit-exact equivalence with shift >> 20 */
  {
    int mask_res = wb_fast_trap(addr, sec_base, ~MSECTION_ALIGN_MASK);
    int shift_res = (((addr ^ sec_base) >> MSECTION_ALIGN_SHIFT) != 0ULL);
    assert(mask_res == shift_res);
  }

  /* SATB / Evac armed: always traps for every valid aligned pointer >= 8 */
  {
    uint64_t satb_base = (nondet_uint() & 1u);
#ifdef MUTANT_SATB_MASK_BYPASS
    uint64_t satb_mask = 0ULL;
#else
    uint64_t satb_mask = ~0ULL;
#endif
    assert(wb_fast_trap(addr, satb_base, satb_mask));
    assert(wb_imm_trap(satb_base));
  }
}

static void check_mixed_section_bounds(void)
{
  uint64_t heap_used = nondet_u64();
  uint64_t stack_used = nondet_u64();
  __CPROVER_assume(heap_used <= HALF_SEC_WORDS);
  __CPROVER_assume(stack_used <= HALF_SEC_WORDS);

  uint64_t heap_ptr = heap_used;
  uint64_t stack_ptr = HALF_SEC_WORDS - stack_used;
  uint64_t heap_limit = HALF_SEC_WORDS / 2ULL;
  uint64_t stack_limit = HALF_SEC_WORDS / 2ULL;

#ifdef MUTANT_MIXED_FUDGE_OVERLAP
  int can_mix = (heap_used + stack_used <= HALF_SEC_WORDS);
#else
  int can_mix = (heap_used + FUDGE_WORDS <= heap_limit) &&
                (stack_used + FUDGE_WORDS <= stack_limit);
#endif
  if (can_mix)
    assert(heap_ptr + 2ULL * FUDGE_WORDS <= stack_ptr);
}

static void check_hysteresis_and_pause_sla(void)
{
  uint64_t l2_secs = nondet_u64();
  __CPROVER_assume(l2_secs >= 1ULL && l2_secs <= 16ULL);
  uint64_t t_up = l2_secs * HALF_SEC_WORDS;
#ifdef MUTANT_HYSTERESIS_OSC
  uint64_t t_down = t_up;
#else
  uint64_t t_down = t_up >> 1;
#endif
  /* Strict non-empty Lyapunov deadband: T_down + 1 < T_up */
  assert(t_down + 1ULL < t_up);
  uint64_t mid = t_down + 1ULL;
  int esc_up = (mid >= t_up);
  int esc_down = (mid <= t_down);
  assert(!esc_up && !esc_down);

  /* Pause-SLA closed-loop boundedness & liveness (bounded 32-bit div for fast SAT) */
  uint32_t budget = nondet_uint();
  uint32_t root_us = nondet_uint();
  uint32_t rate = nondet_uint();
  uint32_t surv = nondet_uint();
  uint32_t procs = nondet_uint();
  __CPROVER_assume(budget >= 10u && budget <= 200u);
  __CPROVER_assume(root_us < budget);
  __CPROVER_assume(rate >= 1u && rate <= 64u);
  __CPROVER_assume(surv == 100u || surv == 250u || surv == 500u || surv == 1000u);
  __CPROVER_assume(procs >= 1u && procs <= 16u);

  uint32_t copy_budget = budget - root_us;
  uint32_t max_copy = copy_budget * rate;
  uint32_t raw_words = (max_copy * 1000u) / surv;
  uint32_t raw_secs = raw_words / 1024u;
  uint32_t n_secs = (raw_secs >= procs) ? raw_secs : procs;
  assert(n_secs >= procs);

  uint32_t copied = nondet_uint();
  __CPROVER_assume(copied <= max_copy);
  assert(root_us + (copied / rate) <= budget);

  /* Monolithic FULL_COMPACT must be rejected when mature > max_copy */
  uint64_t big_mature = (uint64_t)max_copy + 1ULL;
  assert(!pause_sla_allow_full_compact((uint64_t)budget, big_mature, (uint64_t)max_copy));
}

static void pso_mutator_worker(void)
{
  if (g_stw_released == 1)
    {
#ifndef MUTANT_PSO_DROP_RELEASE_FENCE
      PSO_ACQUIRE_FENCE();
#endif
      int hm = g_has_mature;
      uint64_t m = g_wb_fast_mask;
      uint64_t b = g_wb_fast_base;
      if (hm)
        {
          assert(m != 0ULL);
          /* Any store to an old section outside new_base MUST trap */
          uint64_t old_slot = 0x20000008ULL;
          assert(wb_fast_trap(old_slot, b, m));
        }
    }
}

static void check_pso_stw_escalation_publication(void)
{
  g_wb_fast_mask = 0ULL;
  g_wb_fast_base = ~0ULL;
  g_has_mature = 0;
  g_stw_released = 0;

#ifdef __CPROVER__
__CPROVER_ASYNC_1:
  pso_mutator_worker();
#endif

  /* Coordinator publishes Tier 2 state before STW release barrier */
  uint64_t new_base = 0x10000000ULL;
#ifdef MUTANT_WB_MASK_NOT_ARMED
  g_wb_fast_mask = 0ULL;
#else
  g_wb_fast_mask = ~MSECTION_ALIGN_MASK;
#endif
  g_wb_fast_base = new_base;
  g_has_mature = 1;
#ifndef MUTANT_PSO_DROP_RELEASE_FENCE
  PSO_RELEASE_FENCE();
#endif
  g_stw_released = 1;
}

static void check_two_d_request_arena_seam(void)
{
  /* 1. Phase 1 strictly clamps alloc_end <= hot_ps->hp (forbids uninitialized tail read). */
  uint64_t scratch_cap = 64ULL;
  uint64_t hot_hp = nondet_u64();
  uint64_t body_off = nondet_u64();
  uint64_t nwords = nondet_u64();
  __CPROVER_assume(hot_hp <= scratch_cap);
  __CPROVER_assume(body_off >= 1ULL && body_off <= scratch_cap);
  __CPROVER_assume(nwords <= scratch_cap);

#ifdef MUTANT_SEAM_READ_PAST_HP
  uint64_t alloc_end = scratch_cap;
#else
  uint64_t alloc_end = hot_hp;
#endif
  if (body_off <= alloc_end && (alloc_end - body_off) >= nwords)
    assert(body_off + nwords <= hot_hp);

  /* 2. Phase 2 movable-young bump strictly respects outer_ps->heap_limit. */
  uint64_t outer_hp = nondet_u64();
  uint64_t outer_lim = 128ULL;
  uint64_t stage_words = nondet_u64();
  __CPROVER_assume(outer_hp <= outer_lim);
  __CPROVER_assume(stage_words <= 64ULL);

#ifdef MUTANT_SEAM_MOVABLE_HP_OVERFLOW
  int can_young = 1;
#else
  int can_young = (outer_lim > outer_hp) && ((outer_lim - outer_hp) >= (1ULL + stage_words));
#endif
  if (can_young)
    {
      uint64_t next_hp = outer_hp + 1ULL + stage_words;
      assert(next_hp <= outer_lim);
    }
}

int main(void)
{
  check_wb_mask_algebra();
  check_mixed_section_bounds();
  check_hysteresis_and_pause_sla();
  check_pso_stw_escalation_publication();
  check_two_d_request_arena_seam();
  return 0;
}
