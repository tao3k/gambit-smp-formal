/*
 * CBMC PSO Verification Harness (`cbmc --mm pso --unwind 8`) for:
 * 1) Bounded Exclusive-Driver Pre-Block Micro-Repoll (`fiber_io_reactor_acquire_or_poll`):
 * exact `driver_locked` / `io_driver_bits` conservation across harvest, early-abort
 * (`stop | gp | cd | own_inbox > 0`), and blocking-sleep handoff; zero E-core spin.
 * 2) Affinity-Inbox Fairness in `%io-park-edge-and-pop-c!`:
 * LIFO yields to an occupied affinity inbox at `streak >= 8` even when `dq` is empty.
 * 3) Unified Demand-Proportional Surplus Wake (`0 / 1 / 2 / 3`) in `%io-driver-finish-batch!`.
 *
 * Includes 8 compile-time mutation flags (`-DMUTANT_1` .. `-DMUTANT_8`).
 */
#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);

static volatile uint32_t g_driver_locked = 0;
static volatile uint32_t g_driver_sleeping = 0;
static volatile uint32_t g_io_driver_bits = 0;

static int acquire_or_poll_sim(int allow_spin, int stop, int gp, int cd, int inbox, int ready_round) {
  if (stop != 0) return 0;
  g_driver_locked = 1u;
#if defined(MUTANT_1)
  /* Mutant 1: spin even on E-cores (allow_spin == 0) */
  int rounds = 3;
#elif defined(MUTANT_2)
  /* Mutant 2: disable P-core pre-block repoll completely */
  int rounds = 1;
#else
  int rounds = allow_spin ? 3 : 1;
#endif
  int executed = 0;
  for (int rp = 0; rp < rounds; rp++) {
    executed++;
    if (rp > 0) {
#if defined(MUTANT_3)
      /* Mutant 3: ignore own inbox_count > 0 during repoll early-abort */
      if (stop != 0 || gp > 0 || cd != 0) {
#elif defined(MUTANT_4)
      /* Mutant 4: leak driver_locked == 1 on early-abort */
      if (stop != 0 || gp > 0 || cd != 0 || inbox > 0) {
        return 0;
      }
      if (0) {
#else
      if (stop != 0 || gp > 0 || cd != 0 || inbox > 0) {
#endif
        g_driver_locked = 0u;
        return 0;
      }
    }
    if (rp == ready_round) {
#if defined(MUTANT_5)
      /* Mutant 5: leak driver_locked == 1 on harvest */
      return 1;
#else
      g_driver_locked = 0u;
      return 1;
#endif
    }
  }
  assert(allow_spin ? (executed == 3) : (executed == 1));
  g_driver_sleeping = 1u;
  g_io_driver_bits |= (1u << 0);
  return -1;
}

static int park_can_take_lifo(int lifo, int streak, int dq_empty, int has_ib) {
#if defined(MUTANT_6)
  /* Mutant 6: legacy bug — ignore has_ib when dq_empty, starving affinity inbox */
  return (lifo && (streak < 8 || dq_empty));
#else
  return (lifo && (streak < 8 || (dq_empty && !has_ib)));
#endif
}

static int finish_batch_surplus(int woken) {
#if defined(MUTANT_7)
  /* Mutant 7: legacy cap of 1 on large fanout woken >= 16 */
  return (woken >= 3) ? 1 : 0;
#elif defined(MUTANT_8)
  /* Mutant 8: over-wake 2 sleepers on small-RPC woken == 3 */
  return (woken >= 3) ? 2 : 0;
#else
  return (woken >= 16) ? 3 : ((woken >= 8) ? 2 : ((woken >= 3) ? 1 : 0));
#endif
}

int main(void) {
  /* 1. Verify exact lease conservation across all nondet acquire_or_poll paths */
  int allow_spin = nondet_int();
  int stop = nondet_int();
  int gp = nondet_int();
  int cd = nondet_int();
  int inbox = nondet_int();
  int ready_round = nondet_int();
  __CPROVER_assume(allow_spin == 0 || allow_spin == 1);
  __CPROVER_assume(stop == 0 || stop == 1);
  __CPROVER_assume(gp >= 0 && gp <= 2);
  __CPROVER_assume(cd == 0 || cd == 1);
  __CPROVER_assume(inbox >= 0 && inbox <= 2);
  __CPROVER_assume(ready_round >= -1 && ready_round <= 2);

  g_driver_locked = 0;
  g_driver_sleeping = 0;
  g_io_driver_bits = 0;

  int rc = acquire_or_poll_sim(allow_spin, stop, gp, cd, inbox, ready_round);
  if (rc < 0) {
    assert(g_driver_locked == 1u);
    assert(g_driver_sleeping == 1u);
    assert(g_io_driver_bits == 1u);
  } else {
    assert(g_driver_locked == 0u);
    assert(g_driver_sleeping == 0u);
    assert(g_io_driver_bits == 0u);
  }

  /* 2. Verify P-core repoll catches round-2 readiness without blocking FFI */
  g_driver_locked = 0; g_driver_sleeping = 0; g_io_driver_bits = 0;
  int rc_p = acquire_or_poll_sim(1, 0, 0, 0, 0, 2);
  assert(rc_p == 1 && g_driver_locked == 0u);

  /* 3. Verify P-core repoll aborts immediately when own inbox > 0 on round 1 */
  g_driver_locked = 0; g_driver_sleeping = 0; g_io_driver_bits = 0;
  int rc_ab = acquire_or_poll_sim(1, 0, 0, 0, 1, 2);
  assert(rc_ab == 0 && g_driver_locked == 0u);

  /* 4. Verify `%io-park-edge-and-pop-c!` LIFO yields to affinity inbox when streak >= 8 & dq empty */
  assert(park_can_take_lifo(1, 8, 1, 1) == 0);
  assert(park_can_take_lifo(1, 8, 1, 0) == 1);
  assert(park_can_take_lifo(1, 7, 1, 1) == 1);

  /* 5. Verify unified surplus wake tiers & small-RPC invariance */
  assert(finish_batch_surplus(2) == 0);
  assert(finish_batch_surplus(3) == 1);
  assert(finish_batch_surplus(7) == 1);
  assert(finish_batch_surplus(8) == 2);
  assert(finish_batch_surplus(16) == 3);

  return 0;
}
