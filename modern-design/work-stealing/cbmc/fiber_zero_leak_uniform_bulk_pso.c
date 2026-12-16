/*
 * protocol (runtime / runtime): CBMC 6.11 C11 Weak-Memory (--mm pso)
 * Bit-Exact Verification & Red-Team Mutant Suite for:
 * 1. `fiber_pick_pfree_rr` 64-bit shift/mask safety & uniform round-robin hit
 * 2. P-core-only I/O surplus & large-fanout spawn wakeup (zero E-core wake when eff_pc > 0;
 * deadlock-free fallback when eff_pc == 0)
 * 3. Non-bulk park `ensure_shard_covered_ex(allow_ecore = bulk || eff_pc == 0)`
 * concurrent Dekker race with driver_locked release under --mm pso
 *
 * Base verification (all 6 harnesses MUST PASS, RC=0):
 * for h in proof_rr_sound_complete proof_rr_no_starvation proof_surplus_p_only \
 * proof_spawn_large_fanout_p_only proof_zero_pcore_fallback proof_park_cover_dekker_pso; do
 * cbmc --mm pso --unwind 20 --function $h fiber_zero_leak_uniform_bulk_pso.c
 * done
 *
 * Red-Team mutants (ALL 5 MUST FAIL with RC=10):
 * -DMUTANT_RR_CTZ_ONLY (reverts RR to ctz -> fails proof_rr_no_starvation)
 * -DMUTANT_RR_BAD_SHIFT (omits % lim -> UB/wrong pick on start >= 64 -> fails proof_rr_sound_complete)
 * -DMUTANT_SURPLUS_WAKES_E (reverts surplus wake to wake e_bits -> fails proof_surplus_p_only)
 * -DMUTANT_SPAWN_CLIFF_64 (reverts qlen >= 64 cliff -> fails proof_spawn_large_fanout_p_only)
 * -DMUTANT_PARK_ALLOW_E_RPC (reverts park cover allow_ecore=1 in RPC -> fails proof_park_cover_dekker_pso)
 */

#include <stdint.h>
#include <assert.h>

extern unsigned int nondet_uint(void);
extern int nondet_int(void);
extern uint64_t nondet_u64(void);
extern void __CPROVER_assume(_Bool);

static inline void seq_fence(void) {
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
}

static inline int ctz64(uint64_t m) {
  assert(m != 0ULL);
  int i = 0;
  while ((m & (1ULL << (unsigned int)i)) == 0ULL) i++;
  return i;
}

/* Exact C helper going into io/reactor.scm */
static inline int fiber_pick_pfree_rr(uint64_t mask, int start, int lim) {
  if (mask == 0ULL) return -1;
#ifdef MUTANT_RR_CTZ_ONLY
  (void)start; (void)lim;
  return ctz64(mask);
#elif defined(MUTANT_RR_BAD_SHIFT)
  int s = start; /* BUG: no modulo lim, can shift >= 64! */
  uint64_t hi = (s < 64) ? (mask & (~0ULL << (unsigned int)s)) : 0ULL;
  return (hi != 0ULL) ? ctz64(hi) : -1; /* BUG: forgets wrap-around! */
#else
  int s = (lim > 0) ? (int)((unsigned int)start % (unsigned int)lim) : 0;
  if (s >= 64) s = 0;
  uint64_t hi = mask & (~0ULL << (unsigned int)s);
  return (hi != 0ULL) ? ctz64(hi) : ctz64(mask);
#endif
}

/* Harness 1: Bit-exact soundness & completeness over arbitrary 8-bit/16-bit masks & shifts */
void proof_rr_sound_complete(void) {
  int lim = 8;
  uint64_t raw = nondet_u64() & 0xFFULL;
  int start = nondet_int();
  __CPROVER_assume(start >= 0 && start <= 256);

  int picked = fiber_pick_pfree_rr(raw, start, lim);
  if (raw == 0ULL) {
    assert(picked == -1);
  } else {
    assert(picked >= 0 && picked < lim);
    assert((raw & (1ULL << (unsigned int)picked)) != 0ULL);
  }
}

/* Harness 2: Starvation-freedom for high P-core bits (wid 5, 6, 7) even when wid 0..4 are also parked */
void proof_rr_no_starvation(void) {
  uint64_t mask = 0xFFULL; /* all 8 P-cores parked */
  int high_wid = nondet_int();
  __CPROVER_assume(high_wid >= 4 && high_wid < 8);
  int picked = fiber_pick_pfree_rr(mask, high_wid, 8);
  assert(picked == high_wid);
}

/* Model of P-core-only surplus wakeup */
static inline int surplus_wake(int eff_pc, uint32_t p_bits, uint32_t e_bits, int *woke_e) {
  *woke_e = 0;
  if (p_bits != 0u) return 1;
#ifdef MUTANT_SURPLUS_WAKES_E
  if (e_bits != 0u) { *woke_e = 1; return 1; }
  return 0;
#else
  if (eff_pc <= 0 && e_bits != 0u) { *woke_e = 1; return 1; }
  return 0;
#endif
}

/* Harness 3: Surplus wake NEVER wakes E-cores when eff_pc > 0 */
void proof_surplus_p_only(void) {
  int eff_pc = nondet_int();
  __CPROVER_assume(eff_pc >= 1 && eff_pc <= 8);
  uint32_t p_bits = nondet_uint() & 0xFFu;
  uint32_t e_bits = 0xFu; /* E-cores parked */
  int woke_e = 0;
  (void)surplus_wake(eff_pc, p_bits, e_bits, &woke_e);
  assert(woke_e == 0);
}

/* Model of large-fanout spawn wake while I/O is armed */
static inline int spawn_wake_io(int eff_pc, int qlen, uint32_t p_bits, uint32_t e_bits, int *woke_e) {
  *woke_e = 0;
#ifdef MUTANT_SPAWN_CLIFF_64
  if (qlen >= 64) {
    if (p_bits != 0u) return 1;
    if (e_bits != 0u) { *woke_e = 1; return 1; }
    return 0;
  }
#endif
  (void)qlen;
  if (p_bits != 0u) return 1;
  if (eff_pc <= 0 && e_bits != 0u) { *woke_e = 1; return 1; }
  return 0;
}

/* Harness 4: Large-fanout spawn (qlen = 64..256) NEVER wakes E-cores when eff_pc > 0 */
void proof_spawn_large_fanout_p_only(void) {
  int eff_pc = 8;
  int qlen = nondet_int();
  __CPROVER_assume(qlen >= 1 && qlen <= 256);
  uint32_t p_bits = 0u; /* all 8 P-cores already active */
  uint32_t e_bits = 0xFu;
  int woke_e = 0;
  (void)spawn_wake_io(eff_pc, qlen, p_bits, e_bits, &woke_e);
  assert(woke_e == 0);
}

/* Harness 5: Zero-P-core fallback remains live */
void proof_zero_pcore_fallback(void) {
  int woke_e1 = 0, woke_e2 = 0;
  int r1 = surplus_wake(0, 0u, 0x3u, &woke_e1);
  int r2 = spawn_wake_io(0, 128, 0u, 0x3u, &woke_e2);
  assert(r1 == 1 && woke_e1 == 1);
  assert(r2 == 1 && woke_e2 == 1);
}

/* Concurrent PSO Dekker harness: P-core parker vs P-core blocking driver exiting */
static int g_waiters = 0;
static int g_driver_locked = 1;
static uint32_t g_p_bits = 0u;
static uint32_t g_e_bits = 0x1u;
static int g_woke_p = 0;
static int g_woke_e = 0;
static int g_driver_rechecked_waiters = 0;
static int g_done = 0;

static void driver_exit_thread(void) {
  /* Driver finishes kevent(0 events), releases driver_locked with SEQ_CST, then rechecks waiters */
  g_driver_locked = 0;
  seq_fence();
  int w = g_waiters;
  if (w > 0) {
    g_driver_rechecked_waiters = 1;
  }
  seq_fence();
  g_done = 1;
}

/* Harness 6: Non-bulk RPC park ensure_shard_covered_ex(allow_ecore = 0) under PSO */
void proof_park_cover_dekker_pso(void) {
  int bulk = 0;
  int eff_pc = 8;
#ifdef MUTANT_PARK_ALLOW_E_RPC
  int allow_e = 1;
#else
  int allow_e = (eff_pc <= 0 || bulk > 0);
#endif
  __CPROVER_ASYNC_1: driver_exit_thread();

  /* Parker publishes waiter with SEQ_CST, then loads driver_locked with SEQ_CST */
  __CPROVER_atomic_begin();
  g_waiters = g_waiters + 1;
  __CPROVER_atomic_end();
  seq_fence();
  int dl = g_driver_locked;
  int saw_driver_locked = (dl != 0);
  if (dl == 0) {
    if (g_p_bits != 0u) {
      g_woke_p = 1;
    } else if (allow_e && g_e_bits != 0u) {
      g_woke_e = 1;
    }
  }

  __CPROVER_assume(g_done == 1);
  seq_fence();
  /* 1. Zero E-core wake in non-bulk RPC when eff_pc > 0 */
  assert(g_woke_e == 0);
  /* 2. Dekker guarantee: either parker saw driver_locked==0 (and caller itself is an active P-core
        whose tick-15 / drain will poll), OR driver saw g_waiters > 0 after unlocking! */
  assert(!saw_driver_locked || g_driver_rechecked_waiters == 1);
}

int main(void) {
  proof_rr_sound_complete();
  proof_rr_no_starvation();
  proof_surplus_p_only();
  proof_spawn_large_fanout_p_only();
  proof_zero_pcore_fallback();
  proof_park_cover_dekker_pso();
  return 0;
}
