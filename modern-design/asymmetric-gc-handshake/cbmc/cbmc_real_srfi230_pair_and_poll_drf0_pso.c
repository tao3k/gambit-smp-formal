/*
 * Direct-source CBMC PSO verification of production `lib/_conc/srfi230.h`
 * (DRF-0 atomic-pair publication & relaxed cell load, immediate-only enclave
 * isolation) and `include/_gambit/module_generation.h.in` /
 * `lib/_kernel/handlers.scm` (`___STACK_TRIPPED` relaxed hot poll paired with
 * cold `handler_stack_limit` acquire).
 *
 * Verifies under weak-memory PSO (`cbmc --mm pso`):
 *   1. Atomic-Pair Pointer Publication + Cell-Load DRF-0:
 *      Producer initializes immutable cons cell payload `(car=42, cdr=99)` and
 *      publishes it via `___srfi230_store_scmobj(..., ___SRFI230_MO_RELAXED)`
 *      (which upgrades heap-pointer stores RELAXED -> RELEASE). Consumer loads
 *      via `___srfi230_load_pair_cell(..., ___SRFI230_MO_RELAXED)` (minimum
 *      ACQUIRE) or `___srfi230_pair_cas(..., ___SRFI230_MO_RELAXED)` and reads
 *      `(car, cdr)` -> guaranteed `(42, 99)` AND C11 acquire synchronizes-with
 *      edge established before reading payload under PSO + ARM64/TSan DRF-0.
 *   2. `___STACK_TRIPPED` Relaxed Hot Poll + Cold Handler Acquire DRF-0:
 *      Remote processor publishes interrupt/handshake state `g_intr_payload = 77`
 *      then calls `___STACK_TRIP_ON()` (`___WORD_STORE_RELEASE(&ps->stack_trip,
 *      stack_start)`). Local processor polls `fp < ___WORD_LOAD_RELAXED(&ps->stack_trip)`;
 *      when tripped, cold `handler_stack_limit` executes
 *      `(void)___WORD_LOAD_ACQUIRE(&ps->stack_trip)` before reading
 *      `g_intr_payload` -> guaranteed `77` AND acquire synchronizes-with edge.
 *   3. Immediate-Only `___srfi230_store_imm` Enclave Isolation & Zero-Escape:
 *      Outside enclave, immediate store mutates slot without setting
 *      `local_young_escaped_` or invoking SATB/WB. Inside enclave
 *      (`zero_gc_region_active_ == 1`), `___SRFI230_PRE_WRITE_IMM` traps BEFORE
 *      mutating external memory.
 *   4. SATB-Capturing `___srfi230_store_scmobj` Acquire DRF-0:
 *      Producer initializes a cons cell `(car=42, cdr=99)` and publishes it via
 *      `___srfi230_store_scmobj(..., ___SRFI230_MO_RELAXED)` (upgraded to
 *      RELEASE). Consumer overwrites the same slot while `satb_active_ != 0`
 *      via `___srfi230_store_scmobj(..., ___SRFI230_MO_RELAXED)`, which
 *      exchanges out `oldval` with at least ACQUIRE before calling
 *      `___gc_satb_barrier_val` -> guaranteed C11 synchronizes-with edge before
 *      reading `oldval`'s header/fields.
 *
 * Adversarial Mutants (all 5 MUST be killed with rc=10 under cbmc --mm pso):
 *   -DMUTANT_PAIR_DROP_CELL_ACQUIRE : weakens `___srfi230_load_pair_cell` to relaxed load
 *   -DMUTANT_PAIR_DROP_PTR_RELEASE  : drops RELAXED->RELEASE upgrade on heap-pointer store
 *   -DMUTANT_POLL_DROP_COLD_ACQUIRE : drops cold acquire on `stack_trip` in handler
 *   -DMUTANT_IMM_ENCLAVE_BYPASS     : disables `___SRFI230_PRE_WRITE_IMM` enclave trap
 *   -DMUTANT_SATB_STORE_DROP_ACQUIRE: drops acquire ordering on SATB-capturing store xchg
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>

extern int nondet_int(void);

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef ___WORD ___SCMOBJ;
typedef int ___BOOL;

#define ___P(ansi, kr) ansi
#define ___CAST(t, v) ((t)(v))
#define ___EXPECT_FALSE(x) (x)
#define ___EXPECT_TRUE(x) (x)
#define ___VOLATILE volatile
#define ___FAL ((___SCMOBJ)0)
#define ___TRU ((___SCMOBJ)1)
#define ___tFIXNUM 0
#define ___TB 2
#define ___FIX(n) ((___SCMOBJ)((n) << ___TB))
#define ___MEM_ALLOCATED(x) (((x) & 3) == 1)

/* Tagged pair-cell IDs (low tag = 1 => ___MEM_ALLOCATED == 1) */
#define PAIR_INIT ((___SCMOBJ)((1 << 2) | 1))
#define PAIR_PUB  ((___SCMOBJ)((2 << 2) | 1))
#define PAIR_ALT  ((___SCMOBJ)((3 << 2) | 1))

static int g_pair_car[4];
static int g_pair_cdr[4];

#define ___CAR(x) ((___SCMOBJ)g_pair_car[(int)((x) >> 2)])
#define ___CDR(x) ((___SCMOBJ)g_pair_cdr[(int)((x) >> 2)])

typedef struct {
  int satb_active_;
  volatile ___WORD local_young_escaped_;
} ___mem_pstate;

typedef struct {
  volatile ___WORD stack_trip;
  ___WORD stack_limit;
  ___WORD stack_start;
  ___mem_pstate mem;
  int zero_gc_region_active_;
  int trap_triggered_;
} ___processor_state_struct;

typedef ___processor_state_struct *___processor_state;

static int g_imm_wb_calls;
static int g_satb_calls;
static int g_enclave_trapped;
static int g_acq_witness_pair;
static int g_acq_witness_poll;
static int g_acq_witness_satb_xchg;
static int g_satb_check_hdr_active;

static ___SCMOBJ g_pair_slot;
static ___SCMOBJ g_imm_slot;
static ___processor_state_struct g_ps_pub;
static ___processor_state_struct g_ps_cons;
static ___processor_state_struct g_ps_poll;

static void ___gc_satb_barrier_val(___processor_state ps, ___SCMOBJ val) {
  (void)ps;
  if (g_satb_check_hdr_active && val == PAIR_PUB) {
    assert(g_acq_witness_satb_xchg == 1);
    assert(___CAR(val) == (___SCMOBJ)42);
    assert(___CDR(val) == (___SCMOBJ)99);
  }
  g_satb_calls++;
}

static void ___gc_satb_imm_trap(___processor_state ps, ___WORD *slot_ptr) {
  (void)slot_ptr;
  if (ps->zero_gc_region_active_) {
    ps->trap_triggered_ = 1;
    g_enclave_trapped = 1;
  }
}

static void mock_gen_wb(___processor_state ps, ___SCMOBJ obj,
                        ___WORD *slot_ptr, ___SCMOBJ val) {
  (void)ps;
  (void)obj;
  (void)val;
  if (slot_ptr == (___WORD *)&g_imm_slot)
    g_imm_wb_calls++;
}

#define ___EXT(fn) fn
#define ___GC_WRITE_BARRIER(ps, obj, slot_ptr, val) \
  mock_gen_wb((ps), (obj), (slot_ptr), (val))

/* CBMC PSO atomic primitives matching lib/_conc/primitives.h semantics */
#define ___CONC_PRIMITIVES_H
#define ___CONC_ALWAYS_INLINE static inline
#define ___CONC_CPU_RELAX() ((void)0)
#define ___SHARED_MEMORY_BARRIER() \
  do { \
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence"); \
    g_acq_witness_satb_xchg = 1; \
  } while (0)

static inline ___WORD ___WORD_LOAD_RELAXED(volatile ___WORD *p) { return *p; }
static inline ___WORD ___WORD_LOAD_ACQUIRE(volatile ___WORD *p) {
  ___WORD v = *p;
  __CPROVER_fence("RRfence", "RWfence");
  if (p == (volatile ___WORD *)&g_pair_slot) g_acq_witness_pair = 1;
  if (p == &g_ps_poll.stack_trip) g_acq_witness_poll = 1;
  return v;
}
static inline void ___WORD_STORE_RELAXED(volatile ___WORD *p, ___WORD v) {
  *p = v;
}
static inline void ___WORD_STORE_RELEASE(volatile ___WORD *p, ___WORD v) {
  __CPROVER_fence("WWfence", "RWfence");
  *p = v;
}
static inline ___WORD ___WORD_XCHG_RELEASE(volatile ___WORD *p, ___WORD v) {
  ___WORD old;
  __CPROVER_atomic_begin();
  old = *p;
  *p = v;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RWfence");
  return old;
}
static inline ___WORD ___COMPARE_AND_SWAP_WORD(volatile ___WORD *p,
                                               ___WORD exp, ___WORD des) {
  ___WORD prev;
  __CPROVER_atomic_begin();
  prev = *p;
  if (prev == exp) *p = des;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  if (p == (volatile ___WORD *)&g_pair_slot) g_acq_witness_pair = 1;
  return prev;
}

/* Force fallback path using our CBMC PSO primitives above */
#define ___USE_emulated_sync 1

#ifdef MUTANT_IMM_ENCLAVE_BYPASS
#define ___SRFI230_PRE_WRITE_IMM(ps, slot_ptr) \
  do { (void)(ps); (void)(slot_ptr); } while (0)
#endif

/* Direct #include of production lib/_conc/srfi230.h */
#include "lib/_conc/srfi230.h"

/* Poll handshake state */
static int g_intr_payload;
static volatile int g_pub_done;
static volatile int g_trip_done;

static void enclave_checked_store_imm(___processor_state ps,
                                      ___SCMOBJ *slot, ___SCMOBJ val) {
  ___SRFI230_PRE_WRITE_IMM(ps, slot);
  if (ps->trap_triggered_) return;
  ___srfi230_store_imm(ps, slot, val, ___SRFI230_MO_RELAXED);
}

int main(void) {
  int scenario = nondet_int();
  __CPROVER_assume(scenario >= 0 && scenario <= 3);

  /* Common initial state (single 2-thread PSO instance per scenario) */
  g_pair_car[1] = 10; g_pair_cdr[1] = 20;
  g_pair_car[2] = 0;  g_pair_cdr[2] = 0;
  g_pair_car[3] = 7;  g_pair_cdr[3] = 8;
  g_pair_slot = PAIR_INIT;
  g_acq_witness_pair = 0;
  g_acq_witness_poll = 0;
  g_acq_witness_satb_xchg = 0;
  g_satb_check_hdr_active = (scenario == 3);

  g_ps_pub.mem.satb_active_ = 0;  g_ps_pub.mem.local_young_escaped_ = 0;
  g_ps_pub.zero_gc_region_active_ = 0; g_ps_pub.trap_triggered_ = 0;
  g_ps_cons.mem.satb_active_ = (scenario == 2 || scenario == 3) ? 1 : 0;
  g_ps_cons.mem.local_young_escaped_ = 0;
  g_ps_cons.zero_gc_region_active_ = 0; g_ps_cons.trap_triggered_ = 0;

  g_ps_poll.stack_limit = 100;
  g_ps_poll.stack_start = 400;
  g_ps_poll.stack_trip  = g_ps_poll.stack_limit;
  g_intr_payload = 0;

  g_pub_done = 0;
  g_trip_done = 0;

  __CPROVER_ASYNC_1: {
    if (scenario == 0) {
      /* Verification 1 producer: Atomic-Pair Pointer Publication */
      g_pair_car[2] = 42;
      g_pair_cdr[2] = 99;
#ifdef MUTANT_PAIR_DROP_PTR_RELEASE
      ___WORD_STORE_RELAXED((volatile ___WORD *)&g_pair_slot, PAIR_PUB);
#else
      ___srfi230_store_scmobj(&g_ps_pub, PAIR_INIT, &g_pair_slot,
                              PAIR_PUB, ___SRFI230_MO_RELAXED);
#endif
      __CPROVER_fence("WWfence", "RWfence");
      g_pub_done = 1;
    } else if (scenario == 1) {
      /* Verification 2 producer: Remote sibling publishes interrupt & trips stack */
      g_intr_payload = 77;
      ___WORD_STORE_RELEASE(&g_ps_poll.stack_trip, g_ps_poll.stack_start);
      g_trip_done = 1;
    } else if (scenario == 3) {
      /* Verification 4 producer: Publish heap cell for SATB-capturing store */
      g_pair_car[2] = 42;
      g_pair_cdr[2] = 99;
      ___srfi230_store_scmobj(&g_ps_pub, PAIR_INIT, &g_pair_slot,
                              PAIR_PUB, ___SRFI230_MO_RELAXED);
      g_pub_done = 1;
    }
  }

  if (scenario == 0) {
    /* =========================================================================
     * Verification 1: Atomic-Pair Pointer Publication + Cell-Load DRF-0
     * ========================================================================= */
    int use_cas = nondet_int();
    ___SCMOBJ seen;
    if (use_cas) {
      seen = ___srfi230_pair_cas(&g_ps_cons, PAIR_INIT, &g_pair_slot,
                                 (___SCMOBJ)10, (___SCMOBJ)20,
                                 PAIR_ALT, ___SRFI230_MO_RELAXED);
    } else {
#ifdef MUTANT_PAIR_DROP_CELL_ACQUIRE
      seen = ___WORD_LOAD_RELAXED((volatile ___WORD *)&g_pair_slot);
#else
      seen = ___srfi230_load_pair_cell(&g_pair_slot, ___SRFI230_MO_RELAXED);
#endif
    }
    if (seen == PAIR_PUB) {
      assert(g_acq_witness_pair == 1);
      assert(___CAR(seen) == (___SCMOBJ)42);
      assert(___CDR(seen) == (___SCMOBJ)99);
    }
    __CPROVER_assume(g_pub_done == 1);
  } else if (scenario == 1) {
    /* =========================================================================
     * Verification 2: ___STACK_TRIPPED Relaxed Poll + Cold Handler Acquire DRF-0
     * ========================================================================= */
    ___WORD fp = 250; /* stack_limit <= fp < stack_start */
    /* Hot poll path: relaxed load (___STACK_TRIPPED) */
    if (fp < ___WORD_LOAD_RELAXED(&g_ps_poll.stack_trip)) {
      /* Cold handler_stack_limit path: acquire pairs with ___STACK_TRIP_ON() */
#ifndef MUTANT_POLL_DROP_COLD_ACQUIRE
      (void)___WORD_LOAD_ACQUIRE(&g_ps_poll.stack_trip);
#endif
      assert(g_acq_witness_poll == 1);
      assert(g_intr_payload == 77);
    }
    __CPROVER_assume(g_trip_done == 1);
  } else if (scenario == 2) {
    /* =========================================================================
     * Verification 3: Immediate-Only Enclave Isolation & Zero-Escape Invariant
     * ========================================================================= */
    g_imm_slot = ___FIX(11);
    g_imm_wb_calls = 0;
    g_satb_calls = 0;
    g_enclave_trapped = 0;

    /* Outside enclave: immediate store never touches SATB/WB or local_young_escaped_ */
    ___srfi230_store_imm(&g_ps_cons, &g_imm_slot, ___FIX(22), ___SRFI230_MO_RELAXED);
    assert(g_imm_slot == ___FIX(22));
    assert(g_ps_cons.mem.local_young_escaped_ == 0);
    assert(g_imm_wb_calls == 0);
    assert(g_satb_calls == 0);

    /* Inside enclave: immediate-only path MUST fail-closed trap BEFORE mutation */
    g_ps_cons.zero_gc_region_active_ = 1;
    g_ps_cons.trap_triggered_ = 0;
    enclave_checked_store_imm(&g_ps_cons, &g_imm_slot, ___FIX(33));
    assert(g_enclave_trapped == 1);
    assert(g_imm_slot == ___FIX(22));
  } else {
    /* =========================================================================
     * Verification 4: SATB-Capturing ___srfi230_store_scmobj Acquire DRF-0
     * Reproduces TSan CI race when ___srfi230_store_scmobj(..., RELAXED) under
     * satb_active_ != 0 exchanges out a freshly published pointer without acquire
     * before ___gc_satb_barrier_val reads its header.
     * ========================================================================= */
#ifdef MUTANT_SATB_STORE_DROP_ACQUIRE
    {
      ___SCMOBJ oldv = ___WORD_XCHG_RELEASE((volatile ___WORD *)&g_pair_slot, PAIR_ALT);
      if (___MEM_ALLOCATED(oldv))
        ___gc_satb_barrier_val(&g_ps_cons, oldv);
    }
#else
    ___srfi230_store_scmobj(&g_ps_cons, PAIR_INIT, &g_pair_slot,
                            PAIR_ALT, ___SRFI230_MO_RELAXED);
#endif
    __CPROVER_assume(g_pub_done == 1);
  }

  return 0;
}
