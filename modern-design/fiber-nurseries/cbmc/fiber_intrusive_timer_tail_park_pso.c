/*
 * protocol / runtime / runtime:
 * CBMC Weak-Memory PSO Verification + 8 Mutants (1-to-1 with v3):
 * 1. Intrusive 6-slot Timer-Node Lifecycle (inbox -> heap -> to-fire ->
 * concurrent CAS(0->1) fire vs cancel under PSO -> nursery-fenced
 * sleep-node recycle).
 * 2. Zero-Cons `%tw-drain-locked!` `had-work?` recording & `fk-pool`
 * nursery pre-refill before `fiber-sleep!` capture.
 * 3. Tail-Call Untimed Edge-Park boolean return domain (`#t | #f`).
 * 4. Inlined Pure-ASCII Line-Slice SWAR/scalar check (rejecting byte >= 128).
 *
 * Uses strictly direct-global volatile atomics with __CPROVER_atomic_begin/end
 * and full fences for sound `cbmc --mm pso --unwind 8` verification.
 *
 * Base (MUTANT=0): must exit 0 (VERIFICATION SUCCESSFUL).
 * Mutants 1..8: each must fail with exit 10 (VERIFICATION FAILED):
 * MUTANT 1: Fail to clear slot-5 `next` link during inbox->heap ingest
 * MUTANT 2: Recycle mature sleep node across GC epoch (bypass nursery fence)
 * MUTANT 3: Recycle non-sleep cancellable timeout node into sleep-pool
 * MUTANT 4: Non-atomic state check instead of CAS(0->1) on concurrent fire/cancel
 * MUTANT 5: Omit `batch != #f` term in zero-cons `tw.had-work?` hysteresis
 * MUTANT 6: Omit `fk-pool` pre-refill when empty before `fiber-sleep!` capture
 * MUTANT 7: Return non-boolean sentinel on untimed edge-park tail-call wake
 * MUTANT 8: ASCII fast path accepts byte >= 128 without UTF-8 fallback
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *, const char *, const char *, const char *, const char *);
extern int nondet_int(void);
extern unsigned int nondet_uint(void);

static inline void fence_sc(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WRcumul");
}

/* --- Direct globals for Scenario A: Intrusive Timer Node + Concurrent Cancel vs Fire --- */
volatile int g_node_phase = 0;     /* 0=FREE, 1=IN_INBOX, 2=IN_HEAP, 3=TO_FIRE */
volatile int g_node_state = 0;     /* 0=ACTIVE, 1=CLAIMED */
volatile int g_node_next_link = 0; /* 0=cleared, 1=linked */
volatile int g_node_gen = 1;
volatile int g_node_owner = 0;
volatile int g_node_pool_w = -1;
volatile int g_gc_epoch = 1;
volatile int g_fire_won = 0;
volatile int g_cancel_won = 0;
volatile int g_t1_done = 0;
volatile int g_t2_done = 0;

static void scenario_intrusive_timer(void) {
  int is_sleep = nondet_int() ? 1 : 0;
  int alloc_w = nondet_int() ? 1 : 0;
  int fire_w = nondet_int() ? 1 : 0;
  int do_gc = nondet_int() ? 1 : 0;

  g_gc_epoch = 1;
  g_node_phase = 1;
  g_node_state = 0;
  g_node_next_link = 1;
  g_node_gen = 1;
  g_node_owner = alloc_w;
  g_node_pool_w = -1;
  g_fire_won = 0;
  g_cancel_won = 0;
  g_t1_done = 0;
  g_t2_done = 0;
  fence_sc();

  /* Phase 1 -> 2: Ingest from intrusive inbox into heap under heap-lock. */
#if MUTANT == 1
  g_node_phase = 2;
#else
  g_node_next_link = 0;
  fence_sc();
  g_node_phase = 2;
#endif
  /* Invariant I1: slot-5 link must be cleared while in heap. */
  assert(g_node_next_link == 0);

  if (do_gc) {
    g_gc_epoch = 2;
    fence_sc();
  }

  /* Phase 2 -> 3: Pop expired root into private intrusive to-fire list. */
  g_node_next_link = 1;
  g_node_phase = 3;
  fence_sc();

  /* Concurrent external cancel (only for non-sleep timeout nodes) vs fire under PSO. */
  __CPROVER_ASYNC_1: {
    if (!is_sleep) {
      int won = 0;
      __CPROVER_atomic_begin();
      if (g_node_state == 0) {
        g_node_state = 1;
        won = 1;
      }
      __CPROVER_atomic_end();
      fence_sc();
      g_cancel_won = won;
    }
    fence_sc();
    g_t1_done = 1;
  }

  /* Fire path on carrier `fire_w`: clear slot-5 link, claim CAS(0->1), maybe recycle. */
  g_node_next_link = 0;
  fence_sc();
  {
    int won = 0;
#if MUTANT == 4
    if (g_node_state == 0) {
      g_node_state = 1;
      won = 1;
    }
#else
    __CPROVER_atomic_begin();
    if (g_node_state == 0) {
      g_node_state = 1;
      won = 1;
    }
    __CPROVER_atomic_end();
#endif
    fence_sc();
    g_fire_won = won;
    g_node_phase = 0;

    int cur_epoch = g_gc_epoch;
#if MUTANT == 2
    int in_nursery = (g_node_owner == fire_w);
#else
    int in_nursery = (g_node_gen == cur_epoch && g_node_owner == fire_w);
#endif

#if MUTANT == 3
    if (won && in_nursery) {
      g_node_pool_w = fire_w;
    }
#else
    if (won && is_sleep && in_nursery) {
      g_node_pool_w = fire_w;
    }
#endif
    fence_sc();
    g_t2_done = 1;
  }

  if (g_t1_done && g_t2_done) {
    fence_sc();
    /* Invariant I4: cancel and fire are strictly mutually exclusive. */
    assert(!(g_cancel_won && g_fire_won));
    /* Invariant I2 & I3: only nursery-resident sleep nodes enter carrier pool. */
    if (g_node_pool_w != -1) {
      assert(is_sleep == 1);
      assert(g_node_gen == g_gc_epoch);
      assert(g_node_owner == g_node_pool_w);
      assert(g_node_next_link == 0);
    }
  }
}

/* --- Scenario B: Zero-Cons Drain Hysteresis & FK-Pool Pre-Refill --- */
volatile int g_tw_had_work = 0;
volatile int g_fk_pool_len = 0;
volatile int g_fk_pool_gen = 0;

static void scenario_drain_and_prefill(void) {
  int has_batch = nondet_int() ? 1 : 0;
  int has_fired = nondet_int() ? 1 : 0;
#if MUTANT == 5
  g_tw_had_work = has_fired;
#else
  g_tw_had_work = (has_batch || has_fired) ? 1 : 0;
#endif
  assert(g_tw_had_work == ((has_batch || has_fired) ? 1 : 0));

  int epoch = 2;
  g_fk_pool_len = nondet_int() ? 0 : 1;
  g_fk_pool_gen = nondet_int() ? 1 : 2;
#if MUTANT == 6
  /* Bug: skip pre-refill when empty/stale before sleep capture! */
#else
  if (g_fk_pool_len == 0 || g_fk_pool_gen != epoch) {
    g_fk_pool_len = 1;
    g_fk_pool_gen = epoch;
  }
#endif
  assert(g_fk_pool_len >= 1 && g_fk_pool_gen == epoch);
}

/* --- Scenario C: Tail-Call Untimed Edge-Park Boolean Return Domain --- */
static void scenario_tail_park_return_domain(void) {
  int wake_kind = nondet_int(); /* 0=ready, 1=closed, 2=retry-gen-adv */
  if (wake_kind < 0 || wake_kind > 2) wake_kind = 0;
  int ret_val;
  if (wake_kind == 0) ret_val = 1;       /* #t */
  else if (wake_kind == 1) ret_val = 0;  /* #f */
  else {
#if MUTANT == 7
    ret_val = 2; /* Non-boolean sentinel breaks tail-call `(if (%io-wait-fd-edge!...)...)`! */
#else
    ret_val = 1; /* #t */
#endif
  }
  assert(ret_val == 0 || ret_val == 1);
}

/* --- Scenario D: Inlined Pure-ASCII Line-Slice SWAR/Scalar Check --- */
static void scenario_ascii_line_check(void) {
  uint8_t b0 = (uint8_t)nondet_uint();
  uint8_t b1 = (uint8_t)nondet_uint();
  int ok = 1;
#if MUTANT == 8
  if (b0 >= 128) ok = 0;
#else
  if (b0 >= 128 || b1 >= 128) ok = 0;
#endif
  if (ok) {
    assert(b0 < 128 && b1 < 128);
  }
}

int main(void) {
  scenario_intrusive_timer();
  scenario_drain_and_prefill();
  scenario_tail_park_return_domain();
  scenario_ascii_line_check();
  return 0;
}
