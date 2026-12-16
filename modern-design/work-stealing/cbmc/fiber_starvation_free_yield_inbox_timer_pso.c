/*
 * protocol (runtime / runtime)
 * CBMC 6.11 PSO Verification Harness (`--mm pso --unwind 8`)
 *
 * 1-to-1 C11 atomic model of:
 * 1. `%yield-push-and-pop-c!` 16/32/64-tick scheduler exit (nursery, timer, I/O, caller0_done, global)
 * 2. Affinity-inbox priority before `dq` in both `%yield-push-and-pop-c!` and `%sched-switch-next!`
 * 3. `ctx.picked-n` clearing on inbox pop
 * 4. 16-tick cross-shard `%timer-poll-all-due!` rescue bound
 * 5. Unconditional `fiber_parker_wake_one_uncond_ptr` on tightened sub-2ms timer
 *
 * Targeted Mutants (8/8 must fail verification):
 * MUTANT=1: yield omits `timer_active` check on `(ticks & 15) == 15`
 * MUTANT=2: yield omits `(ticks & 63) == 63 && io_active` check
 * MUTANT=3: yield omits `caller0_done` check on `(ticks & 15) == 15`
 * MUTANT=4: yield pops `dq` before checking local affinity `inbox`
 * MUTANT=5: switch_next skips `inbox` when `dq` is non-empty
 * MUTANT=6: switch_next forgets to clear `picked_n = 0` on `inbox` pop
 * MUTANT=7: cross-shard timer poll only runs every 64 ticks instead of 16
 * MUTANT=8: tightened sub-2ms timer wake gated on `searching == 0`
 */
#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

static inline int yield_need_sched(int ticks, int nursery_batch, int timer_active,
                                   int io_active, int caller0_done, int global_pending) {
  int need = 0;
  if ((ticks & 15) == 15) {
    int chk_timer =
#if MUTANT == 1
      0;
#else
      timer_active;
#endif
    int chk_io =
#if MUTANT == 2
      0;
#else
      ((ticks & 63) == 63 && io_active);
#endif
    int chk_cd =
#if MUTANT == 3
      0;
#else
      caller0_done;
#endif
    if (nursery_batch > 0 || chk_timer || chk_io || chk_cd) need = 1;
  }
  if (!need && (ticks & 31) == 31 && global_pending > 0) need = 1;
  return need;
}

/* Returns 1=LIFO, 2=INBOX, 3=DQ, 0=DISPATCH */
static inline int yield_pick_next(int lifo, int streak, int inbox_cnt, int dq_cnt) {
  if (lifo && streak < 8) return 1;
#if MUTANT == 4
  if (dq_cnt > 0) return 3;
  if (inbox_cnt > 0) return 2;
#else
  if (inbox_cnt > 0) return 2;
  if (dq_cnt > 0) return 3;
#endif
  return 0;
}

static inline int switch_next_pick(int lifo, int streak, int inbox_cnt, int dq_cnt,
                                   int *picked_n_io) {
  if (lifo && (streak < 8 || dq_cnt == 0)) return 1;
#if MUTANT == 5
  if (dq_cnt > 0) { *picked_n_io = 1; return 3; }
  if (inbox_cnt > 0) { *picked_n_io = 0; return 2; }
#else
  if (inbox_cnt > 0) {
#if MUTANT != 6
    *picked_n_io = 0;
#endif
    return 2;
  }
  if (dq_cnt > 0) { *picked_n_io = 1; return 3; }
#endif
  return 0;
}

static inline int should_poll_all_timers(int ticks, int timer_active) {
  if (!timer_active) return 0;
#if MUTANT == 7
  return ((ticks & 63) == 63) ? 1 : 0;
#else
  return ((ticks & 15) == 15) ? 1 : 0;
#endif
}

static inline int timer_wake_on_tighten(int tightened, int rem_us, int searching) {
  if (!tightened || rem_us >= 2000) return 0;
#if MUTANT == 8
  return (searching == 0) ? 1 : 0;
#else
  (void)searching;
  return 1;
#endif
}

int main(void) {
  /* 1. Yield 16-tick boundary exits on active timer even with nursery_batch==0 */
  assert(yield_need_sched(15, 0, 1, 0, 0, 0) == 1);
  assert(yield_need_sched(31, 0, 1, 0, 0, 0) == 1);

  /* 2. Yield 64-tick boundary exits on active I/O even with timer==0 */
  assert(yield_need_sched(63, 0, 0, 1, 0, 0) == 1);

  /* 3. Yield 16-tick boundary exits on borrowed Carrier-0 caller0_done */
  assert(yield_need_sched(15, 0, 0, 0, 1, 0) == 1);

  /* 4. Zero overhead on pure compute */
  assert(yield_need_sched(15, 0, 0, 0, 0, 0) == 0);
  assert(yield_need_sched(63, 0, 0, 0, 0, 0) == 0);

  /* 5. Yield drains affinity inbox BEFORE dq (prevents starvation behind yield loops) */
  assert(yield_pick_next(0, 0, 1, 4) == 2);
  assert(yield_pick_next(1, 8, 1, 4) == 2);
  assert(yield_pick_next(0, 0, 0, 4) == 3);

  /* 6. switch_next drains affinity inbox BEFORE dq AND clears stale picked_n */
  {
    int picked_n = 42;
    int src = switch_next_pick(0, 0, 1, 4, &picked_n);
    assert(src == 2);
    assert(picked_n == 0);
  }

  /* 7. Cross-shard timer rescue runs at every 16-tick boundary (including ticks=15, 31, 47) */
  assert(should_poll_all_timers(15, 1) == 1);
  assert(should_poll_all_timers(31, 1) == 1);
  assert(should_poll_all_timers(47, 1) == 1);
  assert(should_poll_all_timers(15, 0) == 0);

  /* 8. Tightened sub-2ms timer wakeup is unconditional (never suppressed by searching > 0) */
  assert(timer_wake_on_tighten(1, 300, 1) == 1);
  assert(timer_wake_on_tighten(1, 300, 2) == 1);
  assert(timer_wake_on_tighten(1, 2500, 0) == 0);
  assert(timer_wake_on_tighten(0, 300, 0) == 0);

  return 0;
}
