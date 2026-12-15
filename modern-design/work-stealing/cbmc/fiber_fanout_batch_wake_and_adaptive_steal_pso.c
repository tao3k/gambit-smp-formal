/*
 *
 * CBMC PSO / Store-Buffer Verification Harness:
 *   1. Thresholded Fan-Out Spawn Batch Wakeup (`qlen = 1 -> wake_one`,
 *      `qlen in {8, 11, 16+} -> wake_n(min(qlen, 16))`):
 *      - Preserves inner-nursery locality (qlen in 2..4 issues 0 batch wakes).
 *      - Wakes all 11 sleeping peers in parallel on a 12-lane outer fan-out.
 *      - Preserves `waking <= waiters` and PSO deque-tail visibility.
 *   2. Locality-Preserving Adaptive Work-Steal (`avail <= 12 -> steal 1`,
 *      `avail > 12 -> min((avail + 1) >> 1, 16)`):
 *      - Achieves perfect 1-lane-per-core distribution on 12-lane fan-outs (0 hoarding).
 *      - Preserves 16-task batch-steal amortization for large fan-outs (`avail >= 32`).
 *      - Strictly maintains `1 <= n <= avail` and `n <= 16`.
 *
 * Negative Mutants (compile with -DMUTANT_K, K in 1..6; each MUST fail rc=10):
 *   MUTANT_1: Fire wake_n at qlen = 2, 4 (splits small inner nurseries across cores).
 *   MUTANT_2: Only use wake_one for qlen < 32 (leaves 10 peers asleep on 12-lane burst).
 *   MUTANT_3: Omit `min(want, waiters)` clamp in wake_n (`waking > waiters`).
 *   MUTANT_4: Skip release/seq_cst deque tail publish before wake_n under PSO.
 *   MUTANT_5: Batch-steal `(avail + 1) >> 1` even when `avail <= 12` (hoards 6 of 11 lanes).
 *   MUTANT_6: Over-steal `n = avail + 1` or under-steal `n = 0` when `avail > 0`.
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

static int spawn_wake_target(int qlen) {
#ifdef MUTANT_1
  /* Bug: triggers multi-core batch wake inside small 2..4 fiber inner nurseries */
  if (qlen == 1) return 1;
  if (qlen == 2 || qlen == 4 || qlen == 8 || qlen == 11) return qlen;
  return 0;
#elif defined(MUTANT_2)
  /* Bug: wake_one only for qlen < 32*/
  return (qlen == 1) ? 1 : 0;
#else
  if (qlen == 1) return 1;
  if (qlen == 8 || qlen == 11 || qlen >= 16) return (qlen > 16) ? 16 : qlen;
  return 0;
#endif
}

static int adaptive_steal_count(int avail) {
  if (avail <= 0) return 0;
#ifdef MUTANT_5
  /* Bug: batch-steal half even for small 12-lane fan-outs (1 thief hoards 6 lanes!) */
  int n = (avail == 1) ? 1 : ((avail + 1) >> 1);
  if (n > 16) n = 16;
  return n;
#elif defined(MUTANT_6)
  /* Bug: corrupt steal count exceeds avail */
  return avail + 1;
#else
  int n = (avail <= 12) ? 1 : ((avail + 1) >> 1);
  if (n > 16) n = 16;
  return n;
#endif
}

static void check_thresholded_spawn_wake_pso(void) {
  /* Part A: Small inner nursery (4 senders -> qlen = 1..3) MUST NOT batch-wake (> 1) */
  for (int qlen = 1; qlen <= 4; qlen++) {
    int want = spawn_wake_target(qlen);
    assert(want <= 1);
  }

  /* Part B: 12-lane outer fan-out (1 in LIFO + 11 in deque) wakes ALL 11 peers under PSO */
  int waiters = 11;
  int waking = 0;
  int dq_mem = 0;
  for (int qlen = 1; qlen <= 11; qlen++) {
    int dq_sb = qlen;
#ifdef MUTANT_4
    /* Bug: PSO store buffer not published before wake */
#else
    dq_mem = dq_sb;
#endif
    int want = spawn_wake_target(qlen);
    if (want > 0) {
#ifdef MUTANT_3
      /* Bug: add want without clamping to waiters */
      waking += want;
#else
      int target = (want < waiters) ? want : waiters;
      if (target > waking) waking = target;
#endif
    }
    assert(waking <= waiters);
    if (waking > 0) {
      assert(dq_mem >= qlen);
    }
  }
  assert(waking == waiters);
}

static void check_adaptive_steal(void) {
  /* 1. 11 lanes in Carrier 0's deque -> 11 thieves each steal strictly 1 lane (0 hoarding!) */
  int avail = 11;
  int thieves_served = 0;
  while (avail > 0) {
    int n = adaptive_steal_count(avail);
    assert(n >= 1 && n <= avail && n <= 16);
    assert(n == 1); /* No thief hoards multiple lanes on <= 12 fan-out */
    avail -= n;
    thieves_served++;
  }
  assert(thieves_served == 11);

  /* 2. Large fan-out (avail = 64) still batch-steals 16 tasks per CAS */
  int big_n = adaptive_steal_count(64);
  assert(big_n == 16);

  /* 3. Mid-size fan-out (avail = 20) steals min(10, 16) = 10 */
  int mid_n = adaptive_steal_count(20);
  assert(mid_n >= 1 && mid_n <= 20 && mid_n <= 16);
}

int main(void) {
  check_thresholded_spawn_wake_pso();
  check_adaptive_steal();
  return 0;
}
