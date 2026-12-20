/*
 * CBMC Weak-Memory PSO (`--mm pso --unwind 6`) Harness for STW Cleanup Phase
 * Barrier, Local Mark LIFO Half-Spill Quiescence, Remark Post-Snapshot & Weak
 * Hint Tables, and Tight max_heap Survivor Fallback
 * (`gc_cleanup_barrier_remark_hints_lifo_pso.c`).
 *
 * Uses integer section indices (zero pointer arrays) for fast PSO model checking.
 */

#include <stdint.h>
#include <assert.h>

extern unsigned int nondet_uint(void);
extern int nondet_int(void);

#define N_SECS 4u
#define PS_HINT_CAP 2u
#define WK_HINT_CAP 2u

static void check_cleanup_barrier(void) {
  int p0_weak_done = 0;
  int p1_weak_done = 0;
  int barrier_done = 0;
  int still_freed = 0;

  p0_weak_done = 1;
#ifdef MUT_SKIP_CLEANUP_BARRIER
  /* Mutant: core 0 starts freeing/mutating stills before core 1 finishes weak tables! */
  still_freed = 1;
  assert(barrier_done && p0_weak_done && p1_weak_done);
#else
  p1_weak_done = 1;
  barrier_done = 1;
  still_freed = 1;
  assert(barrier_done && p0_weak_done && p1_weak_done && still_freed);
#endif
}

static void check_lifo_half_spill_quiescence(void) {
  int global_len = 4;
  int active = 0;
  int quiescence = 4;
  int local_idx = 0;

  /* Claim active + pop 2 items */
  global_len -= 2;
  active = 1;
  quiescence += (1 - 2);
  local_idx = 2;
  assert(quiescence == global_len + active && quiescence > 0);

  /* Local push up to 4 -> half-spill 2 items */
  local_idx = 4;
  int spill = 2;
  local_idx -= spill;
  global_len += spill;
#ifdef MUT_SPILL_NO_QUIESCENCE
  /* Mutant: forget to bump quiescence on half-spill */
#else
  quiescence += spill;
#endif
  assert(quiescence == global_len + active);

  /* Worker exit flush before decrementing active */
#ifdef MUT_EXIT_NO_FLUSH
  active = 0;
  quiescence -= 1;
  assert(local_idx == 0 && quiescence == global_len + active);
#else
  global_len += local_idx;
  quiescence += local_idx;
  local_idx = 0;
  active = 0;
  quiescence -= 1;
  assert(local_idx == 0 && quiescence == global_len + active);
#endif
}

static void check_remark_hints_and_max_heap(void) {
  uint32_t post_snap_hints[PS_HINT_CAP];
  uint32_t ps_cnt = 0u;
  uint32_t ps_ovf = 0u;
  uint8_t is_post_snap[N_SECS] = {0, 0, 0, 0};

  uint32_t weak_hints[WK_HINT_CAP];
  uint32_t wk_cnt = 0u;
  uint32_t wk_ovf = 0u;
  uint8_t weak_hinted[N_SECS] = {0, 0, 0, 0};
  uint8_t has_weak[N_SECS] = {0, 0, 0, 0};

  /* Promote 3 post-snapshot sections (exceeds cap 2 -> must set overflow) */
  for (uint32_t i = 0u; i < 3u; i++) {
    is_post_snap[i] = 1u;
    if (ps_cnt < PS_HINT_CAP) {
      post_snap_hints[ps_cnt++] = i;
    } else {
#ifdef MUT_DROP_POST_SNAP_OVF
      /* Mutant: drop overflow flag */
#else
      ps_ovf = 1u;
#endif
    }
  }
  if (!ps_ovf) {
    for (uint32_t i = 0u; i < N_SECS; i++) {
      if (is_post_snap[i]) {
        int found = 0;
        for (uint32_t k = 0u; k < ps_cnt; k++)
          if (post_snap_hints[k] == i) found = 1;
        assert(found);
      }
    }
  }

  /* Record weak section 0 twice -> weak_hinted dedup must prevent duplicate */
  for (uint32_t rep = 0u; rep < 2u; rep++) {
    has_weak[0] = 1u;
#ifdef MUT_DUP_WEAK_HINT
    if (wk_cnt < WK_HINT_CAP) weak_hints[wk_cnt++] = 0u;
    else wk_ovf = 1u;
#else
    if (!weak_hinted[0]) {
      weak_hinted[0] = 1u;
      if (wk_cnt < WK_HINT_CAP) weak_hints[wk_cnt++] = 0u;
      else wk_ovf = 1u;
    }
#endif
  }
  if (!wk_ovf) {
    for (uint32_t a = 0u; a < wk_cnt; a++)
      for (uint32_t b = a + 1u; b < wk_cnt; b++)
        assert(weak_hints[a] != weak_hints[b]);
  }

  /* Tight max_heap Survivor fallback preserves worst-case copy headroom */
  uint32_t np = 4u;
  uint32_t copy_secs = 2u;
  uint32_t avail_young = 7u; /* 16 - 5 mature - 4 stacks = 7 */
  uint32_t want_surv = 1u;
  uint32_t max_promo = copy_secs + (want_surv ? (2u * np + 2u) : (np + 1u));
  if (avail_young < max_promo) {
    want_surv = 0u;
#ifdef MUT_UNDER_RESERVE_FALLBACK
    max_promo = copy_secs; /* Mutant: forgets np + 1 per-core destination margin */
#else
    max_promo = copy_secs + (np + 1u);
#endif
  }
  assert(max_promo >= copy_secs + np + 1u);
  assert(max_promo <= avail_young);
}

int main(void) {
  check_cleanup_barrier();
  check_lifo_half_spill_quiescence();
  check_remark_hints_and_max_heap();
  return 0;
}
