/*
 * Program P98 (Stage M146 / Phase C199):
 * CBMC 6.11 PSO Bit-Exact C11 Model for Cross-Carrier Active Stack Floor Reclaim,
 * Expanded Circular Stack Wrap-Around (32 frames / 384 words), and
 * Full-Suffix Transfer under Concurrent Remote Steals (`copy_gate` + `source_pins`).
 *
 * Mirrors exact C expressions in `lib/_mem/allocation-limits.inc` and
 * `lib/_mem/heap-sections.inc`.
 *
 * Blue build:
 *   cbmc --mm pso --object-bits 12 --unwind 16 --unwinding-assertions \
 *        fiber_p98_stack_wrap_reclaim_pso.c
 *
 * Red-team mutants (each MUST FAIL with RC=10):
 *   -DRED_MUTANT=1  : floor reclaim uses raw_high >= floor instead of raw_low >= floor
 *   -DRED_MUTANT=2  : wrap sets raw_wrap_low = raw_low unconditionally when new_floor > sec_base
 *   -DRED_MUTANT=3  : floor reclaim omits source_pins == 0 check under copy_gate
 *   -DRED_MUTANT=4  : wrap omits top_break - wwords > prev_stack_break overlap check
 *   -DRED_MUTANT=5  : floor reclaim omits prev_stack_break < raw_low check
 *   -DRED_MUTANT=6  : section switch sets transferred_all=1 when fp != prev_stack_break
 *   -DRED_MUTANT=7  : cross-carrier young check misses mature section in binary search
 */

#include <assert.h>
#include <stdint.h>
#include <string.h>

#ifndef RED_MUTANT
#define RED_MUTANT 0
#endif

extern uint32_t nondet_uint(void);
extern void __CPROVER_assume(_Bool);

#define SEC_WORDS      2048u
#define TOP_BREAK      2040u
#define STACK_RESERVE  64u
#define FRAME_ALIGN    4u
#define CAPTURE_DELTA  16u
#define WRAP_MAX_FR    32u
#define WRAP_MAX_W     384u
#define WRAP_PAD       256u
#define MAX_LIVE_SPANS 4u

typedef struct {
  uint32_t lo;
  uint32_t hi;
  int      live;
} span_t;

typedef struct {
  uint32_t copy_gate;
  uint32_t source_pins;
  uint32_t raw_live_spans;
  uint32_t raw_low;
  uint32_t raw_high;
  uint32_t raw_wrap_low;
  int      raw_marks;
  int      heap_used;
  int      stack_active;
  int      first_break_msection;
  uint32_t floor;
  uint32_t fp;
  uint32_t brk;
  span_t   spans[MAX_LIVE_SPANS];
} stack_sec_t;

static void recompute_bounds(stack_sec_t *s) {
  uint32_t cnt = 0, lo = SEC_WORDS, hi = 0;
  for (uint32_t i = 0; i < MAX_LIVE_SPANS; i++) {
    if (s->spans[i].live) {
      cnt++;
      if (s->spans[i].lo < lo) lo = s->spans[i].lo;
      if (s->spans[i].hi > hi) hi = s->spans[i].hi;
    }
  }
  s->raw_live_spans = cnt;
  if (cnt == 0) {
    s->raw_marks = 0;
    s->raw_low = 0;
    s->raw_high = 0;
    s->raw_wrap_low = 0;
  } else {
    s->raw_marks = 1;
    s->raw_low = lo;
    s->raw_high = hi;
  }
}

static void assert_invariants(const stack_sec_t *s) {
  assert(s->floor <= s->fp);
  assert(s->fp < s->brk);
  assert(s->brk <= TOP_BREAK);
  if (s->raw_marks && s->raw_wrap_low > 0) {
    assert(s->brk < s->raw_wrap_low);
  }
  for (uint32_t i = 0; i < MAX_LIVE_SPANS; i++) {
    if (!s->spans[i].live) continue;
    assert(s->spans[i].lo < s->spans[i].hi);
    assert(s->spans[i].hi <= TOP_BREAK);
    /* Two-zone ring invariant: strictly below floor OR strictly above brk */
    int in_low_zone  = (s->spans[i].hi + FRAME_ALIGN <= s->floor);
    int in_high_zone = (s->brk < s->spans[i].lo);
    assert(in_low_zone || in_high_zone);
    /* Disjoint from active [fp, brk) */
    assert(s->spans[i].hi <= s->fp || s->brk <= s->spans[i].lo);
    if (s->raw_wrap_low > 0 && in_high_zone) {
      assert(s->raw_wrap_low <= s->spans[i].lo);
    }
    if (s->raw_wrap_low == 0) {
      assert(in_low_zone);
    }
    for (uint32_t j = i + 1; j < MAX_LIVE_SPANS; j++) {
      if (!s->spans[j].live) continue;
      assert(s->spans[i].hi <= s->spans[j].lo || s->spans[j].hi <= s->spans[i].lo);
    }
  }
}

static void publish_span(stack_sec_t *s, uint32_t next_frame_w) {
  /* Must satisfy heap-sections.inc:281-286 without rc_contract_error! */
  assert(s->fp >= s->floor);
  assert(!(s->raw_marks && s->raw_wrap_low && s->brk >= s->raw_wrap_low));
  uint32_t slot = MAX_LIVE_SPANS;
  for (uint32_t i = 0; i < MAX_LIVE_SPANS; i++) {
    if (!s->spans[i].live) { slot = i; break; }
  }
  assert(slot < MAX_LIVE_SPANS);
  s->spans[slot].lo = s->fp;
  s->spans[slot].hi = s->brk;
  s->spans[slot].live = 1;
  uint32_t new_brk = s->fp - CAPTURE_DELTA;
  uint32_t new_fp  = new_brk - next_frame_w;
  s->raw_wrap_low = s->fp;
  s->brk = new_brk;
  s->fp  = new_fp;
  recompute_bounds(s);
}

static void remote_reclaim_span(stack_sec_t *s, uint32_t idx) {
  if (idx >= MAX_LIVE_SPANS || !s->spans[idx].live) return;
  uint32_t old_lo = s->spans[idx].lo;
  s->spans[idx].live = 0;
  recompute_bounds(s);
  if (s->raw_live_spans > 0 && old_lo == s->raw_wrap_low) {
    uint32_t best = SEC_WORDS;
    for (uint32_t i = 0; i < MAX_LIVE_SPANS; i++) {
      if (s->spans[i].live && s->spans[i].lo > s->brk && s->spans[i].lo < best) {
        best = s->spans[i].lo;
      }
    }
    s->raw_wrap_low = (best < SEC_WORDS) ? best : 0;
  }
}

/* Exact model of P98 ___stack_limit() cross-carrier floor reclaim + circular wrap */
static int try_reclaim_floor_and_wrap(stack_sec_t *s, uint32_t wfc, uint32_t wwords) {
  uint32_t pins = __atomic_load_n(&s->source_pins, __ATOMIC_ACQUIRE);

  /* Phase A: Cross-carrier floor reclaim */
  if (s->floor > 0 && s->stack_active && !s->heap_used
#if RED_MUTANT != 3
      && pins == 0
#endif
     ) {
#if RED_MUTANT == 1
    int drained = (!s->raw_marks || s->raw_live_spans == 0 || s->raw_high >= s->floor);
#elif RED_MUTANT == 5
    int drained = (!s->raw_marks || s->raw_live_spans == 0 || s->raw_low >= s->floor);
#else
    int drained = (!s->raw_marks || s->raw_live_spans == 0 ||
                   (s->raw_low >= s->floor && s->brk < s->raw_low));
#endif
    if (drained) {
      /* Must never lower floor while remote pin is active! */
      assert(pins == 0);
      s->floor = 0;
      s->raw_wrap_low = (s->raw_live_spans > 0) ? s->raw_low : 0;
      if (s->fp >= STACK_RESERVE) {
        return 1; /* reclaimed floor in-place with 0 copies! */
      }
    }
  }

  /* Phase B: Expanded circular wrap-around (up to 32 frames / 384 words) */
  if (s->first_break_msection == 0 && wfc <= WRAP_MAX_FR && wwords > 0 && wwords <= WRAP_MAX_W &&
      s->stack_active && !s->heap_used && pins == 0) {
    uint32_t new_floor = (!s->raw_marks || s->raw_live_spans == 0)
                         ? 0u : (s->raw_high + FRAME_ALIGN);
    int room_ok = (TOP_BREAK > new_floor + STACK_RESERVE + wwords + WRAP_PAD);
#if RED_MUTANT == 4
    int no_overlap = 1; /* BUG: omitted top_break - wwords > prev_stack_break */
#else
    int no_overlap = (TOP_BREAK - wwords > s->brk);
#endif
    if (room_ok && no_overlap) {
      /* Verify memmove destination [TOP_BREAK - wwords, TOP_BREAK) does not overlap [fp, brk) */
      assert(TOP_BREAK - wwords > s->brk);
      s->floor = new_floor;
      s->fp    = TOP_BREAK - wwords;
      s->brk   = TOP_BREAK;
#if RED_MUTANT == 2
      s->raw_wrap_low = s->raw_low; /* BUG: sets raw_wrap_low even when new_floor > 0 */
#else
      s->raw_wrap_low = (new_floor == 0u) ? s->raw_low : 0u;
#endif
      return 2;
    }
  }
  return 0;
}

/* Exact model of P98 section switch transferred_all decision */
static void test_switch_transfer_all(uint32_t frames_to_brk, uint32_t words_to_brk) {
  uint32_t fc = 0;
  int reached_brk = 0;
  for (uint32_t i = 0; i < 40; i++) {
    fc++;
    if (fc == frames_to_brk) {
      reached_brk = 1;
      break;
    }
    if (fc >= WRAP_MAX_FR) break;
  }
#if RED_MUTANT == 6
  int transferred_all = (words_to_brk > 0 && words_to_brk <= WRAP_MAX_W); /* BUG: ignores reached_brk */
#else
  int transferred_all = (reached_brk && words_to_brk > 0 && words_to_brk <= WRAP_MAX_W);
#endif
  if (transferred_all) {
    /* Must NEVER lose frames below prev_stack_break! */
    assert(reached_brk == 1);
    assert(fc == frames_to_brk);
    assert(words_to_brk <= WRAP_MAX_W);
  }
}

int main(void) {
  stack_sec_t sec;
  memset(&sec, 0, sizeof(sec));
  sec.stack_active = 1;
  sec.floor = 0;
  sec.brk = TOP_BREAK;
  sec.fp = TOP_BREAK - 44; /* 1x with-finally frame depth = 44 words */
  assert_invariants(&sec);

  /* Scenario 1: Two-zone wrap -> remote cross-carrier reclaim -> floor reclaim */
  uint32_t w1 = nondet_uint();
  __CPROVER_assume(w1 >= 24 && w1 <= 160);
  /* Move down, publish spanA near top, publish spanB lower, reclaim spanA */
  sec.fp = 1200;
  publish_span(&sec, 44); /* span0 = [1200, 2040], brk = 1184, fp = 1140 */
  assert_invariants(&sec);

  sec.fp = 1100;
  publish_span(&sec, w1); /* span1 = [1100, 1184], brk = 1084, fp = 1084 - w1 */
  assert_invariants(&sec);

  /* Remote carrier steals and reclaims span0 -> raw_high drops from 2040 to 1184! */
  remote_reclaim_span(&sec, 0);
  assert_invariants(&sec);

  /* Now active suffix has w1 words (up to 160 > old 100-word cap!), wfc = 10 > old 5-frame cap! */
  uint32_t wfc = nondet_uint();
  __CPROVER_assume(wfc >= 6 && wfc <= 32);
  int r1 = try_reclaim_floor_and_wrap(&sec, wfc, sec.brk - sec.fp);
  assert(r1 == 2); /* Expanded circular wrap MUST succeed! */
  assert_invariants(&sec);

  /* Publish span2 after wrap (in upper zone above floor = 1188) */
  uint32_t w2 = nondet_uint();
  __CPROVER_assume(w2 >= 24 && w2 <= 120);
  publish_span(&sec, w2);
  assert_invariants(&sec);

  /* Scenario 2: Test floor reclaim with symbolic pin + remote drain of span1 */
  int do_drain_low = (int)(nondet_uint() & 1u);
  int is_pinned    = (int)(nondet_uint() & 1u);
  if (do_drain_low) {
    remote_reclaim_span(&sec, 1); /* Remote carrier drains low span1! */
    assert_invariants(&sec);
  }
  if (is_pinned) {
    __atomic_store_n(&sec.source_pins, 1u, __ATOMIC_RELEASE);
  }
  /* Grow near floor so ___stack_limit() runs */
  if (sec.fp > sec.floor + 20) {
    sec.fp = sec.floor + 16;
  }
  (void)try_reclaim_floor_and_wrap(&sec, wfc, sec.brk - sec.fp);
  assert_invariants(&sec);
  if (is_pinned) {
    __atomic_store_n(&sec.source_pins, 0u, __ATOMIC_RELEASE);
  }

  /* Scenario 3: Wrap overlap edge when brk is very close to TOP_BREAK (RED_MUTANT=4) */
  stack_sec_t sec2;
  memset(&sec2, 0, sizeof(sec2));
  sec2.stack_active = 1;
  sec2.floor = 0;
  sec2.brk = TOP_BREAK - 40;
  sec2.fp  = TOP_BREAK - 120; /* wwords = 80 -> TOP_BREAK - 80 = TOP_BREAK - 80 < brk! */
  (void)try_reclaim_floor_and_wrap(&sec2, 10, sec2.brk - sec2.fp);
  assert_invariants(&sec2);

  /* Scenario 4: Floor reclaim with brk == raw_low edge (RED_MUTANT=5) */
  stack_sec_t sec3;
  memset(&sec3, 0, sizeof(sec3));
  sec3.stack_active = 1;
  sec3.floor = 1000;
  sec3.brk = 1500;
  sec3.fp  = 1460;
  sec3.spans[0].lo = 1500; /* degenerate boundary: brk == raw_low (not strictly <) */
  sec3.spans[0].hi = 1600;
  sec3.spans[0].live = 1;
  recompute_bounds(&sec3);
  sec3.raw_wrap_low = 0;
  /* Should NOT reclaim floor when brk >= raw_low! */
  int r3 = try_reclaim_floor_and_wrap(&sec3, 8, 40);
  if (r3 == 1) {
    /* If reclaimed, next publish MUST satisfy brk < raw_wrap_low! */
    assert(sec3.raw_wrap_low == 0 || sec3.brk < sec3.raw_wrap_low);
  }

  /* Scenario 5: Section switch full-suffix transfer (RED_MUTANT=6) */
  uint32_t f_to_brk = nondet_uint();
  uint32_t w_to_brk = nondet_uint();
  __CPROVER_assume(f_to_brk >= 1 && f_to_brk <= 40);
  __CPROVER_assume(w_to_brk >= 16 && w_to_brk <= 420);
  test_switch_transfer_all(f_to_brk, w_to_brk);

  /* Scenario 6: Cross-carrier young-nursery classification against sorted
   * read-only mature_sections_ (RED_MUTANT=7) */
  {
    /* 3 ascending mature sections: [1000,1400), [3000,3500), [6000,6200) */
    uint32_t mbase[3] = { 1000u, 3000u, 6000u };
    uint32_t mlo[3]   = { 1000u, 3100u, 6000u };
    uint32_t mhi[3]   = { 1400u, 3500u, 6200u };
    uint32_t mat_lo = 1000u, mat_span = 6200u - 1000u;
    uint32_t local_hs = 8000u, local_hl = 8500u;
    uint32_t a = nondet_uint();
    __CPROVER_assume(a < 9000u);
    int expected_young =
      !((a >= mlo[0] && a < mhi[0]) ||
        (a >= mlo[1] && a < mhi[1]) ||
        (a >= mlo[2] && a < mhi[2]));
    int got_young;
    if ((a - local_hs) < (local_hl - local_hs)) {
      got_young = 1;
    } else if (mat_span == 0u || (a - mat_lo) >= mat_span) {
      got_young = 1;
    } else {
      int lo = 0, hi = 2, cand = -1;
      while (lo <= hi) {
        int mid = (lo + hi) >> 1;
#if RED_MUTANT == 7
        if (mbase[mid] < a) { cand = mid; lo = mid + 1; } /* BUG: strict < misses a == mbase[mid]! */
#else
        if (mbase[mid] <= a) { cand = mid; lo = mid + 1; }
#endif
        else { hi = mid - 1; }
      }
      got_young = (cand < 0) ? 1 : !(a >= mlo[cand] && a < mhi[cand]);
    }
    assert(got_young == expected_young);
  }

  return 0;
}
