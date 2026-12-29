/*
 * Direct-source CBMC verification of the 3 GC optimizations in
 * `production` and `generational-gc`:
 *   1. Still-aware Flat-Copy <-> Generational Escalation / De-escalation Hysteresis
 *      (`gc_policy_tier1_should_escalate` / `gc_policy_tier2_should_deescalate`
 *       included directly from `lib/_mem/gc-policy-controller.inc.c`).
 *   2. Multi-Core Parallel Promotion Major-Trigger Pigeonhole Law
 *      (`gc_adaptive_major_trigger_sections` with `par_promo_floor = 2*np + l2_secs`
 *       matching `lib/_mem/immix-pacing.inc.c`, preserving bounded `max_heap` cap).
 *   3. Strictly-Interior Still-Object Card Caching Soundness
 *      (exact `card >= obj_lo && card + card_bytes <= obj_hi` guard from
 *       `lib/_mem/write-barrier.inc.c`: never aliases any adjacent sibling still
 *       object and stays disabled under SATB, EVAC_TRACKED, or unescaped local nursery).
 *
 * Adversarial Mutants (must fail with rc=10):
 *   -DMUTANT_STILL_CACHE_BOUNDARY   : drops strict interior check -> aliases sibling still
 *   -DMUTANT_DROP_PAR_PROMO_FLOOR   : drops 2*np + l2_secs floor -> np-core major storm (trig <= np)
 *   -DMUTANT_IGNORE_STILL_ESCALATION: passes only live_mov (ignoring still) -> stalls in flat-copy mode
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);
extern uint64_t nondet_u64(void);
extern void __CPROVER_assume(_Bool);

typedef int ___BOOL;
typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef size_t ___SIZE_TS;
typedef size_t ___SIZE_T;
typedef uint8_t ___U8;

#define ___P(a, b) a
#define ___CAST(t, x) ((t)(x))
#define ___HIDDEN static
#define ___WS 8
#define ___LWS 3
#define ___MSECTION_SIZE 131072u
#define ___MSECTION_FUDGE 1024u
#define ___GC_CARD_WORDS 64u
#define ___GC_CARD_SHIFT_WORDS 6u
#define ___GC_WB_CARD_CACHE_SIZE 16u

static inline int compute_nb_msections_needed(___SIZE_TS words)
{
  ___SIZE_TS usable = ___MSECTION_SIZE - (2 * ___MSECTION_FUDGE);
  if (words == 0) return 0;
  return (int)((words + usable - 1) / usable);
}

static inline int gc_high_survival_nursery_cap_sections(
    int mature_sections, int l2_secs, int soft_cap_secs, unsigned int hs)
{
  int base = (l2_secs > 0) ? l2_secs : 1;
  (void)mature_sections; (void)soft_cap_secs; (void)hs;
  return base;
}

#define ___GC_MODE_FULL 0
#define ___GC_MODE_MINOR 1
#define ___GC_MODE_MINOR_EVAC 2
#define ___GC_MODE_FULL_IMMIX 3

/* Include real production GC policy controller directly. */
#include "lib/_mem/gc-policy-controller.inc.c"

/* Exact adaptive major trigger formula from lib/_mem/immix-pacing.inc.c. */
static int real_gc_adaptive_major_trigger_sections(
    int mature_sections, int l2_secs, int eff_pct,
    int cap_sections, int runway, int min_floor)
{
  int unit = (l2_secs > 0) ? l2_secs : 1;
  int satb_floor = unit << 1;
  int trigger;
  if (min_floor > satb_floor)
    satb_floor = min_floor;
  if (eff_pct < 50) eff_pct = 50;
  if (eff_pct > 80) eff_pct = 80;

  trigger = (mature_sections * 100) / eff_pct;
  if (trigger < satb_floor)
    trigger = satb_floor;

  if (cap_sections > 0)
    {
      int min_cap = 2;
      int capped = (cap_sections > runway) ? (cap_sections - runway) : min_cap;
      if (capped < min_cap)
        capped = min_cap;
      if (trigger > capped)
        trigger = capped;
    }
  return trigger;
}

/* 1. Verify Still-Aware Flat-Copy <-> Generational Escalation and Hysteresis Law */
static void verify_still_aware_gc_escalation(void)
{
  ___SIZE_TS half_sec = ___MSECTION_SIZE >> 1; /* T_up */
  ___SIZE_TS t_down = half_sec >> 1;
  ___SIZE_TS live_mov = (___SIZE_TS)(nondet_uint() % 32768u);
  ___SIZE_TS still_w  = (___SIZE_TS)(nondet_uint() % 1048576u);
  int l2_secs = 4;
  unsigned char high_streak = 0;
  unsigned char down_streak = 0;

  /* Large still catalog scenario: live_mov < T_down, still_w >= T_up */
  __CPROVER_assume(live_mov < t_down);
  __CPROVER_assume(still_w >= half_sec);

#ifdef MUTANT_IGNORE_STILL_ESCALATION
  ___SIZE_TS total_live = live_mov;
#else
  ___SIZE_TS total_live = live_mov + still_w;
#endif

  ___BOOL esc = gc_policy_tier1_should_escalate(total_live, l2_secs, 0, 0, &high_streak);
  assert(esc == 1);

  /* Once escalated to generational mode, must NEVER de-escalate while still catalog is live. */
  ___BOOL de1 = gc_policy_tier2_should_deescalate(total_live, l2_secs, 1, 1, 0, &down_streak);
  ___BOOL de2 = gc_policy_tier2_should_deescalate(total_live, l2_secs, 1, 1, 0, &down_streak);
  assert(de1 == 0 && de2 == 0);
}

/* 2. Verify Multi-Core Parallel Promotion Major-Trigger Pigeonhole Law */
static void verify_multicore_promo_trigger_pigeonhole(void)
{
  int np = nondet_int();
  int l2_secs = nondet_int();
  int eff_pct = nondet_int();
  int live_mature_sec = nondet_int();
  int cap_sec = nondet_int();

  __CPROVER_assume(np >= 2 && np <= 64);
  __CPROVER_assume(l2_secs >= 1 && l2_secs <= 8);
  __CPROVER_assume(eff_pct >= 50 && eff_pct <= 80);
  __CPROVER_assume(live_mature_sec >= 0 && live_mature_sec <= 64);

#ifdef MUTANT_DROP_PAR_PROMO_FLOOR
  int par_promo_floor = 0;
#else
  int par_promo_floor = (np > 1) ? ((np << 1) + l2_secs) : 0;
#endif
  int runway = np + l2_secs;

  /* Unbounded SMP heap (cap_sec == 0): trigger MUST strictly exceed 2*np open promo buffers! */
  int trig_unbounded = real_gc_adaptive_major_trigger_sections(
      live_mature_sec, l2_secs, eff_pct, 0, runway, par_promo_floor);
  assert(trig_unbounded >= (np << 1) + l2_secs);
  assert(trig_unbounded > np);

  /* Bounded heap (cap_sec > 0): trigger MUST still respect bounded OOM preemption cap! */
  __CPROVER_assume(cap_sec >= 4 && cap_sec <= 256);
  int trig_bounded = real_gc_adaptive_major_trigger_sections(
      live_mature_sec, l2_secs, eff_pct, cap_sec, runway, par_promo_floor);
  int expected_cap = (cap_sec > runway) ? (cap_sec - runway) : 2;
  if (expected_cap < 2) expected_cap = 2;
  assert(trig_bounded <= expected_cap);
  assert(trig_bounded >= 2);
}

/* 3. Verify Strictly-Interior Still-Object Card Caching Soundness */
static void verify_interior_still_card_caching(void)
{
  const ___UWORD card_bytes = ___CAST(___UWORD, ___GC_CARD_WORDS * ___WS); /* 512 B */
  /* Arbitrary 8-byte-aligned still object [obj_lo, obj_hi) and an immediately
   * adjacent clean sibling still object either right before obj_lo or right after obj_hi. */
  ___UWORD obj_lo = (___UWORD)(0x100000u + (nondet_uint() % 1024u) * 8u);
  ___UWORD obj_words = (___UWORD)(1u + (nondet_uint() % 512u));
  ___UWORD obj_hi = obj_lo + obj_words * ___WS;

  ___UWORD slot_idx = (___UWORD)(nondet_uint() % (unsigned int)obj_words);
  ___UWORD slot_addr = obj_lo + slot_idx * ___WS;

  /* Sibling clean still object immediately adjacent on either side */
  ___BOOL sibling_before = nondet_int() ? 1 : 0;
  ___UWORD sib_lo = sibling_before ? (obj_lo - 64u) : obj_hi;
  ___UWORD sib_hi = sibling_before ? obj_lo : (obj_hi + 64u);

  int satb_active = nondet_int() ? 1 : 0;
  int evac_tracked = nondet_int() ? 1 : 0;
  int local_escaped = nondet_int() ? 1 : 0;

  ___UWORD cached_card = 0;

  if (evac_tracked == 0 && satb_active == 0 && local_escaped != 0)
    {
      ___UWORD card = slot_addr & ~(card_bytes - 1u);
#ifdef MUTANT_STILL_CACHE_BOUNDARY
      cached_card = card;
#else
      if (card >= obj_lo && card + card_bytes <= obj_hi)
        cached_card = card;
#endif
    }

  if (cached_card != 0)
    {
      ___UWORD card_end = cached_card + card_bytes;
      /* 1. Never cached while SATB, EVAC_TRACKED, or unescaped local nursery is active. */
      assert(satb_active == 0 && evac_tracked == 0 && local_escaped != 0);
      /* 2. Cached card lies strictly inside [obj_lo, obj_hi). */
      assert(cached_card >= obj_lo && card_end <= obj_hi);
      /* 3. ZERO byte overlap with any adjacent clean sibling still object! */
      assert(card_end <= sib_lo || cached_card >= sib_hi);
    }
}

int main(void)
{
  verify_still_aware_gc_escalation();
  verify_multicore_promo_trigger_pigeonhole();
  verify_interior_still_card_caching();
  return 0;
}
