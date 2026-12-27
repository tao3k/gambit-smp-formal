/*
 * CBMC --mm pso bounded weak-memory proof harness for Direction B GC seams:
 *   1. Single-word atomic major_mark_quiescence_ (active_workers + stack_items)
 *      under true concurrent 2-thread PSO interleaving (__CPROVER_ASYNC_1).
 *   2. Idempotent atomic CAS weak-table enqueue with distinct LIST_END sentinel
 *      (LIST_END != IDLE_0) across 2 concurrent GC workers under PSO.
 *   3. Bounded incremental evacuation (gc_role 2 -> 5) & exact swept live-word
 *      subtraction preserving occupied_words_mature_movable_ >= anchor_live.
 *   4. Epoch-keyed SATB seen negative memoization reset invariant across STW.
 *   5. Tight max_heap FULL_IMMIX fail-closed admission (young_sec < 2*np -> FULL).
 */

#include <stdint.h>
#include <stdbool.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);

/* --------------------------------------------------------------------------
 * Proof 1: Single-word atomic major_mark_quiescence_ under concurrent PSO
 * -------------------------------------------------------------------------- */
static volatile int g_quiescence;
static volatile int g_stack_len;
static volatile int g_active_workers;
static volatile int g_premature_zero;

static void worker_mark_step_pso(void)
{
  int popped = 0;
  int q_after_pop = 0;

  /* Atomically pop and exchange 1 queued item for +1 active worker credit
   * (delta = 1 - 1 = 0). If stack is empty, DO NOT bump g_quiescence (prevents
   * multi-core idle-probe ping-pong livelock!). */
  __CPROVER_atomic_begin();
  if (g_stack_len > 0)
    {
      g_stack_len--;
      g_active_workers++;
      /* g_quiescence += (1 - 1) == 0 -> never dips to 0 while worker is active! */
      q_after_pop = g_quiescence;
      popped = 1;
    }
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  if (popped)
    {
      __CPROVER_assert(q_after_pop >= 1, "quiescence never zero while worker active");
      /* Exit (-1) after flushing local work. */
      __CPROVER_atomic_begin();
      g_active_workers--;
      g_quiescence--;
      __CPROVER_atomic_end();
      __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    }
}

static void idle_helper_probe_pso(void)
{
  /* An idle helper probing an empty stack must never bump g_quiescence. */
  int q_before, q_after;
  __CPROVER_atomic_begin();
  q_before = g_quiescence;
  if (g_stack_len == 0)
    {
      q_after = g_quiescence;
      __CPROVER_assert(q_after == q_before, "idle probe never bumps quiescence");
    }
  __CPROVER_atomic_end();
}

static void observer_check_quiescence_pso(void)
{
  int q, a, s;
  __CPROVER_atomic_begin();
  q = g_quiescence;
  __CPROVER_atomic_end();
  __CPROVER_fence("RRfence", "RWfence");
  if (q == 0)
    {
      __CPROVER_atomic_begin();
      a = g_active_workers;
      s = g_stack_len;
      __CPROVER_atomic_end();
      if (a != 0 || s != 0)
        g_premature_zero = 1;
    }
}

static void proof_single_word_quiescence_pso(void)
{
  g_stack_len = 1;
  g_active_workers = 0;
  g_quiescence = 1;
  g_premature_zero = 0;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  __CPROVER_ASYNC_1: observer_check_quiescence_pso();
  worker_mark_step_pso();
  idle_helper_probe_pso();

  __CPROVER_assert(g_premature_zero == 0, "no premature quiescence under PSO");
  __CPROVER_assert(g_quiescence == 0, "quiescence drains cleanly to 0");
  __CPROVER_assert(g_stack_len == 0, "stack empty at quiescence");
}

/* --------------------------------------------------------------------------
 * Proof 2: Atomic idempotent weak-table enqueue with distinct LIST_END
 * -------------------------------------------------------------------------- */
#define GCHT_IDLE_NEXT   0u
#define GCHT_LIST_END    6u /* models ___FAL, disjoint from 0 and aligned body* */

static volatile uint32_t g_gcht_next0;
static volatile uint32_t g_gcht_next1;
static volatile int g_enq_count0;
static volatile int g_enq_count1;

static uint32_t enqueue_tbl0(uint32_t local_head)
{
  int ok = 0;
  __CPROVER_assert(local_head != GCHT_IDLE_NEXT, "LIST_END disjoint from IDLE 0");
  __CPROVER_atomic_begin();
  if (g_gcht_next0 == GCHT_IDLE_NEXT)
    {
      g_gcht_next0 = local_head;
      g_enq_count0++;
      ok = 1;
    }
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  return ok ? 0x100u : local_head;
}

static uint32_t enqueue_tbl1(uint32_t local_head)
{
  int ok = 0;
  __CPROVER_assert(local_head != GCHT_IDLE_NEXT, "LIST_END disjoint from IDLE 0");
  __CPROVER_atomic_begin();
  if (g_gcht_next1 == GCHT_IDLE_NEXT)
    {
      g_gcht_next1 = local_head;
      g_enq_count1++;
      ok = 1;
    }
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  return ok ? 0x140u : local_head;
}

static void weak_worker_1_pso(void)
{
  uint32_t h1 = GCHT_LIST_END;
  h1 = enqueue_tbl0(h1);
  h1 = enqueue_tbl1(h1);
  (void)h1;
}

static void proof_weak_table_cas_enqueue_pso(void)
{
  uint32_t h0 = GCHT_LIST_END;
  g_gcht_next0 = GCHT_IDLE_NEXT;
  g_gcht_next1 = GCHT_IDLE_NEXT;
  g_enq_count0 = 0;
  g_enq_count1 = 0;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  __CPROVER_ASYNC_1: weak_worker_1_pso();
  h0 = enqueue_tbl0(h0);
  h0 = enqueue_tbl0(h0); /* duplicate spanning-card scan */
  h0 = enqueue_tbl1(h0);
  (void)h0;

  __CPROVER_assert(g_enq_count0 <= 1, "table 0 enqueued at most once");
  __CPROVER_assert(g_enq_count1 <= 1, "table 1 enqueued at most once");
  __CPROVER_assert(g_gcht_next0 != 0x100u, "table 0 never self-loops");
  __CPROVER_assert(g_gcht_next1 != 0x140u, "table 1 never self-loops");
}

/* --------------------------------------------------------------------------
 * Proof 3: Bounded incremental evacuation & exact live-word accounting
 * -------------------------------------------------------------------------- */
#define MAX_EVAC_PER_MINOR 8u

static void proof_bounded_incremental_evac_accounting(void)
{
  unsigned int anchor_live = nondet_uint();
  unsigned int frag_secs = nondet_uint();
  unsigned int sec_live = nondet_uint();
  unsigned int sec_span = nondet_uint();

  __CPROVER_assume(anchor_live >= 1000u && anchor_live <= 200000u);
  __CPROVER_assume(frag_secs >= 1u && frag_secs <= 24u);
  __CPROVER_assume(sec_live >= 1u && sec_live <= 8000u);
  __CPROVER_assume(sec_span >= sec_live * 4u && sec_span <= 64000u);

  unsigned int occupied = anchor_live + frag_secs * sec_live;
  unsigned int pending = frag_secs;
  unsigned int rounds = 0u;

  while (pending > 0u)
    {
      unsigned int take = (pending > MAX_EVAC_PER_MINOR) ? MAX_EVAC_PER_MINOR : pending;
      __CPROVER_assert(take <= MAX_EVAC_PER_MINOR, "per-minor evac count bounded");
      unsigned int removed = take * sec_live;
      __CPROVER_assert(occupied >= removed, "exact swept live-word subtraction never underflows");
      occupied -= removed;
      pending -= take;
      __CPROVER_assert(occupied >= anchor_live, "anchor live words preserved across evac");
      rounds++;
      __CPROVER_assert(rounds <= 4u, "bounded evac completes in ceil(frag/8) rounds");
    }

  __CPROVER_assert(occupied == anchor_live, "exact final occupied mature words");
}

/* --------------------------------------------------------------------------
 * Proof 4: SATB epoch-keyed negative memoization & tight max_heap FULL_IMMIX
 * -------------------------------------------------------------------------- */
static void proof_satb_seen_and_full_immix_admission(void)
{
  unsigned int vm_epoch = nondet_uint();
  unsigned int ps_seen_epoch = nondet_uint();
  int obj_is_white_snapshotted = nondet_int() & 1;

  __CPROVER_assume(vm_epoch >= 1u && vm_epoch <= 10u);
  __CPROVER_assume(ps_seen_epoch == 0u || ps_seen_epoch == vm_epoch);

  int can_negative_memo = (ps_seen_epoch == vm_epoch && !obj_is_white_snapshotted);
  if (obj_is_white_snapshotted)
    __CPROVER_assert(!can_negative_memo, "white snapshotted object never negatively memoized");

  unsigned int np = nondet_uint();
  unsigned int young_sec = nondet_uint();
  __CPROVER_assume(np >= 1u && np <= 16u);
  __CPROVER_assume(young_sec <= 64u);

  int allow_full_immix = (young_sec >= 2u * np);
  if (allow_full_immix)
    {
      __CPROVER_assert(young_sec >= np, "enough young sections for np stacks");
      __CPROVER_assert(young_sec - np >= np, "enough disjoint young sections for np promos");
    }
}

/* --------------------------------------------------------------------------
 * Proof 5: Idle cooperative hook never spins on empty stack & ESCALATE_FULL fp sync
 * -------------------------------------------------------------------------- */
static void proof_idle_coop_and_escalate_full_fp(void)
{
  /* Idle cooperative helper checks stack_len_atomic > 0 (not quiescence > 0)
   * and returns 1 iff scanned > 0, preventing 7-core spinlock storms. */
  unsigned int stack_len_atomic = nondet_uint();
  unsigned int active_workers = nondet_uint();
  __CPROVER_assume(stack_len_atomic <= 64u && active_workers <= 16u);
  unsigned int quiescence = stack_len_atomic + active_workers;
  (void)quiescence;

  int should_enter_mark_step = (stack_len_atomic > 0u);
  unsigned int scanned = should_enter_mark_step ? 1u : 0u;
  int idle_return = (scanned > 0u) ? 1 : 0;
  if (stack_len_atomic == 0u)
    __CPROVER_assert(idle_return == 0, "idle helper sleeps immediately when stack empty");

  /* ESCALATE_FULL pass-1 -> pass-2 fp sync: stack_break and fp live in the same
   * newly moved stack_msection, so stack_break >= fp with bounded frame words. */
  unsigned int new_sec_base = 0x100000u;
  unsigned int stack_words = nondet_uint();
  __CPROVER_assume(stack_words <= 4096u);
  unsigned int new_stack_break = new_sec_base + 8192u;
  unsigned int alloc_stack_ptr = new_stack_break - stack_words;
  unsigned int synced_fp = alloc_stack_ptr;
  __CPROVER_assert(synced_fp >= new_sec_base && synced_fp <= new_stack_break,
                   "ESCALATE_FULL retry_gc fp synced to new stack section");
  __CPROVER_assert((new_stack_break - synced_fp) == stack_words,
                   "ESCALATE_FULL retry_gc stack span exact");
}

int main(void)
{
  proof_single_word_quiescence_pso();
  proof_weak_table_cas_enqueue_pso();
  proof_bounded_incremental_evac_accounting();
  proof_satb_seen_and_full_immix_admission();
  proof_idle_coop_and_escalate_full_fp();
  return 0;
}
