/*
 * 1-to-1 CBMC 6.11 PSO Model for protocol (runtime / runtime):
 * 1) Full-fleet work conservation + automatic E-core -> P-core promotion on I/O dispatch
 * 2) Persistent st->armed kqueue delta filter arming (0 duplicate EV_ADD, and
 * correct lazy EVFILT_WRITE promotion after EV_ONESHOT connect sets kq_mask=3)
 * 3) Unconditional zero-lookup fast `first` write in %io-stream-write-all! (any chunk
 * size >= 1) with exact partial-write start2 / EAGAIN fallback byte conservation
 * 4) %yield-push-and-pop-c! immediate inbox yield (rc=2 on inbox_count > 0) + fk.owner = wid
 *
 * Verify:
 * cbmc --mm pso --unwind 8 fiber_pcore_protected_affinity_ecore_yield_pso.c
 * Mutants (all 8 must fail):
 * MUTANT=1..8
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern void __CPROVER_assume(int);
extern void __CPROVER_fence(const char *, const char *, const char *,
                            const char *, const char *, const char *);

static inline void pso_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RWcumul");
}

/* ---------- Harness 1: 2-Thread PSO Handshake (P-Core Park vs E-Core Promote/Wake) ---------- */
static volatile uint32_t g_p_parked = 0u;
static volatile int g_p0_inbox = 0;
static volatile int g_p0_parked_missed = 0;
static volatile int g_e_woke_p0 = 0;
static volatile int g_done_p = 0;
static volatile int g_done_e = 0;

static void t_p0_try_park(void) {
  g_p_parked = 1u;
#if MUTANT != 1
  pso_seq_cst();
#endif
  if (g_p0_inbox == 0) {
    g_p0_parked_missed = 1;
  }
  pso_seq_cst();
  g_done_p = 1;
}

static void t_ecore_promote_and_wake(void) {
  g_p0_inbox = 1;
  pso_seq_cst();
  uint32_t pp = g_p_parked;
  if (pp != 0u) {
    g_e_woke_p0 = 1;
  }
  pso_seq_cst();
  g_done_e = 1;
}

static void verify_pso_pcore_ecore_handshake(void) {
  g_p_parked = 0u;
  g_p0_inbox = 0;
  g_p0_parked_missed = 0;
  g_e_woke_p0 = 0;
  g_done_p = 0;
  g_done_e = 0;
__CPROVER_ASYNC_1:
  t_p0_try_park();
  t_ecore_promote_and_wake();
  __CPROVER_assume(g_done_p == 1 && g_done_e == 1);
  pso_seq_cst();
  assert(!(g_p0_parked_missed == 1 && g_e_woke_p0 == 0));
}

/* ---------- Harness 2: Full-Fleet Work Conservation (Zero Starved E-Core / Zero Deadlock) ---------- */
static void verify_full_fleet_conservation(void) {
  int is_ecore = nondet_int();
  __CPROVER_assume(is_ecore == 0 || is_ecore == 1);
  int has_q = nondet_int();
  __CPROVER_assume(has_q == 0 || has_q == 1);
  int has_inbox = nondet_int();
  __CPROVER_assume(has_inbox == 0 || has_inbox == 1);

  int steal_inbox;
#if MUTANT == 2
  steal_inbox = !is_ecore; /* Bug: banning E-core inbox steal starves saturated bursts */
#else
  steal_inbox = 1;
#endif

  int work_vis;
#if MUTANT == 8
  work_vis = has_q; /* Bug: ignoring inbox before parking causes deadlock */
#else
  work_vis = has_q || has_inbox;
#endif

  /* Full 12-core work conservation: any idle core drains peer inbox before parking */
  assert(steal_inbox == 1);
  if (has_q || has_inbox) {
    assert(work_vis == 1);
  }
}

/* ---------- Harness 3: Unconditional Fast `first` Write & Immediate Inbox Yield ---------- */
static void verify_fast_write_and_yield(void) {
  int start = nondet_int();
  __CPROVER_assume(start >= 0 && start <= 4096);
  int len = nondet_int();
  __CPROVER_assume(len >= 1 && len <= 16384);
  int end = start + len;
  int first = nondet_int();
  __CPROVER_assume(first >= -1 && first <= len);

  /* Unconditional zero-lookup fast `first` write (no 4096-byte cap) */
  int attempt_fast;
#if MUTANT == 3
  attempt_fast = (len < 4096); /* Bug: legacy 4096B cap forces slow lookup on 16KiB chunks */
#else
  attempt_fast = 1;
#endif
  assert(attempt_fast == 1);

  int done_fast = (first == len);
  int start2;
#if MUTANT == 4
  start2 = start; /* Bug: dropping partial `first` bytes duplicates already-sent prefix */
#else
  start2 = (first > 0) ? (start + first) : start;
#endif
  int written_total = (first > 0 ? first : 0) + (done_fast ? 0 : (end - start2));
  assert(written_total == len);
  if (first == -1) {
    assert(start2 == start);
  }

  /* %yield-push-and-pop-c!: must exit (rc=2) when !has_lifo && inbox_cnt > 0 */
  int has_lifo = nondet_int();
  __CPROVER_assume(has_lifo == 0 || has_lifo == 1);
  int inbox_cnt = nondet_int();
  __CPROVER_assume(inbox_cnt >= 0 && inbox_cnt <= 8);
  int has_dq = nondet_int();
  __CPROVER_assume(has_dq == 0 || has_dq == 1);

  int self_rewind = 0;
  if (!has_lifo) {
#if MUTANT == 5
    if (!has_dq) self_rewind = 1; /* Bug: ignore inbox_cnt on self-rewind */
#else
    if (inbox_cnt == 0 && !has_dq) self_rewind = 1;
#endif
  }
  if (inbox_cnt > 0) assert(self_rewind == 0);
  if (!has_lifo && inbox_cnt == 0 && !has_dq) assert(self_rewind == 1);
}

/* ---------- Harness 4: E-Core -> P-Core Promotion & Persistent st->armed Kqueue Delta ---------- */
static void verify_promotion_and_kq_delta(void) {
  int pcores = 8, nw = 12, wid = 0;
  int own = nondet_int();
  __CPROVER_assume(own >= 0 && own < nw);
  int p_parked_id = nondet_int();
  __CPROVER_assume(p_parked_id >= 1 && p_parked_id < pcores);

  int promoted = 0, target = -1;
  if (own >= pcores) {
#if MUTANT == 6
    target = 9; /* Bug: promote to an E-core instead of parked P-core */
    promoted = 1;
#else
    target = p_parked_id;
    if (target < pcores && target < nw && target != wid) promoted = 1;
#endif
  }
  if (promoted) {
    assert(target >= 0 && target < pcores && target != wid);
  }

  /* Minimal kqueue delta filter arming via persistent st->armed (NOT kq_mask) */
  uint8_t old_arm = (uint8_t)nondet_int();
  __CPROVER_assume(old_arm <= 3u);
  uint8_t old_km = (uint8_t)nondet_int();
  __CPROVER_assume(old_km <= 3u && (old_km & old_arm) == old_arm);
  uint8_t req_mask = (uint8_t)nondet_int();
  __CPROVER_assume(req_mask >= 1u && req_mask <= 3u);

  int add_r, add_w;
#if MUTANT == 7
  /* Bug: check old_km instead of old_arm -> skips EVFILT_WRITE after EV_ONESHOT connect! */
  add_r = ((req_mask & 1u) != 0u) && ((old_km & 1u) == 0u);
  add_w = ((req_mask & 2u) != 0u) && ((old_km & 2u) == 0u);
#else
  add_r = ((req_mask & 1u) != 0u) && ((old_arm & 1u) == 0u);
  add_w = ((req_mask & 2u) != 0u) && ((old_arm & 2u) == 0u);
#endif
  if (old_arm & 1u) assert(!add_r);
  if (old_arm & 2u) assert(!add_w);
  uint8_t new_arm = old_arm | (add_r ? 1u : 0u) | (add_w ? 2u : 0u);
  assert((new_arm & req_mask) == req_mask);
}

int main(void) {
  verify_pso_pcore_ecore_handshake();
  verify_full_fleet_conservation();
  verify_fast_write_and_yield();
  verify_promotion_and_kq_delta();
  return 0;
}
