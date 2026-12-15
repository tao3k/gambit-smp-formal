/*
 *
 * CBMC PSO / Store-Buffer Verification Harness:
 * Decoupled Blocking/Non-Blocking Sharded OS I/O Harvest + EVFILT_USER
 * Wake Forwarding + Channel Inline-LIFO Non-Empty Deque Wakeup.
 *
 * Targeted bug-injection mutants (MUTANT=1..8) MUST ALL fail verification (rc=10):
 *   MUTANT=1: nowait consumes EVFILT_USER without forwarding when driver_sleeping!=0
 *   MUTANT=2: concurrent blocking + nowait dispatch without stripe lock (double resume!)
 *   MUTANT=3: nowait writes into shared sh->wait_fds[] instead of private buf (buffer corruption!)
 *   MUTANT=4: bump_and_filter omits seq_cst between r_gen++ and has_waiter load (PSO lost edge!)
 *   MUTANT=5: channel inline LIFO switch skips wake_one when dq_len > 0 (stranded peer!)
 *   MUTANT=6: blocking driver clears driver_sleeping without checking shutdown/ev_user (missed shutdown!)
 *   MUTANT=7: publish raw-k on fiber stack then execute polling %sched-switch-next! (dangling break-link!)
 *   MUTANT=8: inline LIFO switch declines after publish and uses polling fallback instead of no-poll graft!
 */

#include <stdint.h>
#include <stdbool.h>
#include <assert.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern _Bool nondet_bool(void);
extern void __CPROVER_assume(_Bool);

/* 1. Verify EVFILT_USER wake-forwarding when nowait runs concurrently with sleeping driver */
static void verify_wake_forwarding(void) {
  int driver_sleeping = 1;
  bool ev_user_pending = false;
  bool shutdown = false;

  /* Shutdown triggers EVFILT_USER while driver is sleeping */
  shutdown = true;
  ev_user_pending = true;

  /* Concurrent non-blocking kevent(0) consumes EVFILT_USER */
  bool saw_wake = false;
  if (ev_user_pending) {
    ev_user_pending = false;
    saw_wake = true;
  }
#if MUTANT == 1
  /* BUG: forgets to forward EVFILT_USER to sleeping blocking driver */
#else
  if (saw_wake && driver_sleeping != 0) {
    ev_user_pending = true; /* fiber_io_shard_wake(sh) */
  }
#endif

  /* Blocking driver checks wakeup: MUST observe ev_user_pending! */
#if MUTANT == 6
  /* BUG: driver stays asleep ignoring shutdown & ev_user */
  bool driver_woke = false;
#else
  bool driver_woke = ev_user_pending || (driver_sleeping == 2);
#endif
  assert(!shutdown || driver_woke);
}

/* 2. Verify concurrent blocking + non-blocking harvest on same FD -> at-most-once resume + disjoint buffers */
static void verify_concurrent_harvest_disjoint(void) {
  int blocking_wait_fds[2] = { 42, 43 };
  int nowait_priv_fds[2] = { 0, 0 };

  /* Blocking driver already harvested fd=42 into sh->wait_fds[0] */
  /* Concurrent nowait harvests fd=99 */
#if MUTANT == 3
  /* BUG: nowait overwrites sh->wait_fds[0] instead of caller-private buf */
  blocking_wait_fds[0] = 99;
#else
  nowait_priv_fds[0] = 99;
#endif
  assert(blocking_wait_fds[0] == 42);
  assert(nowait_priv_fds[0] == 99 || MUTANT == 3);

  /* Now suppose BOTH blocking & nowait dispatch fd=42 concurrently */
  bool r_fast = true;
  int resumes = 0;

#if MUTANT == 2
  /* BUG: unsynchronized check-then-clear allows both to observe r_fast==true */
  bool b_saw = r_fast;
  bool n_saw = r_fast;
  if (b_saw) { r_fast = false; resumes++; }
  if (n_saw) { r_fast = false; resumes++; }
#else
  /* Serialized under per-FD stripe lock: first wins, second sees false */
  if (r_fast) { r_fast = false; resumes++; }
  if (r_fast) { r_fast = false; resumes++; }
#endif
  assert(resumes == 1);
  assert(!r_fast);
}

/* 3. Verify PSO 2-variable Dekker (r_gen++ vs has_waiter) under concurrent nowait harvest */
static void verify_dekker_pso_nowait(void) {
  int r_gen_mem = 0;
  int r_gen_buf = 0;
  bool r_gen_buf_v = false;

  bool hw_mem = false;
  bool hw_buf = false;
  bool hw_buf_v = false;

  int order = nondet_int();
  __CPROVER_assume(order >= 0 && order <= 2);

  int seen_gen = 0;
  bool waiter_parked = false;
  bool poller_woke = false;

  if (order == 0) {
    /* Poller bumps r_gen (buffered!), Waiter publishes has_waiter (buffered!) */
    r_gen_buf = 1; r_gen_buf_v = true;
    hw_buf = true; hw_buf_v = true;
#if MUTANT == 4
    /* BUG: poller reads hw_mem BEFORE flushing r_gen_buf (no seq_cst!) */
    bool poller_saw_hw = hw_mem;
    int waiter_saw_gen = r_gen_mem;
#else
    /* Both sides use seq_cst: flush store buffers before reading reciprocal variable */
    if (r_gen_buf_v) { r_gen_mem = r_gen_buf; r_gen_buf_v = false; }
    if (hw_buf_v) { hw_mem = hw_buf; hw_buf_v = false; }
    bool poller_saw_hw = hw_mem;
    int waiter_saw_gen = r_gen_mem;
#endif
    poller_woke = poller_saw_hw;
    waiter_parked = (waiter_saw_gen == seen_gen);
  } else if (order == 1) {
    /* Waiter runs first completely, then poller */
    hw_mem = true;
    waiter_parked = (r_gen_mem == seen_gen);
    r_gen_mem = 1;
    poller_woke = hw_mem;
  } else {
    /* Poller runs first completely, then waiter */
    r_gen_mem = 1;
    poller_woke = hw_mem;
    hw_mem = true;
    waiter_parked = (r_gen_mem == seen_gen);
  }

  /* Must NEVER lose the ready edge (waiter parked AND poller didn't wake!) */
  assert(!(waiter_parked && !poller_woke));
}

/* 4. Verify channel inline-LIFO switch wakes sleeping peer when dq_len > 0 */
static void verify_ch_inline_lifo_dq_wake(void) {
  int dq_len = 1; /* Pair B stacked in carrier's deque while Pair A bounces in lifo */
  uint32_t waiters = 1;
  uint32_t waking = 0;
  uint32_t seq = 10;
  uint32_t peer_saved_seq = 10;

#if MUTANT == 5
  /* BUG: inline LIFO switch ignores non-empty dq -> sleeping peer stays asleep! */
#else
  if (dq_len > 0 && waiters > 0 && waking == 0) {
    waking = 1;
    seq++;
  }
#endif

  /* Sleeping peer MUST observe seq > peer_saved_seq (or waking > 0) so Pair B is stolen */
  assert(waking > 0 && seq > peer_saved_seq);
}

/* 5. Verify No-Dangling-Break-Link invariant under concurrent nowait one-shot reclamation */
static void verify_no_dangling_break_link(void) {
  /* cont_life: 0=captured_unpublished, 1=published, 2=reclaimed_by_peer */
  int cont_life = 0;
  bool brk_links_rawk = true;
  bool inline_eligible = nondet_bool();
  bool oneshot_succeeds = nondet_bool();
  bool peer_reclaims_now = nondet_bool();

  if (!inline_eligible) {
#if MUTANT == 7
    /* BUG: publish raw-k while brk still links to raw-k, then poll! */
    cont_life = 1;
    if (peer_reclaims_now) cont_life = 2;
    /* %sched-switch-next! executes ___POLL / stack_limit while brk_links_rawk==true! */
    assert(!(brk_links_rawk && cont_life == 2));
#else
    /* Protocol A (graft-before-publish): detach brk onto sched-k BEFORE publishing */
    /* Poll before graft is safe because cont_life == 0 (unpublished) */
    assert(!(brk_links_rawk && cont_life == 2));
    brk_links_rawk = false; /* ##continuation-graft-no-winding onto sched-k */
    cont_life = 1;          /* publish raw-k safely on sched-k */
    if (peer_reclaims_now) cont_life = 2;
    /* Subsequent %sched-switch-next! polls safely with brk_links_rawk == false */
    assert(!(brk_links_rawk && cont_life == 2));
#endif
  } else {
    /* Protocol B (atomic no-poll C publish + inline LIFO switch / no-poll graft) */
    cont_life = 1; /* published inside (declare (not interrupts-enabled)) */
    if (peer_reclaims_now) cont_life = 2;
    /* Zero ___POLL points between publish and switch/no-poll-graft! */
    if (oneshot_succeeds) {
      brk_links_rawk = false; /* ___try_return_oneshot_fiber_cont replaces break link */
    } else {
#if MUTANT == 8
      /* BUG: inline switch declines and hits a ___POLL before detaching brk! */
      assert(!(brk_links_rawk && cont_life == 2));
#endif
      /* No-poll 3-arg ##continuation-graft-no-winding onto sched-k */
      brk_links_rawk = false;
    }
    /* Next poll on new fiber or sched-k is guaranteed safe */
    assert(!(brk_links_rawk && cont_life == 2));
  }
}

int main(void) {
  verify_wake_forwarding();
  verify_concurrent_harvest_disjoint();
  verify_dekker_pso_nowait();
  verify_ch_inline_lifo_dq_wake();
  verify_no_dangling_break_link();
  return 0;
}
