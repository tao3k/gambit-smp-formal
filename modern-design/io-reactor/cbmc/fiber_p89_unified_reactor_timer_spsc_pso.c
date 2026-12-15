/*
 * Scaled-Up CBMC PSO Verification Suite
 *
 * Verifies ALL 6 unified concurrency protocols under CBMC PSO (--mm pso --unwind 20)
 * plus 8 targeted regression mutants (each must fail with RC=10):
 *
 * -DTEST_DEKKER_PARK_DRIVER : SEQ_CST waiters_count + driver_locked Dekker handoff
 * -DMUTANT_RELAX_DRIVER_LOCK : parker reads driver_locked RELAXED -> RC=10
 * -DMUTANT_SKIP_TIMEOUT_COVER : driver drops handoff on nev==1/timeout -> RC=10
 * -DTEST_COVER_RETRY_NO_COLLISION : O(1) w_cover_shard CAS + bounded retry loop
 * -DMUTANT_NO_COVER_SHARD_CAS : drop per-worker cover_shard CAS -> RC=10
 * -DMUTANT_NO_RETRY_ON_EXIT : drop retry loop on spurious exit -> RC=10
 * -DTEST_INBOX_HIGH32_WAKE : high32-aware targeted inbox wake closes BUG-5
 * -DMUTANT_LOW32_ONLY_INBOX : inbox only checks low32 -> RC=10
 * -DTEST_SPSC_DEKKER_POP : SPSC pop conditional SEQ_CST fence inside (old_h & 1)
 * -DMUTANT_NO_POP_SEQ_CST : omit SEQ_CST fence in SPSC pop -> RC=10
 * -DTEST_SPSC_DEKKER_PUSH : SPSC push conditional SEQ_CST fence inside (raw_t & 2)
 * -DMUTANT_NO_PUSH_SEQ_CST : omit SEQ_CST fence in SPSC push -> RC=10
 * -DTEST_TIMER_SCAN_BIT : FIBER_TIMER_SCAN_BIT read-only tighten + retry republish
 * -DMUTANT_SKIP_SCAN_EP_BUMP : tighten ignores SCAN_BIT -> RC=10
 * -DTEST_BYTE_CREDIT_CONSUME : EV_CLEAR byte-credit consume_read vs bump_and_clear_read
 */

#include <assert.h>

extern void __CPROVER_assume(_Bool);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *, ...);
extern int nondet_int(void);

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WRcumul");
}
static inline void fence_acq(void) {
  __CPROVER_fence("RRfence", "RWfence");
}
static inline void fence_rel(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

/* ============================================================================
 * TEST 1: Unified SEQ_CST waiters_count + driver_locked Dekker handoff
 * ============================================================================ */
#ifdef TEST_DEKKER_PARK_DRIVER
volatile int sh_driver_locked = 1;
volatile int sh_waiters_count = 0;
volatile int fd_has_waiter = 0;
volatile int cover_called_by_parker = 0;
volatile int cover_called_by_driver = 0;
volatile int t0_done = 0;
volatile int t1_done = 0;

static void t_parker(void) {
  /* Publish waiter + increment waiters_count */
  fd_has_waiter = 1;
#ifdef MUTANT_RELAX_DRIVER_LOCK
  fence_rel();
  sh_waiters_count = 1; /* RELEASE store + RELAXED load of driver_locked: NO WRfence! */
#else
  fence_seq_cst();
  sh_waiters_count = 1;
  fence_seq_cst();
#endif
  int dl = sh_driver_locked;
  if (dl == 0) {
    cover_called_by_parker = 1;
  }
  fence_rel();
  t0_done = 1;
}

static void t_driver(void) {
  /* Driver exits kevent (timeout, EINTR, or nev==1) and releases driver_locked=0 SEQ_CST */
  fence_seq_cst();
  sh_driver_locked = 0;
  fence_seq_cst();
#ifndef MUTANT_SKIP_TIMEOUT_COVER
  int wc = sh_waiters_count;
  if (wc > 0) {
    cover_called_by_driver = 1;
  }
#endif
  fence_rel();
  t1_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  t_parker();
  t_driver();
  __CPROVER_assume(t0_done && t1_done);
  fence_acq();
  assert(cover_called_by_parker == 1 || cover_called_by_driver == 1);
  return 0;
}
#endif

/* ============================================================================
 * TEST 2: O(1) w_cover_shard CAS + bounded retry loop (fixes BUG-2a & BUG-2b)
 * ============================================================================ */
#ifdef TEST_COVER_RETRY_NO_COLLISION
volatile int p_low0 = 1;   /* worker 0 parked */
volatile int p_high0 = 0;
volatile int p_low1 = 1;   /* worker 1 parked */
volatile int p_high1 = 0;
volatile int w_cover0 = 0; /* p->workers[0].cover_shard: 0=free, s+1 */
volatile int w_cover1 = 0;
volatile int sh0_cw = 0;   /* shard 0 cover_waking: 0, 1, wid+2 */
volatile int sh1_cw = 0;   /* shard 1 cover_waking: 0, 1, wid+2 */
volatile int w0_got_cov = 0;
volatile int w0_sig = 0;
volatile int w1_sig = 0;
volatile int t0_done = 0;
volatile int t1_done = 0;
volatile int t2_done = 0;

static int try_claim_parked(void) {
  int wid = -1;
  __CPROVER_atomic_begin();
  if (p_low0) { p_low0 = 0; p_high0 = 1; wid = 0; }
  else if (p_low1) { p_low1 = 0; p_high1 = 1; wid = 1; }
  __CPROVER_atomic_end();
  fence_seq_cst();
  return wid;
}

static int try_bind_cover_shard(int wid, int s1) {
#ifdef MUTANT_NO_COVER_SHARD_CAS
  (void)wid; (void)s1;
  return 1; /* Mutant: no mutual exclusion on cover_shard -> both shards claim wid! */
#else
  int ok = 0;
  __CPROVER_atomic_begin();
  if (wid == 0 && w_cover0 == 0) { w_cover0 = s1; ok = 1; }
  else if (wid == 1 && w_cover1 == 0) { w_cover1 = s1; ok = 1; }
  __CPROVER_atomic_end();
  fence_seq_cst();
  return ok;
#endif
}

static int try_reclaim_cover_shard(int wid, int s1) {
  int ok = 0;
  __CPROVER_atomic_begin();
  if (wid == 0 && w_cover0 == s1) { w_cover0 = 0; ok = 1; }
  else if (wid == 1 && w_cover1 == s1) { w_cover1 = 0; ok = 1; }
  __CPROVER_atomic_end();
  fence_seq_cst();
  return ok;
}

static void ensure_covered_shard(int s) {
  int ok_lock = 0;
  __CPROVER_atomic_begin();
  if (s == 0 && sh0_cw == 0) { sh0_cw = 1; ok_lock = 1; }
  else if (s == 1 && sh1_cw == 0) { sh1_cw = 1; ok_lock = 1; }
  __CPROVER_atomic_end();
  if (!ok_lock) return;
  fence_seq_cst();

  int max_it =
#ifdef MUTANT_NO_RETRY_ON_EXIT
    1;
#else
    3;
#endif
  for (int it = 0; it < max_it; it++) {
    int wid = try_claim_parked();
    if (wid < 0) break;
    if (!try_bind_cover_shard(wid, s + 1)) {
      if (wid == 0) w0_sig = 1; else w1_sig = 1;
      continue;
    }
    int tag = wid + 2;
    if (s == 0) sh0_cw = tag; else sh1_cw = tag;
    fence_seq_cst();
    int still_waking = (wid == 0) ? p_high0 : p_high1;
    if (still_waking) {
      if (wid == 0) w0_sig = 1; else w1_sig = 1;
      return;
    }
    /* Worker already left wait before waking check! */
    if (try_reclaim_cover_shard(wid, s + 1)) {
      /* Worker did NOT take cover token -> reset sh_cw=1 and retry next parked worker! */
      if (s == 0) sh0_cw = 1; else sh1_cw = 1;
      fence_seq_cst();
      continue;
    } else {
      /* Worker ALREADY took cover token in leave_wait -> clear stale sh_cw tag and return! */
      __CPROVER_atomic_begin();
      if (s == 0 && sh0_cw == tag) sh0_cw = 0;
      else if (s == 1 && sh1_cw == tag) sh1_cw = 0;
      __CPROVER_atomic_end();
      return;
    }
  }
  __CPROVER_atomic_begin();
  if (s == 0 && sh0_cw == 1) sh0_cw = 0;
  else if (s == 1 && sh1_cw == 1) sh1_cw = 0;
  __CPROVER_atomic_end();
}

static void t_shard0(void) {
  ensure_covered_shard(0);
  fence_rel();
  t0_done = 1;
}

static void t_shard1(void) {
  ensure_covered_shard(1);
  fence_rel();
  t1_done = 1;
}

static void t_worker0_spurious_exit_and_repark(void) {
  /* Worker 0 spuriously leaves wait (maybe re-parks if nondet) */
  fence_seq_cst();
  __CPROVER_atomic_begin();
  p_low0 = 0; p_high0 = 0;
  __CPROVER_atomic_end();
  fence_seq_cst();
  int cs = 0;
  __CPROVER_atomic_begin();
  cs = w_cover0; w_cover0 = 0;
  __CPROVER_atomic_end();
  fence_seq_cst();
  if (cs > 0) {
    w0_got_cov = cs;
    __CPROVER_atomic_begin();
    if (cs == 1 && sh0_cw == 2) sh0_cw = 0;
    else if (cs == 2 && sh1_cw == 2) sh1_cw = 0;
    __CPROVER_atomic_end();
  }
  if (nondet_int() && cs == 0) {
    /* Re-park worker 0 to exercise ABA! */
    __CPROVER_atomic_begin();
    p_low0 = 1;
    __CPROVER_atomic_end();
  }
  fence_rel();
  t2_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  t_shard0();
__CPROVER_ASYNC_2:
  t_shard1();
  t_worker0_spurious_exit_and_repark();
  __CPROVER_assume(t0_done && t1_done && t2_done);
  fence_acq();
  /* 1. Never double-assign same worker to both shards */
  assert(!(sh0_cw >= 2 && sh0_cw == sh1_cw));
  /* 2. If worker 0 exited without re-parking & didn't take cover for shard 0, shard 0 MUST have covered worker 1 (or shard 1 took w1 and w0 took shard 0)! */
  assert(sh0_cw != 1 && sh1_cw != 1);
  /* If neither worker got cover for shard 0 and worker 1 is still parked, shard 0 failed to retry! */
  assert(!(sh0_cw == 0 && w0_got_cov != 1 && p_low1 == 1));
  return 0;
}
#endif

/* ============================================================================
 * TEST 3: High32-aware targeted inbox wake (fixes BUG-5)
 * ============================================================================ */
#ifdef TEST_INBOX_HIGH32_WAKE
volatile int p_low = 1;
volatile int p_high = 0;
volatile int inbox_cnt = 0;
volatile int ulock_sig = 0;
volatile int claim_preempted = 0;
volatile int t0_done = 0;
volatile int t1_done = 0;

static void t_cover_claim_preempted(void) {
  __CPROVER_atomic_begin();
  if (p_low) { p_low = 0; p_high = 1; }
  __CPROVER_atomic_end();
  /* Preempted before signaling ulock! */
  claim_preempted = 1;
  fence_rel();
  t0_done = 1;
}

static void t_route_inbox(void) {
  fence_seq_cst();
  inbox_cnt = 1;
  fence_seq_cst();
  int do_sig = 0;
  __CPROVER_atomic_begin();
  if (p_low) { p_low = 0; p_high = 1; do_sig = 1; }
#ifndef MUTANT_LOW32_ONLY_INBOX
  else if (p_high) { do_sig = 1; }
#endif
  __CPROVER_atomic_end();
  if (do_sig) ulock_sig = 1;
  fence_rel();
  t1_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  t_cover_claim_preempted();
  t_route_inbox();
  __CPROVER_assume(t0_done && t1_done);
  fence_acq();
  assert(ulock_sig == 1);
  return 0;
}
#endif

/* ============================================================================
 * TEST 4: SPSC Pop conditional SEQ_CST fence inside (old_h & 1) (fixes BUG-4a)
 * ============================================================================ */
#ifdef TEST_SPSC_DEKKER_POP
volatile int head_word = 1; /* pos=0, tx_wait=1 already set from prior round; cap=1, tail=1 */
volatile int txf = 0;
volatile int tx_parked = 0;
volatile int tx_woken = 0;
volatile int t0_done = 0;
volatile int t1_done = 0;

static void t_sender_park(void) {
  fence_seq_cst();
  txf = 1;
  fence_seq_cst();
  int rh = head_word;
  fence_seq_cst();
  if ((1 - (rh >> 1)) >= 1) {
    tx_parked = 1;
  } else {
    tx_woken = 1;
  }
  fence_rel();
  t0_done = 1;
}

static void t_receiver_spsc_pop(void) {
  fence_rel();
  int old_h = head_word;
  head_word = old_h + 2; /* RELEASE fetch_add(+2) */
  if (old_h & 1) {
#ifndef MUTANT_NO_POP_SEQ_CST
    fence_seq_cst();     /* FIX: zero-cost when tx_wait==0, closes ARM64/PSO Dekker when tx_wait==1! */
#endif
    int tf = txf;
    fence_acq();
    if (tf == 1) tx_woken = 1;
  }
  fence_rel();
  t1_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  t_sender_park();
  t_receiver_spsc_pop();
  __CPROVER_assume(t0_done && t1_done);
  fence_acq();
  assert(!(tx_parked == 1 && tx_woken == 0));
  return 0;
}
#endif

/* ============================================================================
 * TEST 5: SPSC Push conditional SEQ_CST fence inside (raw_t & 2) (fixes BUG-4b)
 * ============================================================================ */
#ifdef TEST_SPSC_DEKKER_PUSH
volatile int tail_word = 2; /* pos=0, rx_wait=2 already set from prior round; head=0 */
volatile int rxf = 0;
volatile int rx_parked = 0;
volatile int rx_woken = 0;
volatile int t0_done = 0;
volatile int t1_done = 0;

static void t_receiver_park(void) {
  fence_seq_cst();
  rxf = 1;
  fence_seq_cst();
  int rt = tail_word;
  fence_seq_cst();
  if ((rt >> 2) == 0) {
    rx_parked = 1;
  } else {
    rx_woken = 1;
  }
  fence_rel();
  t0_done = 1;
}

static void t_sender_spsc_push(void) {
  fence_rel();
  int raw_t = tail_word;
  tail_word = raw_t + 4; /* RELEASE CAS pos 0 -> 1 */
  if (raw_t & 2) {
#ifndef MUTANT_NO_PUSH_SEQ_CST
    fence_seq_cst();     /* FIX: closes Store-Load Dekker when rx_wait==1! */
#endif
    int rf = rxf;
    fence_acq();
    if (rf == 1) rx_woken = 1;
  }
  fence_rel();
  t1_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  t_receiver_park();
  t_sender_spsc_push();
  __CPROVER_assume(t0_done && t1_done);
  fence_acq();
  assert(!(rx_parked == 1 && rx_woken == 0));
  return 0;
}
#endif

/* ============================================================================
 * TEST 6: FIBER_TIMER_SCAN_BIT read-only tighten + bounded retry republish
 * ============================================================================ */
#ifdef TEST_TIMER_SCAN_BIT
/* Packed timer_state: ep (bits 16..30), scan_bit (bit 15), dl (bits 0..14) */
#define TS_DL_MASK   0x7FFF
#define TS_SCAN_BIT  0x8000
#define TS_EP_SHIFT  16

volatile int timer_state = 100; /* expired dl=100, ep=0, scan=0 */
volatile int tw0_dl = 0;        /* shard 0 already drained */
volatile int tw1_dl = 300;      /* shard 1 has future timer dl=300 */
volatile int t0_done = 0;
volatile int t1_done = 0;

static void t_scheduler_tighten(void) {
  /* Schedule dl=200 on shard 0 (> expired cur_dl=100, < shard 1's 300!) */
  int dl = 200;
  fence_seq_cst();
  tw0_dl = dl;
  fence_seq_cst();
  for (int it = 0; it < 4; it++) {
    int cur = timer_state;
    int cur_dl = cur & TS_DL_MASK;
    int scan = (cur & TS_SCAN_BIT) != 0;
#ifdef MUTANT_SKIP_SCAN_EP_BUMP
    if (cur_dl != 0 && dl >= cur_dl) break; /* Mutant: ignores SCAN_BIT -> scanner misses dl=200! */
#else
    if (cur_dl != 0 && dl >= cur_dl && !scan) break;
#endif
    int tighten = (cur_dl == 0 || dl < cur_dl);
    int next_ep = ((cur >> TS_EP_SHIFT) + 1) & 0x7F;
    int next_dl = tighten ? dl : cur_dl;
    int desired = (next_ep << TS_EP_SHIFT) | (cur & TS_SCAN_BIT) | next_dl;
    int ok = 0;
    __CPROVER_atomic_begin();
    if (timer_state == cur) { timer_state = desired; ok = 1; }
    __CPROVER_atomic_end();
    fence_seq_cst();
    if (ok) break;
  }
  fence_rel();
  t0_done = 1;
}

static void t_republish_scanner(void) {
  /* Bounded retry republish with FIBER_TIMER_SCAN_BIT */
  for (int attempt = 0; attempt < 4; attempt++) {
    int old_st = 0;
    __CPROVER_atomic_begin();
    timer_state = timer_state | TS_SCAN_BIT;
    old_st = timer_state;
    __CPROVER_atomic_end();
    fence_seq_cst();

    int d0 = tw0_dl;
    int d1 = tw1_dl;
    int mn = 0;
    if (d0 > 0) mn = d0;
    if (d1 > 0 && (mn == 0 || d1 < mn)) mn = d1;

    int next_ep = ((old_st >> TS_EP_SHIFT) + 1) & 0x7F;
    int desired = (next_ep << TS_EP_SHIFT) | mn; /* clears TS_SCAN_BIT */
    int ok = 0;
    __CPROVER_atomic_begin();
    if (timer_state == old_st) { timer_state = desired; ok = 1; }
    __CPROVER_atomic_end();
    fence_seq_cst();
    if (ok) break;
  }
  fence_rel();
  t1_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  t_scheduler_tighten();
  t_republish_scanner();
  __CPROVER_assume(t0_done && t1_done);
  fence_acq();
  int final_dl = timer_state & TS_DL_MASK;
  /* Must NEVER lose dl=200 (i.e. final_dl must NOT be 300 or 0) AND must NOT stay stuck at expired 100! */
  assert(final_dl == 200);
  assert((timer_state & TS_SCAN_BIT) == 0);
  return 0;
}
#endif

/* ============================================================================
 * TEST 7: EV_CLEAR byte-credit consume_read vs bump_and_clear_read soundness
 * ============================================================================ */
#ifdef TEST_BYTE_CREDIT_CONSUME
volatile int kernel_data = 0; /* 0 = prior read returned EAGAIN */
volatile int r_state = 2;     /* gen=0, ready=1 (bit1), has_waiter=0 (bit0) */
volatile int r_fast = 0;
volatile int waiter_parked = 0;
volatile int waiter_woken = 0;
volatile int t0_done = 0;
volatile int t1_done = 0;

static void t_reader_park(void) {
  int prev = 0;
  __CPROVER_atomic_begin();
  prev = r_state;
  r_state = prev & ~2; /* consume_read clears bit1 */
  __CPROVER_atomic_end();
  fence_seq_cst();
  int obs_gen = prev >> 2;
  /* Non-blocking read check before parking: if kernel_data arrived before obs_gen, read succeeds! */
  if (kernel_data) {
    waiter_woken = 1;
    fence_rel();
    t0_done = 1;
    return;
  }
  r_fast = 1;
  fence_seq_cst();
  int ok = 0;
  __CPROVER_atomic_begin();
  if ((r_state >> 2) == obs_gen) {
    r_state = r_state | 1;
    ok = 1;
  }
  __CPROVER_atomic_end();
  fence_seq_cst();
  if (ok) waiter_parked = 1;
  else { r_fast = 0; waiter_woken = 1; }
  fence_rel();
  t0_done = 1;
}

static void t_kqueue_bump(void) {
  kernel_data = 1;
  fence_seq_cst();
  int prev = 0;
  __CPROVER_atomic_begin();
  prev = r_state;
  int next_gen = (prev >> 2) + 1;
  r_state = (next_gen << 2) | 2; /* gen++, ready=1, has_waiter=0 */
  __CPROVER_atomic_end();
  fence_seq_cst();
  if ((prev & 1) && r_fast) {
    r_fast = 0;
    waiter_woken = 1;
  }
  fence_rel();
  t1_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  t_reader_park();
  t_kqueue_bump();
  __CPROVER_assume(t0_done && t1_done);
  fence_acq();
  assert(!(waiter_parked == 1 && waiter_woken == 0));
  return 0;
}
#endif

/* ============================================================================
 * TEST 8: Dekker-sound clear of sticky tx_wait on SPSC/MPMC pop fast path
 * ============================================================================ */
#ifdef TEST_SPSC_CLEAR_WAITBIT
/* Channel is STILL full (tail=2, cap=1, head pos=1, tx_wait=1).
 * Receiver clears stale tx_wait while sender concurrently parks in txf! */
volatile int head_word = 3; /* pos=1, tx_wait=1 */
volatile int txf = 0;
volatile int tx_parked = 0;
volatile int tx_woken = 0;
volatile int t0_done = 0;
volatile int t1_done = 0;

static void t_sender_park_full(void) {
  fence_seq_cst();
  txf = 1;
  fence_seq_cst();
  int rh = head_word;
  fence_seq_cst();
  if ((rh & 1) == 0) {
    /* Sender saw tx_wait==0 -> must set tx_wait back to 1! */
    __CPROVER_atomic_begin();
    head_word = head_word | 1;
    __CPROVER_atomic_end();
    fence_seq_cst();
  }
  tx_parked = 1;
  fence_rel();
  t0_done = 1;
}

static void t_receiver_clear_waitbit(void) {
  int cleared = 0;
  __CPROVER_atomic_begin();
  if (head_word & 1) { head_word = head_word & ~1; cleared = 1; }
  __CPROVER_atomic_end();
  fence_seq_cst();
#ifndef MUTANT_NO_RECHECK_AFTER_CLEAR
  if (cleared) {
    int tf = txf;
    fence_seq_cst();
    if (tf == 1) {
      __CPROVER_atomic_begin();
      head_word = head_word | 1;
      __CPROVER_atomic_end();
      fence_seq_cst();
      tx_woken = 1;
    }
  }
#endif
  fence_rel();
  t1_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  t_sender_park_full();
  t_receiver_clear_waitbit();
  __CPROVER_assume(t0_done && t1_done);
  fence_acq();
  /* If sender parked (not yet woken), tx_wait bit 0 MUST remain 1 so the NEXT pop wakes it! */
  assert(!(tx_parked == 1 && tx_woken == 0 && (head_word & 1) == 0));
  return 0;
}
#endif
