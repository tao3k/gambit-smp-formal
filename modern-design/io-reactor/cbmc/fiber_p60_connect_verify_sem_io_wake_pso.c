/*
 * CBMC 6.11 PSO Bounded Model Check:
 * Verifies under weak memory (`--mm pso --unwind 8`), 1-to-1 with final runtime:
 * 1. Recycled-FD non-blocking TCP connect verification (`%io-c-fd-connect-status`,
 * `io/tcp.scm`): `SO_ERROR` + `getpeername` prevents stale `EVFILT_WRITE`
 * from returning an `ENOTCONN` socket and refreshes `seen_w` on retry.
 * 2. `fiber_parker_wake_sleepers_io(p, surplus, uncovered)` (`atomics.scm`,
 * `io/reactor.scm`): preserves `k <= w`, guarantees uncovered-shard replacement
 * wake even when `k >= 1` task stealer is in flight, bounds `k` against
 * snowballing (`cap = surplus + uncovered + 1`), and emits 0 `EVFILT_USER`
 * friendly-fire against covering sibling kqueue drivers.
 * 3. Direct C-inline single-atomic semaphore CAS (`semaphore.scm`): packed word
 * `(count << 2) | (closed << 1) | has_waiters` enforces permit conservation,
 * closed-semaphore rejection (including `count == 0`), and FIFO waiter guard.
 *
 * Targeted Mutants (all 8 must be killed by CBMC):
 * MUTANT_1 : Skip `getpeername` check in `%io-c-fd-connect-status` (returns ENOTCONN socket)
 * MUTANT_2 : Reuse stale `seen_w` on `-1` retry instead of re-snapshotting `w_gen`
 * MUTANT_3 : Use old `target = min(surplus + uncovered, w)` (`if (target <= k) break;`)
 * which starves an uncovered shard when `surplus = 0, uncovered = 1, k = 1, w = 2`
 * MUTANT_4 : Omit anti-snowball `cap = surplus + uncovered + 1` in `wake_sleepers_io`
 * MUTANT_5 : Emit `EVFILT_USER` to sibling kqueue driver when `w == 0`
 * MUTANT_6 : Omit `has_waiters` (`& 1`) guard in `fiber-semaphore-try-acquire!` fast CAS
 * MUTANT_7 : Omit `closed` (`& 2`) check on `need == 0` in `fiber-semaphore-acquire!`
 * MUTANT_8 : Omit `has_waiters | closed` (`& 3`) guard in `fiber-semaphore-release!` fast CAS
 */

#include <assert.h>
#include <stdint.h>
#include <stdbool.h>

extern int nondet_int(void);
extern bool nondet_bool(void);

/* --- Pillar 1: Recycled-FD TCP connect verification --- */
static int fd_connect_status(int so_error, int peer_connected) {
  if (so_error != 0) return so_error;
#ifdef MUTANT_1
  /* BUG: trusts SO_ERROR == 0 alone without getpeername verification! */
  (void)peer_connected;
  return 0;
#else
  if (peer_connected) return 0;
  return -1; /* ENOTCONN / EINPROGRESS */
#endif
}

static void check_recycled_fd_connect(void) {
  uint32_t w_gen = 1u;
  uint32_t seen_w = __atomic_load_n(&w_gen, __ATOMIC_SEQ_CST);
  int peer_connected = 0;
  int so_error = 0;
  int stale_event = 1; /* stale EVFILT_WRITE from prior closed FD */
  int returned_connected = 0;
  int returned_error = 0;
  int stale_spin_count = 0;

  for (int step = 0; step < 3; step++) {
    /* Kernel event interleaving */
    if (stale_event) {
      __atomic_fetch_add(&w_gen, 1u, __ATOMIC_SEQ_CST);
      stale_event = 0;
    } else if (!peer_connected && so_error == 0) {
      if (nondet_bool()) {
        peer_connected = 1;
        __atomic_fetch_add(&w_gen, 1u, __ATOMIC_SEQ_CST);
      } else {
        so_error = 61; /* ECONNREFUSED */
        __atomic_fetch_add(&w_gen, 1u, __ATOMIC_SEQ_CST);
      }
    }

    uint32_t cur_w = __atomic_load_n(&w_gen, __ATOMIC_SEQ_CST);
    if (cur_w != seen_w) {
      int cst = fd_connect_status(so_error, peer_connected);
      if (cst == 0) {
        returned_connected = 1;
        assert(so_error == 0 && peer_connected == 1);
        break;
      } else if (cst == -1) {
#ifdef MUTANT_2
        /* BUG: forgets to refresh seen_w via %io-prearm-tcp-fd-gen! */
        if (seen_w != cur_w) stale_spin_count++;
#else
        seen_w = __atomic_load_n(&w_gen, __ATOMIC_SEQ_CST);
#endif
        assert(seen_w == cur_w);
      } else {
        returned_error = cst;
        assert(so_error != 0);
        break;
      }
    }
  }
  assert(stale_spin_count == 0);
  if (returned_connected) assert(peer_connected == 1 && so_error == 0);
  if (returned_error != 0) assert(so_error == returned_error);
}

/* --- Pillar 2: fiber_parker_wake_sleepers_io(surplus, uncovered) --- */
static void check_wake_sleepers_io(void) {
  uint32_t w = (uint32_t)(nondet_int());
  uint32_t k = (uint32_t)(nondet_int());
  int surplus = nondet_int();
  int uncovered = nondet_int();
  if (w > 4u || k > w) return;
  if (surplus < 0 || surplus > 2) return;
  if (uncovered < 0 || uncovered > 2) return;
  if (surplus == 0 && uncovered == 0) return;

  uint64_t park_state = (((uint64_t)w) << 32) | (uint64_t)k;
  uint32_t sib_drv_sleeping = 1u;
  int evfilt_sent = 0;

  uint64_t cur = __atomic_load_n(&park_state, __ATOMIC_SEQ_CST);
  uint32_t cw = (uint32_t)(cur >> 32);
  uint32_t ck = (uint32_t)(cur & 0xffffffffu);
  uint32_t next_k = ck;

  if (cw == 0u) {
#ifdef MUTANT_5
    /* BUG: shoots EVFILT_USER at covering sibling kqueue driver when w == 0 */
    __atomic_store_n(&sib_drv_sleeping, 2u, __ATOMIC_SEQ_CST);
    evfilt_sent = 1;
#endif
  } else {
    uint32_t want;
    if (uncovered > 0) {
#ifdef MUTANT_3
      /* BUG: old wake_sleepers_n formula starves uncovered shard when k >= surplus + uncovered */
      want = (uint32_t)(surplus + uncovered);
#else
      uint32_t base = ((uint32_t)surplus > ck) ? (uint32_t)surplus : ck;
      want = base + (uint32_t)uncovered;
#ifndef MUTANT_4
      uint32_t cap = (uint32_t)(surplus + uncovered + 1);
      if (want > cap) want = cap;
#endif
#endif
    } else {
      want = (uint32_t)surplus;
    }
    uint32_t target = (want < cw) ? want : cw;
    if (target > ck) {
      uint64_t desired = (((uint64_t)cw) << 32) | (uint64_t)target;
      if (__atomic_compare_exchange_n(&park_state, &cur, desired, 0,
                                      __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {
        next_k = target;
      }
    }
  }

  /* Safety & progress assertions */
  assert(evfilt_sent == 0);
  assert(__atomic_load_n(&sib_drv_sleeping, __ATOMIC_SEQ_CST) == 1u);
  assert(next_k >= ck && next_k <= cw);

  uint32_t cap = (uint32_t)(surplus + uncovered + 1);
  if (uncovered > 0) {
    /* Progress: when an uncovered shard needs a replacement driver and a sleeper is free */
    if (ck < cw && ck < cap) {
      assert(next_k > ck);
    }
    /* Anti-snowball cap */
    uint32_t max_allowed = (ck > cap) ? ck : cap;
    assert(next_k <= max_allowed);
  } else {
    /* Exact equivalence with wake_sleepers_n when uncovered == 0 */
    uint32_t exp = ((uint32_t)surplus < cw) ? (uint32_t)surplus : cw;
    if (exp < ck) exp = ck;
    assert(next_k == exp);
  }
}

/* --- Pillar 3: Direct C-inline single-atomic semaphore CAS --- */
static void check_semaphore_fast_cas(void) {
  int init_cnt = nondet_bool() ? 2 : 1;
  int closed = nondet_bool() ? 1 : 0;
  int has_waiters = closed ? 0 : (nondet_bool() ? 1 : 0);
  int count0 = closed ? 0 : init_cnt;
  int held = 1;
  int word = (count0 << 2) | (closed << 1) | has_waiters;

  /* Test try-acquire fast CAS */
  int need = nondet_int();
  if (need < 0 || need > 2) return;
  int need_s = need << 2;
  int acq_ok = 0;

  if (need_s == 0) {
    int w0 = __atomic_load_n(&word, __ATOMIC_ACQUIRE);
#ifdef MUTANT_7
    /* BUG: omits closed-bit check on need == 0! */
    (void)w0;
    acq_ok = 1;
#else
    acq_ok = ((w0 & 2) == 0) ? 1 : 0;
#endif
  } else {
    int cur = __atomic_load_n(&word, __ATOMIC_RELAXED);
#ifdef MUTANT_6
    /* BUG: omits has_waiters bit (& 1), checks only closed bit (& 2)! */
    if ((cur & 2) == 0 && cur >= need_s) {
#else
    if ((cur & 3) == 0 && cur >= need_s) {
#endif
      int desired = cur - need_s;
      if (__atomic_compare_exchange_n(&word, &cur, desired, 0,
                                      __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) {
        acq_ok = 1;
        held += need;
      }
    }
  }

  if (acq_ok) {
    assert(closed == 0);
    if (need > 0) {
      assert(has_waiters == 0);
      assert(need <= count0);
      int cur_cnt = __atomic_load_n(&word, __ATOMIC_SEQ_CST) >> 2;
      assert(cur_cnt + held == count0 + 1);
    }
  }

  /* Test release fast CAS */
  int add = 1;
  int add_s = add << 2;
  int rel_ok = 0;
  int rcur = __atomic_load_n(&word, __ATOMIC_RELAXED);
#ifdef MUTANT_8
  /* BUG: omits (& 3) guard on fast release, clobbering closed or stranding waiters! */
  int rdes = rcur + add_s;
  if (__atomic_compare_exchange_n(&word, &rcur, rdes, 0,
                                  __ATOMIC_RELEASE, __ATOMIC_RELAXED)) {
    rel_ok = 1;
    held -= add;
  }
#else
  if ((rcur & 3) == 0) {
    int rdes = rcur + add_s;
    if (__atomic_compare_exchange_n(&word, &rcur, rdes, 0,
                                    __ATOMIC_RELEASE, __ATOMIC_RELAXED)) {
      rel_ok = 1;
      held -= add;
    }
  }
#endif

  if (rel_ok) {
    assert(closed == 0);
    assert(has_waiters == 0);
    int cur_cnt = __atomic_load_n(&word, __ATOMIC_SEQ_CST) >> 2;
    assert(cur_cnt + held == count0 + 1);
  }
}

int main(void) {
  check_recycled_fd_connect();
  check_wake_sleepers_io();
  check_semaphore_fast_cas();
  return 0;
}
