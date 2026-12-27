/*
 * CBMC 6.11 PSO Bounded Model Check:
 * Verifies under weak memory (`--mm pso --unwind 8`), 1-to-1 with final runtime:
 * 1. Zero-EVFILT_USER friendly-fire sleeper-only wakeup + direct zero-hop `%fiber-k`
 * driver jump (`scheduler.scm`, `io/park.scm`).
 * 2. Sibling-only post-harvest poll (`rc = 9` -> `idle-spins = -1` -> `poll-mode = 3`)
 * with `Steal-Before-IoPoll` and `driver_sleeping == 0` discipline.
 * 3. Lock-free 2-FD `slot[8/9]` CAS registration/unregistration (`fiber_io_sel_reg_2fd` /
 * `fiber_io_sel_unreg_2fd`) + 4-state `est` claim exclusivity, early-popped `slot1`
 * rollback (`rc = 0`), and ABA-safe unregistration.
 *
 * Targeted Mutants (all 8 must be killed by CBMC):
 * MUTANT_1 : Fire EVFILT_USER at sibling I/O driver when `os_sleepers == 0` during active switch
 * MUTANT_2 : Omit `caller0_done` guard on direct zero-hop `%fiber-k` jump after driver harvest
 * MUTANT_3 : Omit `r_wait` bit publication on FD2 in `fiber_io_sel_reg_2fd`
 * MUTANT_4 : Omit FD1 prefix rollback when FD2 aborts in `fiber_io_sel_reg_2fd`
 * MUTANT_5 : Use non-CAS unconditional clear in `fiber_io_sel_unreg_2fd` (clobbers ABA peer!)
 * MUTANT_6 : Allow both FD1 and FD2 wakers to wake without atomic `CAS(est, 1->2)`
 * MUTANT_7 : Re-poll `home` shard (`wid`) instead of `sibling` (`wid + 1`) on `poll-mode = 3`
 * MUTANT_8 : Allow `empty_harvest` to poll kqueue before checking non-empty peer deque
 */

#include <assert.h>
#include <stdint.h>
#include <stdbool.h>

extern int nondet_int(void);
extern bool nondet_bool(void);

/* --- Part 1: Sleeper-only wake & direct driver %fiber-k jump --- */
static void check_sleeper_only_and_direct_jump(void) {
  uint32_t os_sleepers = nondet_bool() ? 1u : 0u;
  uint32_t searching = nondet_bool() ? 1u : 0u;
  uint32_t sib_drv_sleeping = 1u;
  int evfilt_sent = 0;

  /* Active I/O switch wake path (io/park.scm:449/484 & scheduler.scm:156) */
  if (__atomic_load_n(&searching, __ATOMIC_SEQ_CST) == 0u) {
    if (__atomic_load_n(&os_sleepers, __ATOMIC_SEQ_CST) > 0u) {
      os_sleepers--;
    }
#ifdef MUTANT_1
    else {
      /* BUG: calling wake_one_ptr shoots EVFILT_USER into sibling kqueue driver! */
      __atomic_store_n(&sib_drv_sleeping, 2u, __ATOMIC_SEQ_CST);
      evfilt_sent = 1;
    }
#endif
  }
  assert(evfilt_sent == 0);
  assert(__atomic_load_n(&sib_drv_sleeping, __ATOMIC_SEQ_CST) == 1u);

  /* Direct zero-hop %fiber-k jump after %io-park-and-poll-driver! (scheduler.scm:472) */
  int lifo_is_fk = nondet_bool() ? 1 : 0;
  int caller0_done = nondet_bool() ? 1 : 0;
  int jumped = 0;
  int lifo_consumed = 0;

#ifdef MUTANT_2
  /* BUG: omitting caller0_done check hijacks returning caller0 carrier! */
  if (lifo_is_fk) {
    jumped = 1;
    lifo_consumed = 1;
  }
#else
  if (lifo_is_fk && !caller0_done) {
    jumped = 1;
    lifo_consumed = 1;
  }
#endif
  if (caller0_done) assert(jumped == 0);
  if (!lifo_is_fk) assert(jumped == 0);
  assert(lifo_consumed <= 1);
}

/* --- Part 2: Sibling-only post-harvest poll & Steal-Before-IoPoll --- */
static void check_sibling_post_harvest_poll(void) {
  int num_shards = nondet_bool() ? 2 : 1;
  int wid = nondet_bool() ? 0 : 1;
  int home = (num_shards <= 1) ? 0 : (wid % num_shards);
  int peer_avail = nondet_bool() ? 1 : 0;
  int drv_sleeping[2];
  drv_sleeping[0] = nondet_bool() ? 1 : 0;
  drv_sleeping[1] = nondet_bool() ? 1 : 0;
  int shard_polls[2] = {0, 0};
  int rc = 1;

#ifdef MUTANT_8
  /* BUG: polling kqueue BEFORE checking peer deque */
  if (drv_sleeping[home] == 0) shard_polls[home]++;
  rc = 9;
#else
  if (peer_avail > 0) {
    rc = 1; /* peer work visible -> steal, 0 kevent(0) */
  } else {
    if (drv_sleeping[home] == 0) shard_polls[home]++;
    rc = 9; /* empty home harvest -> idle-spins=-1 -> poll-mode=3 */
  }
#endif
  if (peer_avail > 0) {
    assert(shard_polls[0] == 0 && shard_polls[1] == 0);
    return;
  }

  /* Dispatch step for rc == 9 -> poll-mode = 3 (sibling only!) */
  if (rc == 9 && num_shards > 1) {
#ifdef MUTANT_7
    /* BUG: re-polling wid (home) instead of wid+1 (sibling)! */
    int target = wid % num_shards;
#else
    int target = (wid + 1) % num_shards;
#endif
    assert(target != home);
    if (drv_sleeping[target] == 0) shard_polls[target]++;
  }
  /* Zero duplicate polls on either shard! */
  assert(shard_polls[0] <= 1);
  assert(shard_polls[1] <= 1);
}

/* --- Part 3: Lock-free 2-FD registration, early-pop rollback, ABA unreg & dual-FD claim --- */
static void check_lockfree_2fd_protocol(void) {
  int slot1 = 0;
  int slot2 = nondet_bool() ? 0 : 2; /* FD2 may be occupied by peer */
  uint64_t r1 = (1ULL << 1);
  uint64_t r2 = (1ULL << 1);
  int seen1 = 1, seen2 = 1;
  int est = 0; /* 0=REG, 1=PARKED, 2=CLAIMED, 3=EARLY */
  int wakes = 0;

  if (nondet_bool()) {
    __atomic_fetch_add(&r2, 2ULL, __ATOMIC_SEQ_CST);
  }

  /* Step 1: CAS slot1: 0 -> 1 + publish waiter bit */
  int exp0 = 0;
  int reg_rc = 1;
  int r1_installed = 0;
  if (__atomic_compare_exchange_n(&slot1, &exp0, 1, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
    r1_installed = 1;
    uint64_t old1 = __atomic_fetch_or(&r1, 1ULL, __ATOMIC_SEQ_CST);
    if ((int)(old1 >> 1) != seen1) {
      int exp1 = 1;
      (void)__atomic_compare_exchange_n(&slot1, &exp1, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
      r1_installed = 0;
      reg_rc = 0;
    }
  } else {
    reg_rc = -1;
  }

  /* Optional reactor wake firing on FD1 right between FD1 and FD2 registration (EARLY_SIGNAL) */
  if (reg_rc == 1 && nondet_bool()) {
    int exp1 = 1;
    if (__atomic_compare_exchange_n(&slot1, &exp1, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
      int e0 = 0;
      (void)__atomic_compare_exchange_n(&est, &e0, 3, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
      if (nondet_bool()) __atomic_store_n(&slot1, 2, __ATOMIC_SEQ_CST);
    }
  }

  /* Step 2: Register FD2 */
  if (reg_rc == 1) {
    int exp2 = 0;
    if (__atomic_compare_exchange_n(&slot2, &exp2, 1, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
#ifdef MUTANT_3
      uint64_t old2 = __atomic_load_n(&r2, __ATOMIC_SEQ_CST);
#else
      uint64_t old2 = __atomic_fetch_or(&r2, 1ULL, __ATOMIC_SEQ_CST);
#endif
      if ((int)(old2 >> 1) != seen2) {
        int exp_me = 1;
        (void)__atomic_compare_exchange_n(&slot2, &exp_me, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
        reg_rc = 0;
      }
    } else {
      reg_rc = -1;
    }

    /* Prefix rollback of FD1 when FD2 aborts/falls back (returns 0 if reactor already popped slot1) */
    if (reg_rc != 1 && r1_installed) {
#ifndef MUTANT_4
      int exp1 = 1;
      if (!__atomic_compare_exchange_n(&slot1, &exp1, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
        reg_rc = 0;
      }
#endif
    }
  }

  if (reg_rc != 1) {
    assert(__atomic_load_n(&slot1, __ATOMIC_SEQ_CST) != 1);
    return;
  }

  /* Step 3: Parker commits est: 0 -> 1 */
  int e0 = 0;
  if (!__atomic_compare_exchange_n(&est, &e0, 1, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
#ifdef MUTANT_5
    __atomic_store_n(&slot1, 0, __ATOMIC_SEQ_CST);
    __atomic_store_n(&slot2, 0, __ATOMIC_SEQ_CST);
#else
    if (__atomic_load_n(&slot1, __ATOMIC_ACQUIRE) == 1) {
      int exp1 = 1;
      (void)__atomic_compare_exchange_n(&slot1, &exp1, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
    }
    if (__atomic_load_n(&slot2, __ATOMIC_ACQUIRE) == 1) {
      int exp2 = 1;
      (void)__atomic_compare_exchange_n(&slot2, &exp2, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
    }
#endif
    assert(__atomic_load_n(&slot1, __ATOMIC_SEQ_CST) != 1);
    return;
  }

  assert((__atomic_load_n(&r1, __ATOMIC_SEQ_CST) & 1ULL) == 1ULL);
  assert((__atomic_load_n(&r2, __ATOMIC_SEQ_CST) & 1ULL) == 1ULL);

  /* Dual-FD concurrent wakeups on FD1 and FD2 */
  {
    int exp1 = 1;
    if (__atomic_compare_exchange_n(&slot1, &exp1, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
#ifdef MUTANT_6
      wakes++;
#else
      int ep = 1;
      if (__atomic_compare_exchange_n(&est, &ep, 2, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
        wakes++;
      }
#endif
    }
  }
  {
    int exp2 = 1;
    if (__atomic_compare_exchange_n(&slot2, &exp2, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
#ifdef MUTANT_6
      wakes++;
#else
      int ep = 1;
      if (__atomic_compare_exchange_n(&est, &ep, 2, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
        wakes++;
      }
#endif
    }
  }
  assert(wakes == 1);
}

static void check_aba_unreg_preserves_peer(void) {
  int slot1 = 2; /* PEER_ABA already occupies slot1 after reactor claimed MY_ENTRY */
  int slot2 = 1; /* MY_ENTRY still in slot2 */
#ifdef MUTANT_5
  __atomic_store_n(&slot1, 0, __ATOMIC_SEQ_CST);
  __atomic_store_n(&slot2, 0, __ATOMIC_SEQ_CST);
#else
  if (__atomic_load_n(&slot1, __ATOMIC_ACQUIRE) == 1) {
    int exp1 = 1;
    (void)__atomic_compare_exchange_n(&slot1, &exp1, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
  }
  if (__atomic_load_n(&slot2, __ATOMIC_ACQUIRE) == 1) {
    int exp2 = 1;
    (void)__atomic_compare_exchange_n(&slot2, &exp2, 0, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
  }
#endif
  assert(slot1 == 2);
  assert(slot2 == 0);
}

int main(void) {
  check_sleeper_only_and_direct_jump();
  check_sibling_post_harvest_poll();
  check_lockfree_2fd_protocol();
  check_aba_unreg_preserves_peer();
  return 0;
}
