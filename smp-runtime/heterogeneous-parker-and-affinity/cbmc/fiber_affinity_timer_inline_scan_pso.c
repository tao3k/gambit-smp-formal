/*
 * CBMC PSO Verification Harness (`cbmc --mm pso --unwind 8`) for:
 * 1) `%wake-fk-affinity!` empty-inbox guard (`inbox_count == 0`), sleeping I/O
 * shard pre-check (`!was_parked && io_slp`), and Dekker SEQ_CST worker / I/O
 * driver wakeup (zero lost wakeups under PSO store-buffer reordering).
 * 2) C-Inline `%timer-first-due-c` prefix-skip completeness & soundness.
 * 3) C-Inline `%timer-any-pending?` & `%timer-earliest-wait-us` `[25, max_us]` / `0` clamp.
 *
 * Includes 8 compile-time mutation flags (`-DMUTANT_1` .. `-DMUTANT_8`) to verify
 * 8/8 mutant kill rate.
 */
#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);

#define NUM_WORKERS 6
#define NUM_PCORES  4
#define INBOX_CAP   4

static volatile int g_inbox_count = 0;
static volatile uint32_t g_p_bits = 0;
static volatile uint32_t g_io_sleeping = 0;
static volatile int g_woke_worker = 0;
static volatile int g_woke_io = 0;
static volatile int g_worker_parked_forever = 0;

static void seq_fence(void) {
#if defined(MUTANT_1)
  /* Mutant 1: drop SEQ_CST fence in Dekker handshake */
#else
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
}

static int affinity_try_route_and_wake(int own, int wid, int pc, int nw, int cur_cnt) {
#if defined(MUTANT_2)
  /* Mutant 2: omit E-core guard (own < pc) */
  int ok = (own >= 0 && own < nw && own != wid && cur_cnt == 0);
#elif defined(MUTANT_3)
  /* Mutant 3: omit self-routing guard (own != wid) */
  int ok = (own >= 0 && own < pc && own < nw && cur_cnt == 0);
#elif defined(MUTANT_4)
  /* Mutant 4: allow routing onto non-empty inbox (cur_cnt < INBOX_CAP) */
  int ok = (own >= 0 && own < pc && own < nw && own != wid && cur_cnt < INBOX_CAP);
#else
  int ok = (own >= 0 && own < pc && own < nw && own != wid && cur_cnt == 0);
#endif
  if (!ok) return 0;

  uint32_t bit = (1u << (unsigned int)own);
  int was_parked = ((g_p_bits & bit) != 0u);
  if (!was_parked && g_io_sleeping == 1u) return 0;

  g_inbox_count = cur_cnt + 1;
  seq_fence();

  if (g_p_bits & bit) {
    g_p_bits &= ~bit;
    g_woke_worker = 1;
  } else if (!was_parked) {
#if defined(MUTANT_5)
    /* Mutant 5: forget Dekker fallback wake if I/O driver entered kevent after pre-check */
#else
    if (g_io_sleeping == 1u) {
      g_io_sleeping = 2u;
      g_woke_io = 1;
    }
#endif
  }
  return 1;
}

/* Isolated Dekker SEQ_CST state for sleeping I/O driver race */
static volatile int g2_inbox_count = 0;
static volatile uint32_t g2_io_sleeping = 0;
static volatile int g2_woke_io = 0;
static volatile int g2_io_slept_forever = 0;

static void affinity_push_and_wake_io(void) {
  g2_inbox_count = 1;
  seq_fence();
#if defined(MUTANT_5)
  /* Mutant 5: omit sleeping I/O driver wake */
#else
  if (g2_io_sleeping == 1u) {
    g2_io_sleeping = 2u;
    g2_woke_io = 1;
  }
#endif
}

/* C-inline `%timer-first-due-c` */
static int timer_first_due_4(int d0, int d1, int d2, int d3, int now) {
  int d[4] = { d0, d1, d2, d3 };
  int found = -1;
  for (int i = 0; i < 4; i++) {
    int ndl = d[i];
#if defined(MUTANT_6)
    /* Mutant 6: strict `<` instead of `<=` misses deadline == now */
    if (ndl > 0 && ndl < now) { found = i; break; }
#else
    if (ndl > 0 && ndl <= now) { found = i; break; }
#endif
  }
  return found;
}

/* C-inline `%timer-earliest-wait-us` */
static int timer_earliest_wait_4(int d0, int d1, int d2, int d3, int now, int max_us) {
  int d[4] = { d0, d1, d2, d3 };
  int min_dl = 0;
  for (int i = 0; i < 4; i++) {
    int ndl = d[i];
    if (ndl > 0 && (min_dl == 0 || ndl < min_dl)) min_dl = ndl;
  }
  if (min_dl == 0) return max_us;
  int rem = min_dl - now;
#if defined(MUTANT_7)
  /* Mutant 7: return 25 even when already expired (rem <= 0) */
  if (rem < 25) return 25;
#else
  if (rem <= 0) return 0;
#endif
#if defined(MUTANT_8)
  /* Mutant 8: omit max_us upper clamp */
  if (rem < 25) return 25;
#else
  if (rem >= max_us) return max_us;
  if (rem < 25) return 25;
#endif
  return rem;
}

int main(void) {
  /* 1. Verify affinity routing guards and empty-inbox zero-queueing rule */
  int own = nondet_int();
  int wid = nondet_int();
  int cur_cnt = nondet_int();
  __CPROVER_assume(own >= 0 && own < NUM_WORKERS);
  __CPROVER_assume(wid >= 0 && wid < NUM_WORKERS);
  __CPROVER_assume(cur_cnt >= 0 && cur_cnt <= INBOX_CAP);

  g_inbox_count = cur_cnt;
  g_p_bits = 0;
  g_io_sleeping = 0;
  g_woke_worker = 0;
  g_woke_io = 0;

  int routed = affinity_try_route_and_wake(own, wid, NUM_PCORES, NUM_WORKERS, cur_cnt);
  if (routed) {
    assert(own < NUM_PCORES);
    assert(own != wid);
    assert(g_inbox_count == 1);
  }

  /* 2. Verify Dekker PSO zero-lost-wakeup against worker parking (own=1, wid=0) */
  g_inbox_count = 0;
  g_p_bits = 0;
  g_io_sleeping = 0;
  g_woke_worker = 0;
  g_woke_io = 0;
  g_worker_parked_forever = 0;

  __CPROVER_ASYNC_1: {
    g_p_bits = (1u << 1);
    seq_fence();
    if (g_inbox_count == 0) {
      g_worker_parked_forever = 1;
    } else {
      g_p_bits &= ~(1u << 1);
    }
  }
  {
    (void)affinity_try_route_and_wake(1, 0, NUM_PCORES, NUM_WORKERS, 0);
  }
  assert(!(g_worker_parked_forever == 1 && g_woke_worker == 0 && (g_p_bits & (1u << 1))));

  /* 3. Verify Dekker PSO zero-lost-wakeup against sleeping I/O driver race */
  g2_inbox_count = 0;
  g2_io_sleeping = 0;
  g2_woke_io = 0;
  g2_io_slept_forever = 0;

  __CPROVER_ASYNC_2: {
    g2_io_sleeping = 1u;
    seq_fence();
    if (g2_inbox_count == 0) {
      g2_io_slept_forever = 1;
    } else {
      g2_io_sleeping = 0u;
    }
  }
  {
    affinity_push_and_wake_io();
  }
  assert(!(g2_io_slept_forever == 1 && g2_woke_io == 0 && g2_io_sleeping == 1u));

  /* 4. Verify `%timer-first-due-c` soundness & completeness on 4 shards */
  int d0 = nondet_int(), d1 = nondet_int(), d2 = nondet_int(), d3 = nondet_int();
  int now = nondet_int();
  __CPROVER_assume(now >= 1 && now <= 100);
  __CPROVER_assume(d0 >= 0 && d0 <= 3000 && d1 >= 0 && d1 <= 3000 &&
                   d2 >= 0 && d2 <= 3000 && d3 >= 0 && d3 <= 3000);
  int dls[4] = { d0, d1, d2, d3 };
  int start = timer_first_due_4(d0, d1, d2, d3, now);
  if (start == -1) {
    for (int i = 0; i < 4; i++) {
      assert(!(dls[i] > 0 && dls[i] <= now));
    }
  } else {
    assert(start >= 0 && start < 4);
    assert(dls[start] > 0 && dls[start] <= now);
    for (int i = 0; i < start; i++) {
      assert(!(dls[i] > 0 && dls[i] <= now));
    }
  }

  /* 5. Verify `%timer-earliest-wait-us` `[25, max_us]` / `0` bounds */
  int max_us = 2000;
  int w = timer_earliest_wait_4(d0, d1, d2, d3, now, max_us);
  assert(w >= 0 && w <= max_us);
  if (start >= 0) {
    assert(w == 0);
  } else if (d0 == 0 && d1 == 0 && d2 == 0 && d3 == 0) {
    assert(w == max_us);
  } else {
    assert(w >= 25 && w <= max_us);
  }

  return 0;
}
