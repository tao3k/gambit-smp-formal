/*
 * CBMC Weak-Memory PSO (--mm pso) Harness for Zero-GC Off-Heap kqueue/epoll
 * Enclave Poller Reactor (`lib/_zero_gc/poller.inc`).
 *
 * Models 3 concurrent threads under PSO weak memory across 3 adversarial scenarios:
 *   - Scenario 0 (Enclave Poll vs Concurrent Close & Double-Close):
 *     Thread 0 pins custody (OPEN, 0->1), executes kevent/epoll_wait, writes
 *     ready event into out_buf, and unpins custody (1->0).
 *     Thread 1 attempts close! concurrently (must fail while inflight > 0, and
 *     succeed at most once when inflight == 0); Thread 2 also attempts close!
 *     (verifying exactly-once close and zero OS-FD UAF).
 *   - Scenario 1 (Outer Non-Enclave Blocking Poll vs Concurrent Major GC & Close):
 *     Thread 0 acquires custody pin, pins both poller & out_buf still_refcnt,
 *     parks in blocking_ffi, runs kevent, writes out_buf, unpins custody BEFORE
 *     leaving blocking_ffi and releasing still_refcnt pins.
 *     Thread 1 attempts close!; Thread 2 (Concurrent Major GC) attempts to
 *     reclaim poller/out_buf if parked with still_refcnt == 0.
 *   - Scenario 2 (Cross-Thread Wake Publication vs Reactor Poll):
 *     Thread 1 writes shared payload data, release-fences, sets wake_pending
 *     and triggers EVFILT_USER/eventfd under custody pin.
 *     Thread 0 observes wake_pending (acquire) and asserts payload visibility.
 *
 * 7 Negative Mutants (all MUST fail under `--mm pso`, rc=10):
 *   - MUTANT_CLOSE_WHILE_INFLIGHT
 *   - MUTANT_DOUBLE_CLOSE_OS_FD
 *   - MUTANT_SKIP_STILL_PIN_POLLER
 *   - MUTANT_SKIP_STILL_PIN_OUTBUF
 *   - MUTANT_UNPIN_STILL_BEFORE_CUSTODY_UNPIN
 *   - MUTANT_UNPIN_BEFORE_KEVENT_DONE
 *   - MUTANT_DROP_WAKE_RELEASE_FENCE
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

static inline void fence_release(void) { __CPROVER_fence("WWfence", "RWfence"); }
static inline void fence_acquire(void) { __CPROVER_fence("RRfence", "RWfence"); }
static inline void fence_seqcst(void)  { __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence"); }

static inline uint64_t pack_custody(uint32_t st, uint32_t inf) {
  return (((uint64_t)st) << 32) | (uint64_t)inf;
}
static inline uint32_t custody_st(uint64_t w)  { return (uint32_t)(w >> 32); }
static inline uint32_t custody_inf(uint64_t w) { return (uint32_t)(w & 0xFFFFFFFFu); }

/* State 0 = OPEN, 2 = CLOSED */
volatile uint64_t g_custody = 0ULL;
volatile uint32_t g_os_fd_open = 1u;
volatile uint32_t g_close_count = 0u;

volatile uint32_t g_poller_still_rc = 1u;
volatile uint32_t g_outbuf_still_rc = 1u;
volatile uint32_t g_poller_freed = 0u;
volatile uint32_t g_outbuf_freed = 0u;
volatile uint32_t g_outer_parked = 0u;

volatile uint32_t g_out_tag = 0u;
volatile uint32_t g_shared_payload = 0u;
volatile uint32_t g_wake_signal = 0u;

volatile uint32_t g_scenario = 0u;

static int try_pin(void) {
  int ok = 0;
  __CPROVER_atomic_begin();
  uint64_t w = g_custody;
  if (custody_st(w) == 0u) {
    g_custody = pack_custody(0u, custody_inf(w) + 1u);
    ok = 1;
  }
  __CPROVER_atomic_end();
  if (ok)
    fence_acquire();
  return ok;
}

static void unpin(void) {
  assert(g_poller_freed == 0u);
  fence_release();
  __CPROVER_atomic_begin();
  uint64_t w = g_custody;
  assert(custody_inf(w) > 0u);
  g_custody = pack_custody(custody_st(w), custody_inf(w) - 1u);
  __CPROVER_atomic_end();
}

static int try_close(void) {
  int won = 0;
  fence_seqcst();
  __CPROVER_atomic_begin();
  uint64_t w = g_custody;
#ifdef MUTANT_CLOSE_WHILE_INFLIGHT
  if (custody_st(w) == 0u) {
    g_custody = pack_custody(2u, custody_inf(w));
    won = 1;
  }
#elif defined(MUTANT_DOUBLE_CLOSE_OS_FD)
  if (custody_inf(w) == 0u) {
    g_custody = pack_custody(2u, 0u);
    won = 1;
  }
#else
  if (custody_st(w) == 0u && custody_inf(w) == 0u) {
    g_custody = pack_custody(2u, 0u);
    won = 1;
  }
#endif
  __CPROVER_atomic_end();
  if (won) {
    g_os_fd_open = 0u;
    __CPROVER_atomic_begin();
    g_close_count = g_close_count + 1u;
    __CPROVER_atomic_end();
    assert(g_close_count <= 1u);
  }
  return won;
}

static void still_inc(volatile uint32_t *rc) {
  __CPROVER_atomic_begin();
  *rc = *rc + 1u;
  __CPROVER_atomic_end();
}

static void still_dec(volatile uint32_t *rc) {
  __CPROVER_atomic_begin();
  *rc = *rc - 1u;
  __CPROVER_atomic_end();
}

static void thread0_reactor(void) {
  if (g_scenario == 0u) {
    if (!try_pin())
      return;
#ifdef MUTANT_UNPIN_BEFORE_KEVENT_DONE
    unpin();
#endif
    assert(g_os_fd_open == 1u);
    g_out_tag = 42u;
#ifndef MUTANT_UNPIN_BEFORE_KEVENT_DONE
    unpin();
#endif
  } else if (g_scenario == 1u) {
    if (!try_pin())
      return;
#ifndef MUTANT_SKIP_STILL_PIN_POLLER
    still_inc(&g_poller_still_rc);
#endif
#ifndef MUTANT_SKIP_STILL_PIN_OUTBUF
    still_inc(&g_outbuf_still_rc);
#endif
    fence_seqcst();
    g_outer_parked = 1u;

    /* Simulated kevent + output write while parked in blocking_ffi */
    assert(g_os_fd_open == 1u);
    assert(g_poller_freed == 0u);
    assert(g_outbuf_freed == 0u);
    g_out_tag = 77u;

#ifdef MUTANT_UNPIN_STILL_BEFORE_CUSTODY_UNPIN
    g_outer_parked = 0u;
    still_dec(&g_outbuf_still_rc);
    still_dec(&g_poller_still_rc);
    /* GC may reclaim poller before unpin() touches g_custody */
    g_outer_parked = 1u;
    unpin();
    g_outer_parked = 0u;
#else
    unpin();
    fence_seqcst();
    g_outer_parked = 0u;
#ifndef MUTANT_SKIP_STILL_PIN_OUTBUF
    still_dec(&g_outbuf_still_rc);
#endif
#ifndef MUTANT_SKIP_STILL_PIN_POLLER
    still_dec(&g_poller_still_rc);
#endif
#endif
  } else {
    /* Scenario 2: observe wake signal and verify payload visibility */
    if (!try_pin())
      return;
    uint32_t sig = g_wake_signal;
    fence_acquire();
    if (sig == 1u) {
      assert(g_shared_payload == 0xCAFEu);
    }
    assert(g_os_fd_open == 1u);
    unpin();
  }
}

static void thread1_closer_or_waker(void) {
  if (g_scenario == 0u || g_scenario == 1u) {
    (void)try_close();
  } else {
    if (!try_pin())
      return;
    g_shared_payload = 0xCAFEu;
#ifndef MUTANT_DROP_WAKE_RELEASE_FENCE
    fence_release();
#endif
    g_wake_signal = 1u;
    assert(g_os_fd_open == 1u);
    unpin();
  }
}

static void thread2_gc_or_closer2(void) {
  if (g_scenario == 0u) {
    (void)try_close();
  } else if (g_scenario == 1u) {
    /* Simulated Concurrent Major GC: if outer thread parked and dropped refcnt to 1
     * (caller lost Scheme root during GC), only our still_inc protects it! */
    if (g_outer_parked == 1u) {
      if (g_poller_still_rc <= 1u)
        g_poller_freed = 1u;
      if (g_outbuf_still_rc <= 1u)
        g_outbuf_freed = 1u;
    }
  } else {
    (void)try_close();
  }
}

int main(void) {
  int sc = nondet_int();
  if (sc == 0)
    g_scenario = 0u;
  else if (sc == 1)
    g_scenario = 1u;
  else
    g_scenario = 2u;

  __CPROVER_ASYNC_1: thread0_reactor();
  __CPROVER_ASYNC_2: thread1_closer_or_waker();
  thread2_gc_or_closer2();

  assert(g_close_count <= 1u);
  return 0;
}
