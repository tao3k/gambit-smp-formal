/*
 * CBMC Weak-Memory PSO (--mm pso) Harness for Vectored Zero-Copy Multi-Slot
 * Scatter-Gather Slab <-> OS FD I/O (`lib/_zero_gc/slab-fd-iov.inc`).
 *
 * Models 3 concurrent threads under PSO weak memory across 3 adversarial scenarios:
 *   - Scenario 0 (Partial-Pin Rollback + Mid-Pin Peer Drop):
 *     Thread 0 pins slot 0 (rc 1->2), Thread 1 concurrently drops slot 0
 *     (rc 2->1), then entry 1 fails stale-gen check -> Thread 0 rolls back slot 0
 *     (rc 1->0, gen 1->2, clear payload_len, free=1). Verifies zero pin leaks.
 *   - Scenario 1 (Duplicate-Handle Aliasing [0, 0] + Blocking FFI + Concurrent GC):
 *     Thread 0 pins slot 0 TWICE (rc 1->2->3), pins still_refcnt (1->2), enters
 *     blocking_ffi, writes payload, release-publishes payload_len strictly BEFORE
 *     unpinning BOTH pins, leaves blocking_ffi, unpins still_refcnt.
 *     Thread 1 concurrently drops slot 0 mid-syscall (3->2) so Thread 0's second
 *     unpin performs the exact 1->0 reclaim.
 *     Thread 2 (Concurrent Major GC) attempts to sweep slab if parked with still==0.
 *   - Scenario 2 (Distinct 2-Slot Partial readv [0, 1] Payload Publication):
 *     Thread 0 pins slot 0 and slot 1, receives partial bytes spanning slot 0
 *     (full=32) and slot 1 (partial=8, or untouched=0), release-publishes
 *     payload_len strictly before unpinning. Thread 1 acquires payload_len1 and
 *     verifies payload visibility (and untouched preservation).
 *
 * 7 Negative Mutants (all MUST fail under `--mm pso`, rc=10):
 *   - MUTANT_SKIP_PARTIAL_PIN_ROLLBACK
 *   - MUTANT_DEDUP_UNPIN_ALIAS
 *   - MUTANT_SKIP_STILL_PIN_IOV
 *   - MUTANT_UNPIN_STILL_BEFORE_SLOT_UNPIN
 *   - MUTANT_DROP_SLOT1_PAYLOAD_LEN_RELEASE
 *   - MUTANT_UNPIN_BEFORE_PAYLOAD_LEN_PUB
 *   - MUTANT_OVERWRITE_UNTOUCHED_SLOT1_LEN
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_assume(int);
extern int nondet_int(void);

static inline void fence_release(void) { __CPROVER_fence("WWfence", "RWfence"); }
static inline void fence_acquire(void) { __CPROVER_fence("RRfence", "RWfence"); }
static inline void fence_seqcst(void)  { __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence"); }

static inline uint32_t pack_st(uint32_t gen, uint32_t rc) {
  return (gen << 16) | (rc & 0xFFFFu);
}
static inline uint32_t st_gen(uint32_t st) { return st >> 16; }
static inline uint32_t st_rc(uint32_t st)  { return st & 0xFFFFu; }

volatile uint32_t g_state0 = (1u << 16) | 1u;
volatile uint32_t g_free0 = 0u;
volatile uint32_t g_payload0 = 0u;
volatile uint32_t g_len0 = 0u;

volatile uint32_t g_state1 = (1u << 16) | 1u;
volatile uint32_t g_free1 = 0u;
volatile uint32_t g_payload1 = 0u;
volatile uint32_t g_len1 = 77u;

volatile uint32_t g_still_refcnt = 1u;
volatile uint32_t g_io_parked_ffi = 0u;
volatile uint32_t g_slab_freed = 0u;

volatile uint32_t g_scenario = 0u;
volatile uint32_t g_partial_stops_in_slot0 = 0u;
volatile uint32_t g_t0_done = 0u;
volatile uint32_t g_t1_done = 0u;
volatile uint32_t g_t2_done = 0u;

static int atomic_pin(volatile uint32_t *st_ptr, uint32_t exp_gen) {
  int ok = 0;
  __CPROVER_atomic_begin();
  uint32_t st = *st_ptr;
  uint32_t g = st_gen(st);
  uint32_t rc = st_rc(st);
  if (g == exp_gen && rc > 0u) {
    *st_ptr = pack_st(g, rc + 1u);
    ok = 1;
  }
  __CPROVER_atomic_end();
  return ok;
}

static void atomic_unpin(volatile uint32_t *st_ptr,
                         volatile uint32_t *free_ptr,
                         volatile uint32_t *len_ptr,
                         uint32_t exp_gen) {
  int reclaimed = 0;
  fence_seqcst();
  __CPROVER_atomic_begin();
  uint32_t st = *st_ptr;
  uint32_t g = st_gen(st);
  uint32_t rc = st_rc(st);
  if (g == exp_gen && rc > 0u) {
    if (rc > 1u) {
      *st_ptr = pack_st(g, rc - 1u);
    } else {
      *st_ptr = pack_st(g + 1u, 0u);
      reclaimed = 1;
    }
  }
  __CPROVER_atomic_end();
  if (reclaimed) {
    *len_ptr = 0u;
    fence_release();
    *free_ptr = 1u;
  }
}

static void atomic_still_inc(void) {
  __CPROVER_atomic_begin();
  g_still_refcnt = g_still_refcnt + 1u;
  __CPROVER_atomic_end();
}

static void atomic_still_dec(void) {
  __CPROVER_atomic_begin();
  g_still_refcnt = g_still_refcnt - 1u;
  __CPROVER_atomic_end();
}

static void thread0_io_worker(void) {
  if (g_scenario == 0u) {
    /* Scenario 0: Entry 0 pins slot 0, entry 1 has stale gen=99 -> rollback! */
    int p0 = atomic_pin(&g_state0, 1u);
    if (!p0) return;
    int p1 = atomic_pin(&g_state1, 99u); /* always fails */
    assert(p1 == 0);
#ifndef MUTANT_SKIP_PARTIAL_PIN_ROLLBACK
    atomic_unpin(&g_state0, &g_free0, &g_len0, 1u);
#endif
    return;
  }

  if (g_scenario == 1u) {
    /* Scenario 1: Aliased [0, 0] blocking readv + concurrent GC + mid-syscall peer drop */
    int p0 = atomic_pin(&g_state0, 1u);
    if (!p0) return;
    int p1 = atomic_pin(&g_state0, 1u);
    if (!p1) {
      atomic_unpin(&g_state0, &g_free0, &g_len0, 1u);
      return;
    }

#ifndef MUTANT_SKIP_STILL_PIN_IOV
    atomic_still_inc();
#endif
    fence_seqcst();
    g_io_parked_ffi = 1u;

    /* Kernel writes directly into pinned off-heap slot 0 */
    assert(g_slab_freed == 0u);
    assert(g_free0 == 0u);
    g_payload0 = 0xCAFEu;

#ifdef MUTANT_UNPIN_BEFORE_PAYLOAD_LEN_PUB
    atomic_unpin(&g_state0, &g_free0, &g_len0, 1u);
    atomic_unpin(&g_state0, &g_free0, &g_len0, 1u);
    /* Slot may already be freed by peer+unpin before publishing payload_len! */
    assert(g_free0 == 0u);
    fence_release();
    g_len0 = 64u;
#else
    fence_release();
    g_len0 = 64u;

#ifdef MUTANT_UNPIN_STILL_BEFORE_SLOT_UNPIN
    g_io_parked_ffi = 0u;
    atomic_still_dec();
    /* Re-park window hazard: unpinned still before unpinning slot! */
    assert(g_still_refcnt >= 2u);
#endif

    atomic_unpin(&g_state0, &g_free0, &g_len0, 1u);
#ifndef MUTANT_DEDUP_UNPIN_ALIAS
    atomic_unpin(&g_state0, &g_free0, &g_len0, 1u);
#endif
#endif

#ifndef MUTANT_UNPIN_STILL_BEFORE_SLOT_UNPIN
    fence_seqcst();
    g_io_parked_ffi = 0u;
    fence_seqcst();
#ifndef MUTANT_SKIP_STILL_PIN_IOV
    atomic_still_dec();
#endif
#endif
    return;
  }

  /* Scenario 2: Distinct [0, 1] partial readv payload_len release distribution */
  int p0 = atomic_pin(&g_state0, 1u);
  if (!p0) return;
  int p1 = atomic_pin(&g_state1, 1u);
  if (!p1) {
    atomic_unpin(&g_state0, &g_free0, &g_len0, 1u);
    return;
  }

  g_payload0 = 0xA111u;
  fence_release();
  g_len0 = 32u;

  if (g_partial_stops_in_slot0) {
    /* Kernel only filled slot 0 (total_n == 32); slot 1 MUST keep len1 == 77! */
#ifdef MUTANT_OVERWRITE_UNTOUCHED_SLOT1_LEN
    g_len1 = 0u;
#endif
  } else {
    /* Kernel wrote 8 bytes into slot 1 */
    g_payload1 = 0xB222u;
#ifndef MUTANT_DROP_SLOT1_PAYLOAD_LEN_RELEASE
    fence_release();
#endif
    g_len1 = 8u;
  }

  atomic_unpin(&g_state0, &g_free0, &g_len0, 1u);
  atomic_unpin(&g_state1, &g_free1, &g_len1, 1u);
}

static void thread1_peer(void) {
  if (g_scenario == 0u || g_scenario == 1u) {
    /* Peer drops its external handle to slot 0 concurrently */
    atomic_unpin(&g_state0, &g_free0, &g_len0, 1u);
    return;
  }

  /* Scenario 2: Peer observes slot 1 payload_len and verifies payload visibility */
  uint32_t l1 = g_len1;
  fence_acquire();
  if (l1 == 8u) {
    uint32_t p1 = g_payload1;
    assert(p1 == 0xB222u);
  }
}

static void thread2_gc(void) {
  if (g_scenario != 1u) return;
  uint32_t parked = g_io_parked_ffi;
  fence_acquire();
  if (parked == 1u) {
    __CPROVER_atomic_begin();
    if (g_io_parked_ffi == 1u && g_still_refcnt <= 1u) {
      g_slab_freed = 1u;
    }
    __CPROVER_atomic_end();
  }
}

static void thread0_entry(void) {
  thread0_io_worker();
  fence_seqcst();
  g_t0_done = 1u;
}

static void thread1_entry(void) {
  thread1_peer();
  fence_seqcst();
  g_t1_done = 1u;
}

static void thread2_entry(void) {
  thread2_gc();
  fence_seqcst();
  g_t2_done = 1u;
}

int main(void) {
  int sc = nondet_int();
  if (sc == 0) {
    g_scenario = 0u;
  } else if (sc == 1) {
    g_scenario = 1u;
  } else {
    g_scenario = 2u;
    g_partial_stops_in_slot0 = nondet_int() ? 1u : 0u;
  }

  __CPROVER_ASYNC_0: thread0_entry();
  __CPROVER_ASYNC_1: thread1_entry();
  __CPROVER_ASYNC_2: thread2_entry();

  __CPROVER_assume(g_t0_done == 1u && g_t1_done == 1u && g_t2_done == 1u);
  fence_seqcst();

  /* Quiescent post-execution conservation assertions */
  if (g_scenario == 0u) {
    /* Both Thread 0 rollback and Thread 1 release completed: slot 0 MUST be reclaimed! */
    assert(st_rc(g_state0) == 0u);
    assert(g_free0 == 1u);
    assert(st_gen(g_state0) == 2u);
  } else if (g_scenario == 1u) {
    assert(g_slab_freed == 0u);
    assert(g_still_refcnt == 1u);
    /* Aliased [0, 0] double-pin + double-unpin + peer release -> exact reclaim! */
    assert(st_rc(g_state0) == 0u);
    assert(g_free0 == 1u);
  } else {
    assert(st_rc(g_state0) == 1u);
    assert(st_rc(g_state1) == 1u);
    if (g_partial_stops_in_slot0) {
      /* Untouched slot 1 payload_len MUST NOT have been clobbered! */
      assert(g_len1 == 77u);
    }
  }
  return 0;
}
