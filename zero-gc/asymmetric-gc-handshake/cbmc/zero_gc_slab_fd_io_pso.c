/*
 * CBMC Weak-Memory PSO (--mm pso) Harness for Zero-Copy Off-Heap Slab <-> OS FD
 * Direct I/O (`lib/_zero_gc/slab-fd-io.inc`).
 *
 * Models 3 concurrent threads under PSO weak memory:
 *   - Thread 0 (I/O Worker): validates handle `(gen, idx)`, atomically retains
 *     slot (`CAS` refcnt 1->2), pins `still_refcnt` (`1 -> 2`), enters
 *     `blocking_ffi`, writes kernel payload bytes (`0xCAFE`), release-publishes
 *     `payload_len = 64`, drops internal slot pin (handling `1 -> 0` gen bump
 *     before freelist push if Thread 1 dropped the external handle mid-syscall),
 *     leaves `blocking_ffi`, and unpins `still_refcnt`.
 *   - Thread 1 (Concurrent User / Re-allocator): concurrently releases the
 *     external handle (and if freed, immediately re-allocates and overwrites
 *     `payload = 0xDEAD`), OR reads `payload_len` (acquire) and verifies it
 *     observes the published kernel payload `0xCAFE` (never `0` or torn data).
 *   - Thread 2 (Concurrent Major GC): if `io_parked_ffi == 1` and
 *     `still_refcnt == 0`, sweeps the backing `___STILL` slab (`slab_freed = 1`).
 *
 * 7 Negative Mutants (all MUST fail under `--mm pso`, rc=10):
 *   - MUTANT_SKIP_SLOT_RETAIN
 *   - MUTANT_SKIP_STILL_PIN
 *   - MUTANT_UNPIN_STILL_BEFORE_RELEASE
 *   - MUTANT_DROP_PAYLOAD_LEN_RELEASE
 *   - MUTANT_DROP_UNWIND_CLEAR_RELEASE
 *   - MUTANT_PUSH_BEFORE_GEN_BUMP_ON_UNWIND
 *   - MUTANT_SKIP_STALE_GEN_CHECK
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

static inline uint32_t pack_state(uint32_t gen, uint32_t rc) {
  return (gen << 16) | (rc & 0xFFFFu);
}
static inline uint32_t state_gen(uint32_t st) { return st >> 16; }
static inline uint32_t state_rc(uint32_t st)  { return st & 0xFFFFu; }

/* Shared off-heap slab slot & still-object state */
volatile uint32_t g_slot_state = (1u << 16) | 1u; /* gen=1, rc=1 */
volatile uint32_t g_slot_free = 0u;
volatile uint32_t g_payload = 0u;
volatile uint32_t g_payload_len = 0u;
volatile uint32_t g_still_refcnt = 1u;  /* 1 implicit root while unparked */
volatile uint32_t g_io_parked_ffi = 0u;
volatile uint32_t g_slab_freed = 0u;
volatile uint32_t g_peer_release_mode = 0u;

static int atomic_retain_slot(uint32_t expected_gen) {
  int ok = 0;
  __CPROVER_atomic_begin();
  uint32_t st = g_slot_state;
  uint32_t g = state_gen(st);
  uint32_t rc = state_rc(st);
#ifdef MUTANT_SKIP_STALE_GEN_CHECK
  if (rc > 0u) {
    g_slot_state = pack_state(g, rc + 1u);
    ok = 1;
  }
#else
  if (g == expected_gen && rc > 0u) {
    g_slot_state = pack_state(g, rc + 1u);
    ok = 1;
  }
#endif
  __CPROVER_atomic_end();
  return ok;
}

static void atomic_release_slot(uint32_t expected_gen, int is_unwind) {
  int reclaimed = 0;
  /* Models ___AW_CAS full memory barrier on slot state transition */
  fence_seqcst();
  __CPROVER_atomic_begin();
  uint32_t st = g_slot_state;
  uint32_t g = state_gen(st);
  uint32_t rc = state_rc(st);
  if (g == expected_gen && rc > 0u) {
    if (rc > 1u) {
      g_slot_state = pack_state(g, rc - 1u);
    } else {
#ifdef MUTANT_PUSH_BEFORE_GEN_BUMP_ON_UNWIND
      if (is_unwind) {
        g_slot_state = pack_state(g, 0u);
        reclaimed = 1;
      } else {
        g_slot_state = pack_state(g + 1u, 0u);
        reclaimed = 1;
      }
#else
      (void)is_unwind;
      g_slot_state = pack_state(g + 1u, 0u);
      reclaimed = 1;
#endif
    }
  }
  __CPROVER_atomic_end();

  if (reclaimed) {
    g_payload_len = 0u;
#ifdef MUTANT_DROP_UNWIND_CLEAR_RELEASE
    if (!is_unwind) {
      fence_release();
    }
#else
    fence_release();
#endif
    g_slot_free = 1u;
#ifdef MUTANT_PUSH_BEFORE_GEN_BUMP_ON_UNWIND
    if (is_unwind) {
      /* Bug: gen bumped strictly AFTER slot became visible as free */
      __CPROVER_atomic_begin();
      g_slot_state = pack_state(expected_gen + 1u, 0u);
      __CPROVER_atomic_end();
    }
#endif
  }
}

static void thread0_io_worker(void) {
  uint32_t hgen = 1u;
  int pinned_slot = 0;

#ifdef MUTANT_SKIP_SLOT_RETAIN
  pinned_slot = 1;
#else
  pinned_slot = atomic_retain_slot(hgen);
#endif
  if (!pinned_slot) {
    return;
  }

#ifdef MUTANT_SKIP_STILL_PIN
  /* Bug: enters blocking_ffi dropping implicit root without explicit still pin */
  __CPROVER_atomic_begin();
  g_still_refcnt -= 1u;
  g_io_parked_ffi = 1u;
  __CPROVER_atomic_end();
#else
  /* Pin still object (+1), then park in blocking_ffi (implicit root -1 => net >= 1) */
  __CPROVER_atomic_begin();
  g_still_refcnt += 1u;
  __CPROVER_atomic_end();
  __CPROVER_atomic_begin();
  g_still_refcnt -= 1u;
  g_io_parked_ffi = 1u;
  __CPROVER_atomic_end();
#endif

  /* Kernel DMA / syscall writes payload directly into off-heap slab buffer */
  assert(g_slab_freed == 0u);
  assert(g_slot_free == 0u);
  assert(state_gen(g_slot_state) == hgen);
  g_payload = 0xCAFEu;

#ifdef MUTANT_DROP_PAYLOAD_LEN_RELEASE
  g_payload_len = 64u;
#else
  fence_release();
  g_payload_len = 64u;
#endif

#ifdef MUTANT_UNPIN_STILL_BEFORE_RELEASE
  /* Bug: unpins still object BEFORE dropping internal slot pin while still parked */
  __CPROVER_atomic_begin();
  g_still_refcnt -= 1u;
  __CPROVER_atomic_end();
  assert(g_slab_freed == 0u);
  atomic_release_slot(hgen, 1);
  __CPROVER_atomic_begin();
  g_io_parked_ffi = 0u;
  g_still_refcnt += 1u;
  __CPROVER_atomic_end();
#else
  /* Strict unwind: drop internal slot pin -> leave blocking_ffi -> unpin still */
  assert(g_slab_freed == 0u);
  atomic_release_slot(hgen, 1);

  fence_seqcst();
  __CPROVER_atomic_begin();
  g_io_parked_ffi = 0u;
  g_still_refcnt += 1u; /* implicit root restored on unpark */
  __CPROVER_atomic_end();

  __CPROVER_atomic_begin();
  g_still_refcnt -= 1u; /* drop explicit still pin */
  __CPROVER_atomic_end();
#endif
}

static void thread1_peer_and_reader(void) {
  if (g_peer_release_mode) {
    /* Concurrently drop external handle and immediately recycle + clobber if freed */
    atomic_release_slot(1u, 0);
    if (g_slot_free == 1u) {
      fence_acquire();
      __CPROVER_atomic_begin();
      uint32_t st = g_slot_state;
      uint32_t g = state_gen(st);
      if (state_rc(st) == 0u) {
        g_slot_free = 0u;
        g_slot_state = pack_state(g, 1u);
      }
      __CPROVER_atomic_end();
      /* Under MUTANT_PUSH_BEFORE_GEN_BUMP_ON_UNWIND, recycled slot still has stale gen=1! */
      assert(state_gen(g_slot_state) != 1u);
      /* Under MUTANT_DROP_UNWIND_CLEAR_RELEASE, recycled slot leaks stale payload_len=64! */
      assert(g_payload_len == 0u);
      g_payload = 0xDEADu;
    }
  } else {
    /* Concurrent reader observing payload_len published by kernel fd-read! */
    uint32_t len = g_payload_len;
    fence_acquire();
    if (len == 64u) {
      assert(g_payload == 0xCAFEu);
    }
  }
}

static void thread2_concurrent_gc(void) {
  __CPROVER_atomic_begin();
  if (g_io_parked_ffi == 1u && g_still_refcnt == 0u) {
    g_slab_freed = 1u;
  }
  __CPROVER_atomic_end();
}

int main(void) {
  g_peer_release_mode = (nondet_int() != 0) ? 1u : 0u;

  /* Under MUTANT_SKIP_STALE_GEN_CHECK, pre-recycle slot to gen=2 while handle stays gen=1 */
#ifdef MUTANT_SKIP_STALE_GEN_CHECK
  g_slot_state = pack_state(2u, 1u);
  g_peer_release_mode = 0u;
#endif

__CPROVER_ASYNC_0:
  thread0_io_worker();
__CPROVER_ASYNC_1:
  thread1_peer_and_reader();
__CPROVER_ASYNC_2:
  thread2_concurrent_gc();

  return 0;
}
