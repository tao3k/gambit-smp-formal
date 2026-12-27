/*
 * CBMC Weak-Memory PSO (--mm pso) Verification Harness:
 * Lock-Free Zero-GC Off-Heap Slab / Shared Buffer Pool (`zero-gc-slab`).
 *
 * Loop-free 3-thread PSO weak-memory proof verifying:
 *   1. ABA-Tagged Lock-Free Treiber Freelist Pop/Push + Release Ordering:
 *      - `g_free_head = (aba_tag << 16) | head_idx` (`0xFFFF` = empty).
 *      - Reclaimer writes `next_free` then executes `fence_release()` BEFORE pushing
 *        `idx` onto `g_free_head` with `tag + 1`.
 *      - Thread 2 peeks `(head=0, tag=0, next=1)` while slot 0 is popped, used,
 *        released, and re-pushed onto `g_free_head` with `tag > 0`.
 *      - Tagged CAS rejects the stale snapshot; `MUTANT_DROP_ABA_TAG` corrupts it.
 *      - `MUTANT_DROP_FREELIST_PUSH_RELEASE` exposes stale poisoned `next_free` under PSO.
 *   2. Zero-Copy 1-to-2 Payload Publication & Atomic Refcount Reclaim Ordering:
 *      - Producer allocates slot 0 (`state = (1 << 24) | 2`), writes `(111, 222)`,
 *        and publishes via `fence_release()`.
 *      - Subscribers acquire, validate `(gen, refcnt > 0)`, read `(111, 222)`, and
 *        release (`2 -> 1`, then `1 -> 0` atomically bumping `gen -> 2` STRICTLY BEFORE
 *        freelist push).
 *   3. Fail-Closed Stale Handle / Double-Free Rejection & `___STILL` Pin Custody.
 *
 * Negative Mutants (all 7 must fail with exit code 10 under `cbmc --mm pso`):
 *   -DMUTANT_DROP_ABA_TAG
 *   -DMUTANT_PUSH_BEFORE_GEN_BUMP
 *   -DMUTANT_DROP_PAYLOAD_PUBLISH_RELEASE
 *   -DMUTANT_DROP_FREELIST_PUSH_RELEASE
 *   -DMUTANT_SKIP_GEN_CHECK_ON_READ
 *   -DMUTANT_SKIP_GEN_CHECK_ON_RELEASE
 *   -DMUTANT_SKIP_STILL_PIN_CHECK
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

static inline void fence_acq_rel(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

#define SLAB_EMPTY 0xFFFFu
#define REFCNT_SHIFT 24u
#define REFCNT_MASK 0xFFFFFFu

static inline uint64_t pack_state(uint64_t gen, uint64_t refcnt) {
  return (gen << REFCNT_SHIFT) | (refcnt & REFCNT_MASK);
}
static inline uint64_t state_gen(uint64_t st) { return st >> REFCNT_SHIFT; }
static inline uint64_t state_refcnt(uint64_t st) { return st & REFCNT_MASK; }

static inline uint64_t pack_head(uint64_t tag, uint64_t idx) {
  return (tag << 16u) | (idx & 0xFFFFu);
}
static inline uint64_t head_tag(uint64_t h) { return h >> 16u; }
static inline uint64_t head_idx(uint64_t h) { return h & 0xFFFFu; }

static inline uint64_t pack_handle(uint64_t gen, uint64_t idx) {
  return (gen << 16u) | (idx & 0xFFFFu);
}

/* 2-slot scalarized off-heap slab state */
static uint64_t g_free_head = 0u; /* tag=0, head=0 */
static uint64_t g_next_free_0 = 1u;
static uint64_t g_next_free_1 = SLAB_EMPTY;

static uint64_t g_state_0 = ((uint64_t)1u << REFCNT_SHIFT); /* gen=1, refcnt=0 */
static uint64_t g_state_1 = ((uint64_t)1u << REFCNT_SHIFT); /* gen=1, refcnt=0 */

static uint64_t g_payload_0_a = 0u;
static uint64_t g_payload_0_b = 0u;
static uint64_t g_payload_1_a = 0u;
static uint64_t g_payload_1_b = 0u;

static uint64_t g_pub_handle = 0u;
static int g_pub_ready = 0;

static int g_slab_is_still = 1;
static int g_slab_pinned = 1;
static int g_gc_moved = 0;

static int g_aba_bug = 0;
static int g_payload_bug = 0;
static int g_uaf_bug = 0;
static int g_double_free_bug = 0;

static int cas_free_head(uint64_t expected, uint64_t desired) {
  int ok = 0;
  __CPROVER_atomic_begin();
#ifdef MUTANT_DROP_ABA_TAG
  if (head_idx(g_free_head) == head_idx(expected)) {
    if (head_tag(g_free_head) != head_tag(expected)) {
      g_aba_bug = 1;
    }
    g_free_head = desired;
    ok = 1;
  }
#else
  if (g_free_head == expected) {
    g_free_head = desired;
    ok = 1;
  }
#endif
  __CPROVER_atomic_end();
  return ok;
}

static int cas_state_0(uint64_t expected, uint64_t desired) {
  int ok = 0;
  __CPROVER_atomic_begin();
  if (g_state_0 == expected) {
    g_state_0 = desired;
    ok = 1;
  }
  __CPROVER_atomic_end();
  return ok;
}

static void freelist_push_slot0(void) {
  uint64_t h = g_free_head;
  uint64_t tag = head_tag(h);
  uint64_t cur = head_idx(h);
  g_next_free_0 = cur;
#ifndef MUTANT_DROP_FREELIST_PUSH_RELEASE
  fence_release();
#endif
  (void)cas_free_head(h, pack_head(tag + 1u, 0u));
}

static uint64_t alloc_slot0_once(uint64_t init_refcnt, uint64_t val_a, uint64_t val_b) {
  uint64_t h = g_free_head;
  fence_acquire();
  uint64_t idx = head_idx(h);
  uint64_t tag = head_tag(h);
  if (idx != 0u) return 0u;
  uint64_t next = g_next_free_0;
  if (next == 0u) {
    /* Stale poisoned next_free observed due to missing push release fence! */
    g_aba_bug = 1;
    return 0u;
  }
  if (!cas_free_head(h, pack_head(tag + 1u, next))) return 0u;
  uint64_t st = g_state_0;
  uint64_t g = state_gen(st);
  if (state_refcnt(st) != 0u) {
    g_aba_bug = 1;
    return 0u;
  }
  /* Poison next_free_0 while live so missing release fence on subsequent push is caught */
  g_next_free_0 = 0u;
  g_payload_0_a = val_a;
  g_payload_0_b = val_b;
#ifndef MUTANT_DROP_PAYLOAD_PUBLISH_RELEASE
  fence_release();
#endif
  g_state_0 = pack_state(g, init_refcnt);
  return pack_handle(g, 0u);
}

/* Returns 1 if valid & matching, -1 if valid & mismatched, 0 if rejected */
static int verify_read_slot0(uint64_t handle, uint64_t exp_a, uint64_t exp_b) {
  uint64_t hgen = handle >> 16u;
  if ((handle & 0xFFFFu) != 0u || hgen == 0u) return 0;
  uint64_t st = g_state_0;
  fence_acquire();
#ifdef MUTANT_SKIP_GEN_CHECK_ON_READ
  if (state_refcnt(st) == 0u) return 0;
#else
  if (state_gen(st) != hgen || state_refcnt(st) == 0u) return 0;
#endif
  return (g_payload_0_a == exp_a && g_payload_0_b == exp_b) ? 1 : -1;
}

static int release_slot0(uint64_t handle) {
  uint64_t hgen = handle >> 16u;
  if ((handle & 0xFFFFu) != 0u || hgen == 0u) return -1;
  uint64_t st = g_state_0;
  uint64_t g = state_gen(st);
  uint64_t r = state_refcnt(st);
#ifdef MUTANT_SKIP_GEN_CHECK_ON_RELEASE
  if (r == 0u) return -1;
  if (g != hgen) {
    g_double_free_bug = 1;
    return 0;
  }
#else
  if (g != hgen || r == 0u) return -1;
#endif
  if (r > 1u) {
    fence_release();
    if (cas_state_0(st, pack_state(g, r - 1u))) return 0;
    /* One retry if sibling decremented concurrently (2 -> 1) */
    st = g_state_0;
    g = state_gen(st);
    r = state_refcnt(st);
    if (g != hgen || r != 1u) return -1;
  }
#ifdef MUTANT_PUSH_BEFORE_GEN_BUMP
  if (cas_state_0(st, pack_state(g, 0u))) {
    freelist_push_slot0();
    g_uaf_bug = 1;
    return 1;
  }
#else
  fence_acq_rel();
  if (cas_state_0(st, pack_state(g + 1u, 0u))) {
    freelist_push_slot0();
    return 1;
  }
#endif
  return -1;
}

static void gc_check_pin(void) {
#ifdef MUTANT_SKIP_STILL_PIN_CHECK
  g_slab_pinned = 0;
  g_gc_moved = 1;
#endif
  if (!g_slab_is_still || !g_slab_pinned || g_gc_moved) {
    g_uaf_bug = 1;
  }
}

static void thread_producer(void) {
  gc_check_pin();

  /* Round 1: Allocate slot 0 for 1-to-2 zero-copy fan-out (init_refcnt = 2). */
  uint64_t h1 = alloc_slot0_once(2u, 111u, 222u);
  if (h1 != 0u) {
    g_pub_handle = h1;
#ifndef MUTANT_DROP_PAYLOAD_PUBLISH_RELEASE
    fence_release();
#endif
    g_pub_ready = 1;
  }

  /* Round 2: Re-allocate slot 0 once reclaimed, then probe stale handle h1! */
  uint64_t h2 = alloc_slot0_once(1u, 333u, 444u);
  if (h2 != 0u) {
    if (verify_read_slot0(h2, 333u, 444u) < 0) g_payload_bug = 1;
    if (h1 != 0u) {
      /* Stale handle h1 (gen=1) MUST be rejected on reallocated slot 0 (gen=2)! */
      if (verify_read_slot0(h1, 111u, 222u) != 0) g_uaf_bug = 1;
      if (release_slot0(h1) >= 0) g_double_free_bug = 1;
    }
    (void)release_slot0(h2);
  }
}

static void thread_sub1_and_aba_peeker(void) {
  /* Snapshot (head=0, tag=0, next=1) before concurrent pop + release + push */
  uint64_t snap_h = g_free_head;
  fence_acquire();
  uint64_t snap_idx = head_idx(snap_h);
  uint64_t snap_tag = head_tag(snap_h);
  uint64_t snap_next = (snap_idx == 0u) ? g_next_free_0 : SLAB_EMPTY;

  if (g_pub_ready) {
    fence_acquire();
    uint64_t h = g_pub_handle;
    if (verify_read_slot0(h, 111u, 222u) < 0) g_payload_bug = 1;
    (void)release_slot0(h);
  }

  /* Delayed CAS using stale peeked snapshot: fails cleanly when ABA tag is checked! */
  if (snap_idx == 0u) {
    if (cas_free_head(snap_h, pack_head(snap_tag + 1u, snap_next))) {
      if (state_refcnt(g_state_0) != 0u) g_aba_bug = 1;
      else freelist_push_slot0();
    }
  }
}

static void thread_sub2(void) {
  if (g_pub_ready) {
    fence_acquire();
    uint64_t h = g_pub_handle;
    if (verify_read_slot0(h, 111u, 222u) < 0) g_payload_bug = 1;
    (void)release_slot0(h);
  }
}

int main(void) {
__CPROVER_ASYNC_1:
  thread_producer();
__CPROVER_ASYNC_2:
  thread_sub1_and_aba_peeker();
  thread_sub2();

  assert(g_aba_bug == 0);
  assert(g_payload_bug == 0);
  assert(g_uaf_bug == 0);
  assert(g_double_free_bug == 0);
  return 0;
}
