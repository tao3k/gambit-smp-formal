/*
 * CBMC Weak-Memory PSO (--mm pso) Verification Harness:
 * Sharded Per-Core Cache-Line-Isolated Lock-Free Zero-GC Slab Pool (`zero-gc-slab`).
 *
 * Loop-free 3-thread PSO weak-memory proof verifying:
 *   1. Cross-Shard Handoff, Work-Stealing & Signed Delta Conservation:
 *      - Two disjoint cache-line-isolated shards: Shard 0 (Core 0) and Shard 1 (Core 1).
 *      - Initially Shard 0 holds slot 0 (`next=EMPTY`), Shard 1 holds slot 1 (`next=EMPTY`).
 *      - Core 0 pops slot 0 from home Shard 0 (`delta[0] += 1`), writes payload `(314, 271)`,
 *        publishes via `fence_release()`, and transfers handle `(slot=0, gen=1)` to Core 1.
 *      - Core 1 acquires, validates `(gen=1, refcnt>0)`, reads `(314, 271)`, performs
 *        last release (`1 -> 0` atomically bumping `gen -> 2` STRICTLY BEFORE push),
 *        updates signed `delta[1] -= 1` (`delta[0]=+1, delta[1]=-1, sum=0`!),
 *        writes `next_free = old_head_of_shard1`, executes `fence_release()`, and pushes
 *        slot 0 onto Core 1's home Shard 1 (cross-shard migration!).
 *      - Core 0 now sees home Shard 0 empty, **work-steals** slot 0 from Shard 1
 *        (`delta[1] += 1`), verifies `next_free` visibility (no stale poisoned next!),
 *        re-publishes `(777, 888)` under `gen=2`, and releases onto Shard 0 (`delta[0] -= 1`).
 *   2. Per-Shard ABA Tag Protection Under Concurrent Steal/Push:
 *      - Thread 2 snapshots Shard 1 `(head=1, tag=0, next=EMPTY)` BEFORE Core 1 pushes
 *        slot 0 onto Shard 1 (bumping `tag: 0 -> 1`) and Core 0 steals slot 0 back
 *        (bumping `tag: 1 -> 2`, restoring `head=1`).
 *      - Thread 2's ABA-tagged CAS rejects the stale snapshot (`tag=0 != 2`).
 *   3. Fail-Closed Stale Handle Rejection & Disjoint Shard Ownership.
 *
 * Negative Mutants (all 7 must fail with exit code 10 under `cbmc --mm pso`):
 *   -DMUTANT_DROP_SHARD_ABA_TAG
 *   -DMUTANT_PUSH_BEFORE_GEN_BUMP
 *   -DMUTANT_DROP_CROSS_SHARD_PUSH_RELEASE
 *   -DMUTANT_DROP_PAYLOAD_PUBLISH_RELEASE
 *   -DMUTANT_CLAMP_LOCAL_DELTA_ZERO
 *   -DMUTANT_DUPLICATE_CROSS_SHARD_PUSH
 *   -DMUTANT_SKIP_GEN_CHECK_ON_STALE_READ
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

/* Two cache-line-isolated shards (0 and 1). */
static uint64_t g_shard_head0;
static uint64_t g_shard_head1;
static int64_t  g_shard_delta0;
static int64_t  g_shard_delta1;

/* Per-slot state (slots 0 and 1). */
static uint64_t g_state0, g_state1;
static uint64_t g_next0,  g_next1;
static uint64_t g_pay0_a, g_pay0_b;
static uint64_t g_owner_shard0; /* 0, 1, 2=BOTH(bug), 9=LIVE */

/* Inter-thread handoff & synchronization flags. */
static uint64_t g_t2_peeked_shard1;
static uint64_t g_handoff_ready;
static uint64_t g_handoff_slot;
static uint64_t g_handoff_gen;
static uint64_t g_c1_pushed_to_shard1;
static uint64_t g_c0_stole_and_republished;

/* Outcomes checked at join. */
static uint64_t g_c1_payload_ok;
static uint64_t g_c0_steal_ok;
static uint64_t g_c0_next_ok;
static uint64_t g_t2_aba_corrupted;
static uint64_t g_t2_stale_read_fault;
static uint64_t g_dup_shard_fault;

static void shard_delta_add(uint64_t s, int64_t d) {
  __CPROVER_atomic_begin();
  if (s == 0u) {
    g_shard_delta0 += d;
  } else {
    g_shard_delta1 += d;
#ifdef MUTANT_CLAMP_LOCAL_DELTA_ZERO
    if (g_shard_delta1 < 0) {
      g_shard_delta1 = 0;
    }
#endif
  }
  __CPROVER_atomic_end();
}

static uint64_t atomic_cas_shard_head(uint64_t s, uint64_t expected, uint64_t desired) {
  uint64_t old;
  __CPROVER_atomic_begin();
  if (s == 0u) {
    old = g_shard_head0;
#ifdef MUTANT_DROP_SHARD_ABA_TAG
    if (head_idx(old) == head_idx(expected)) {
      g_shard_head0 = desired;
      old = expected;
    }
#else
    if (old == expected) {
      g_shard_head0 = desired;
    }
#endif
  } else {
    old = g_shard_head1;
#ifdef MUTANT_DROP_SHARD_ABA_TAG
    if (head_idx(old) == head_idx(expected)) {
      g_shard_head1 = desired;
      old = expected;
    }
#else
    if (old == expected) {
      g_shard_head1 = desired;
    }
#endif
  }
  __CPROVER_atomic_end();
  return old;
}

static uint64_t atomic_cas_state0(uint64_t expected, uint64_t desired) {
  uint64_t old;
  __CPROVER_atomic_begin();
  old = g_state0;
  if (old == expected) {
    g_state0 = desired;
  }
  __CPROVER_atomic_end();
  return old;
}

/* Thread 0 (Core 0): Home alloc -> handoff to Core 1 -> Work-steal from Shard 1 -> release to Shard 0. */
static void thread0_core0(void) {
  /* Wait until Thread 2 has captured its ABA peek of Shard 1. */
  __CPROVER_assume(g_t2_peeked_shard1 == 1u);

  /* 1. Pop slot 0 from home Shard 0. */
  uint64_t h0 = g_shard_head0;
  fence_acquire();
  assert(head_idx(h0) == 0u);
  uint64_t nxt0 = g_next0;
  uint64_t new_h0 = pack_head(head_tag(h0) + 1u, nxt0);
  uint64_t prev0 = atomic_cas_shard_head(0u, h0, new_h0);
  assert(prev0 == h0);
  g_owner_shard0 = 9u;
  shard_delta_add(0u, 1);

  /* Publish payload and state for gen=1, refcnt=1. */
  g_pay0_a = 314u;
  g_pay0_b = 271u;
#ifndef MUTANT_DROP_PAYLOAD_PUBLISH_RELEASE
  fence_release();
#endif
  g_state0 = pack_state(1u, 1u);
  g_handoff_slot = 0u;
  g_handoff_gen = 1u;
#ifndef MUTANT_DROP_PAYLOAD_PUBLISH_RELEASE
  fence_release();
#endif
  g_handoff_ready = 1u;

  /* 2. Wait for Core 1 to push slot 0 directly onto Shard 1 (no extra side fence!). */
  uint64_t h1 = g_shard_head1;
  __CPROVER_assume(head_idx(h1) == 0u);
  fence_acquire();

  /* Home Shard 0 is empty -> work-steal from sibling Shard 1! */
  assert(head_idx(g_shard_head0) == SLAB_EMPTY);
  {
    /* Read next_free published by Core 1 before Shard 1 push. */
    uint64_t stolen_next = g_next0;
    /* Must see real next_free (slot 1), never stale SLAB_EMPTY! */
    g_c0_next_ok = (stolen_next == 1u) ? 1u : 0u;
    uint64_t new_h1 = pack_head(head_tag(h1) + 1u, stolen_next);
    uint64_t prev1 = atomic_cas_shard_head(1u, h1, new_h1);
    if (prev1 == h1) {
      g_c0_steal_ok = 1u;
      if (g_owner_shard0 == 2u) {
        g_dup_shard_fault = 1u;
      }
      g_owner_shard0 = 9u;
      shard_delta_add(1u, 1);

      /* Read new generation and republish under gen=2. */
      uint64_t st = g_state0;
      fence_acquire();
      uint64_t new_gen = state_gen(st);
      g_pay0_a = 777u;
      g_pay0_b = 888u;
      fence_release();
      g_state0 = pack_state(new_gen, 1u);
      fence_release();
      g_c0_stole_and_republished = 1u;

      /* Release slot 0 back to Core 0's home Shard 0 (gen: 2 -> 3). */
      uint64_t st_rel = pack_state(new_gen, 1u);
      uint64_t st_done = pack_state(new_gen + 1u, 0u);
      fence_release();
      uint64_t cas_r = atomic_cas_state0(st_rel, st_done);
      if (cas_r == st_rel) {
        shard_delta_add(0u, -1);
        uint64_t cur_h0 = g_shard_head0;
        fence_acquire();
        g_next0 = head_idx(cur_h0);
        fence_release();
        uint64_t push_h0 = pack_head(head_tag(cur_h0) + 1u, 0u);
        (void)atomic_cas_shard_head(0u, cur_h0, push_h0);
        g_owner_shard0 = 0u;
      }
    }
  }
}

/* Thread 1 (Core 1): Consume handoff -> release (1->0) -> push onto home Shard 1. */
static void thread1_core1(void) {
  __CPROVER_assume(g_handoff_ready == 1u);
  fence_acquire();

  uint64_t hgen = g_handoff_gen;
  uint64_t st = g_state0;
  fence_acquire();

  if (state_gen(st) == hgen && state_refcnt(st) > 0u) {
    uint64_t a = g_pay0_a;
    uint64_t b = g_pay0_b;
    g_c1_payload_ok = (a == 314u && b == 271u) ? 1u : 0u;

    /* Last release (1 -> 0): bump gen STRICTLY BEFORE cross-shard push onto Shard 1. */
#ifdef MUTANT_PUSH_BEFORE_GEN_BUMP
    /* BUG: pushes slot 0 onto Shard 1 with gen still == 1! */
    uint64_t next_st = pack_state(hgen, 0u);
#else
    uint64_t next_st = pack_state(hgen + 1u, 0u);
#endif
    fence_release();
    uint64_t prev_st = atomic_cas_state0(st, next_st);
    assert(prev_st == st);

    /* Decrement Core 1's local signed delta (0 -> -1!). */
    shard_delta_add(1u, -1);

#ifdef MUTANT_DUPLICATE_CROSS_SHARD_PUSH
    /* BUG: also marks slot 0 duplicated across both shards! */
    g_owner_shard0 = 2u;
#else
    g_owner_shard0 = 1u;
#endif
    /* Push slot 0 onto Core 1's home Shard 1 (currently head=1, tag=0). */
    uint64_t cur_h1 = g_shard_head1;
    fence_acquire();
    g_next0 = head_idx(cur_h1); /* transitions from SLAB_EMPTY to 1 */
    uint64_t new_h1 = pack_head(head_tag(cur_h1) + 1u, 0u);
#ifndef MUTANT_DROP_CROSS_SHARD_PUSH_RELEASE
    fence_release();
    uint64_t prev_h1 = atomic_cas_shard_head(1u, cur_h1, new_h1);
    assert(prev_h1 == cur_h1);
#else
    /* Relaxed publish without prior release fence allows PSO reordering of g_next0! */
    g_shard_head1 = new_h1;
#endif
    g_c1_pushed_to_shard1 = 1u;
  }
}

/* Thread 2 (Core 2): ABA racer on Shard 1 + adversarial stale-handle prober. */
static void thread2_aba_and_stale(void) {
  /* Snapshot Shard 1 BEFORE Core 1 pushes slot 0 and Core 0 steals slot 0 back. */
  uint64_t snap_h1 = g_shard_head1; /* (tag=0, idx=1) */
  fence_acquire();
  uint64_t snap_next1 = g_next1; /* SLAB_EMPTY */
  g_t2_peeked_shard1 = 1u;

  /* Wait until Core 0 has stolen slot 0 from Shard 1 and republished under gen=2. */
  __CPROVER_assume(g_c0_stole_and_republished == 1u);
  fence_acquire();

  /* 1. Attempt stale CAS on Shard 1: head idx is 1 again, BUT tag is now 2 != 0! */
  uint64_t attempt_new = pack_head(head_tag(snap_h1) + 1u, snap_next1);
  uint64_t prev = atomic_cas_shard_head(1u, snap_h1, attempt_new);
  if (prev == snap_h1) {
    /* Stale ABA snapshot wrongly succeeded! */
    g_t2_aba_corrupted = 1u;
  }

  /* 2. Adversarial stale-handle read with old gen=1 on slot 0 (now gen>=2). */
  uint64_t stale_gen = 1u;
  uint64_t st = g_state0;
  fence_acquire();
#ifdef MUTANT_SKIP_GEN_CHECK_ON_STALE_READ
  if (state_refcnt(st) > 0u) {
    uint64_t a = g_pay0_a;
    if (a != 314u) {
      g_t2_stale_read_fault = 1u;
    }
  }
#else
  if (state_gen(st) == stale_gen && state_refcnt(st) > 0u) {
    uint64_t a = g_pay0_a;
    if (a != 314u) {
      g_t2_stale_read_fault = 1u;
    }
  }
#endif
}

int main(void) {
  /* Initial sharded state:
   * Shard 0: slot 0 -> EMPTY (tag=0, delta=0)
   * Shard 1: slot 1 -> EMPTY (tag=0, delta=0)
   * Poison next_free of slot 0 after pop to detect missing release fence on cross-shard push. */
  g_shard_head0 = pack_head(0u, 0u);
  g_shard_head1 = pack_head(0u, 1u);
  g_shard_delta0 = 0;
  g_shard_delta1 = 0;

  g_state0 = pack_state(1u, 0u);
  g_state1 = pack_state(1u, 0u);
  g_next0 = SLAB_EMPTY;
  g_next1 = SLAB_EMPTY;
  g_pay0_a = 0u;
  g_pay0_b = 0u;
  g_owner_shard0 = 0u;

  g_t2_peeked_shard1 = 0u;
  g_handoff_ready = 0u;
  g_handoff_slot = 0u;
  g_handoff_gen = 0u;
  g_c1_pushed_to_shard1 = 0u;
  g_c0_stole_and_republished = 0u;

  g_c1_payload_ok = 0u;
  g_c0_steal_ok = 0u;
  g_c0_next_ok = 0u;
  g_t2_aba_corrupted = 0u;
  g_t2_stale_read_fault = 0u;
  g_dup_shard_fault = 0u;

  /* Pre-poison slot 0's next_free ONLY after Thread 0 pops it?
   * Even simpler: initialize next0 = SLAB_EMPTY, and before Core 1 pushes slot 0
   * onto Shard 1, slot 0's next_free was SLAB_EMPTY != 1, so missing release fence
   * allows Core 0 to observe stale SLAB_EMPTY instead of 1! */

  __CPROVER_ASYNC_0: thread0_core0();
  __CPROVER_ASYNC_1: thread1_core1();
  thread2_aba_and_stale();

  /* Wait until full cross-shard lifecycle completes. */
  __CPROVER_assume(g_c0_stole_and_republished == 1u);
  __CPROVER_assume(g_owner_shard0 == 0u);
  fence_acq_rel();

  /* Core invariants: */
  assert(g_c1_payload_ok == 1u);
  assert(g_c0_steal_ok == 1u);
  assert(g_c0_next_ok == 1u);
  assert(g_t2_aba_corrupted == 0u);
  assert(g_t2_stale_read_fault == 0u);
  assert(g_dup_shard_fault == 0u);
  /* Generation must have advanced at least twice (1 -> 2 -> 3). */
  assert(state_gen(g_state0) >= 3u);
  /* Exact signed delta sum conservation at quiescence: delta[0] + delta[1] == 0! */
  assert(g_shard_delta0 + g_shard_delta1 == 0);

  return 0;
}
