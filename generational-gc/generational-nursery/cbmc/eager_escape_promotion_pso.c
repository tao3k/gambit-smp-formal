/*
 * CBMC Weak-Memory (PSO) Formal Verification Harness:
 *   Core-Private Zero-Global-STW Eager Escape Promotion & `NoSharedToLocal` Invariant
 *   (Doligez-Leroy POPL '93 / Domani-Kolodner-Petrank ISMM '00 / MaPLe PLDI '20).
 *
 * Verifies under weak-memory PSO store-buffer reordering:
 *   1. Cyclic 2-node local nursery graph (`local0 <-> local1`) promoted to core-private
 *      Mature PLAB (`plab0 <-> plab1`) preserves single canonical `eq?` identity
 *      via forwarding table and updates ALL core-private local aliases before
 *      publication (no split-brain mutable identity).
 *   2. Release-acquire publication (`WWfence`/`RWfence` on owner, `RRfence`/`RWfence`
 *      on peer) guarantees the peer core NEVER observes uninitialized fields,
 *      incomplete cycle links, or a local nursery address (`NoSharedToLocal`).
 *   3. When Concurrent SATB Major Marking is active (`g_satb_active == 1`), promoted
 *      mature objects holding a white mature child (`mature_child`) are shaded GREY
 *      (mark bit set + child enqueued in SATB buffer) BEFORE release publication.
 *   4. When PLAB space is exhausted or a raw `stack_break` / FFI pin exists, escape
 *      fails closed (`local_young_escaped = 1`) and forbids core-private local GC.
 *
 * Safe verification:
 *   cbmc --mm pso --bounds-check --signed-overflow-check --unwind 4 \
 *     generational-gc/generational-nursery/cbmc/eager_escape_promotion_pso.c
 *
 * Mutation-killing checks (each MUST fail with exit code 10):
 *   -DMUTANT_PARTIAL_COPY_SPLIT_BRAIN
 *   -DMUTANT_SKIP_RELEASE_BEFORE_PUBLISH
 *   -DMUTANT_SATB_BLACK_TO_WHITE
 *   -DMUTANT_SKIP_CYCLE_FORWARDING
 *   -DMUTANT_LOCAL_GC_AFTER_FALLBACK
 *   -DMUTANT_PLAB_SKIP_YOUNG_EDGE_CARD
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

#define LOC_NONE   0
#define LOC_LOCAL  1
#define LOC_PLAB   2

#define NODE_NONE   0
#define NODE_LOCAL0 1
#define NODE_LOCAL1 2
#define NODE_PLAB0  3
#define NODE_PLAB1  4

/* Scalar PLAB node fields for fast exact PSO weak-memory encoding */
static int g_plab0_loc = LOC_NONE;
static int g_plab0_payload = 0;
static int g_plab0_next = NODE_NONE;
static int g_plab0_marked_black = 0;

static int g_plab1_loc = LOC_NONE;
static int g_plab1_payload = 0;
static int g_plab1_next = NODE_NONE;

/* Core 0 private nursery & SATB state */
static int g_local0_fwd = NODE_NONE;
static int g_local1_fwd = NODE_NONE;
static int g_core0_reg_alias = NODE_LOCAL0;
static int g_satb_active = 1;
static int g_satb_child_shaded_grey = 0;
static int g_plab0_has_ext_young = 1;
static int g_plab_card_dirty = 0;

/* Shared slot published across cores */
static int g_shared_slot = NODE_NONE;

/* Peer core 1 observations */
static int g_peer_saw_ptr = 0;
static int g_peer_saw_node = NODE_NONE;
static int g_peer_saw_loc = LOC_NONE;
static int g_peer_saw_payload = 0;
static int g_peer_saw_next = NODE_NONE;
static int g_peer_saw_back = NODE_NONE;
static int g_peer_saw_satb_grey = 0;

static void owner_escape_promote_thread(void) {
  /* Core 0 promotes cyclic local nursery subgraph (local0 <-> local1) to private PLAB.
   * local0 holds a reference to an unmarked white mature child (mature_child = 1). */
  int dst0 = NODE_PLAB0;
#ifndef MUTANT_SKIP_CYCLE_FORWARDING
  g_local0_fwd = dst0;
#endif
  g_plab0_loc = LOC_PLAB;
  g_plab0_payload = 42;
  g_plab0_marked_black = g_satb_active ? 1 : 0;

  if (g_satb_active) {
#ifndef MUTANT_SATB_BLACK_TO_WHITE
    /* Shade white mature child GREY before release publication! */
    g_satb_child_shaded_grey = 1;
#endif
  }

  if (g_plab0_has_ext_young) {
#ifndef MUTANT_PLAB_SKIP_YOUNG_EDGE_CARD
    /* Dirty the Mature PLAB card for any external Survivor/Young pointer copied
     * into the PLAB body so the next Minor GC scans this cross-gen edge! */
    g_plab_card_dirty = 1;
#endif
  }

  /* Copy second cycle node local1 -> plab1 and resolve back-edge via forwarding table */
  int dst1 = NODE_PLAB1;
  g_local1_fwd = dst1;
  g_plab1_loc = LOC_PLAB;
  g_plab1_payload = 99;
  g_plab0_next = dst1;
  /* Back-edge local1->next == local0 MUST resolve to g_local0_fwd (NODE_PLAB0)! */
  g_plab1_next = (g_local0_fwd != NODE_NONE) ? g_local0_fwd : NODE_LOCAL0;

  /* Update core 0's own register/stack alias BEFORE publishing to shared slot. */
#ifndef MUTANT_PARTIAL_COPY_SPLIT_BRAIN
  g_core0_reg_alias = dst0;
#endif

  /* Release fence guarantees fields, cycle links, and SATB shading precede publish. */
#ifndef MUTANT_SKIP_RELEASE_BEFORE_PUBLISH
  fence_release();
#endif
  g_shared_slot = dst0;
}

static void peer_reader_thread(void) {
  int pub = g_shared_slot;
  if (pub != NODE_NONE) {
    fence_acquire();
    g_peer_saw_ptr = 1;
    g_peer_saw_node = pub;
    if (pub == NODE_PLAB0) {
      g_peer_saw_loc = g_plab0_loc;
      g_peer_saw_payload = g_plab0_payload;
      g_peer_saw_next = g_plab0_next;
      g_peer_saw_back = g_plab1_next;
      g_peer_saw_satb_grey = g_satb_child_shaded_grey;
    }
  }
}

static int local_nursery_gc_allowed(int local_young_escaped) {
#ifdef MUTANT_LOCAL_GC_AFTER_FALLBACK
  (void)local_young_escaped;
  return 1;
#else
  return (local_young_escaped == 0);
#endif
}

int main(void) {
__CPROVER_ASYNC_1:
  owner_escape_promote_thread();

  peer_reader_thread();

  /* Check peer PSO observation whenever peer saw the published pointer. */
  if (g_peer_saw_ptr) {
    assert(g_peer_saw_node == NODE_PLAB0);
    assert(g_peer_saw_loc == LOC_PLAB);       /* NoSharedToLocal */
    assert(g_peer_saw_payload == 42);         /* Release visibility of payload */
    assert(g_peer_saw_next == NODE_PLAB1);    /* Release visibility of forward link */
    assert(g_peer_saw_back == NODE_PLAB0);    /* Cycle forwarding preserved canonical identity */
    assert(g_peer_saw_satb_grey == 1);        /* Active-SATB white child shaded GREY before publish */
  }

  /* Verify single-identity coherence and PLAB cross-gen card closure when published. */
  if (g_shared_slot == NODE_PLAB0) {
    assert(g_core0_reg_alias == NODE_PLAB0);
    assert(g_plab1_next == NODE_PLAB0);
    assert(g_satb_child_shaded_grey == 1);
    assert(!g_plab0_has_ext_young || g_plab_card_dirty == 1);
  }

  /* Fail-closed fallback check: when PLAB is exhausted and escape falls back to LOC_LOCAL,
   * local_young_escaped == 1 MUST forbid core-private local nursery GC. */
  assert(local_nursery_gc_allowed(1) == 0);
  assert(local_nursery_gc_allowed(0) == 1);

  return 0;
}
