/* CBMC Weak-Memory (--mm pso) Harness for Split PR Tracks Concurrent SATB Major GC:
 *   Per-processor local mark-stack buffers, parallel STW remark termination,
 *   weak-table read barrier, CAS SATB logging, and atomic weak-clear-before-sweep.
 *
 * Safe build:
 *   cbmc --mm pso -DUSE_SATB_GUARD=1 concurrent_major_satb_cbmc.c
 * Mutant killer builds (ALL 4 must FAIL verification):
 *   cbmc --mm pso -DUSE_SATB_GUARD=0 concurrent_major_satb_cbmc.c
 *   cbmc --mm pso -DUSE_SATB_GUARD=1 -DMUTANT_SKIP_WEAK_CLEAR=1 concurrent_major_satb_cbmc.c
 *   cbmc --mm pso -DUSE_SATB_GUARD=1 -DMUTANT_SKIP_WEAK_READ_BARRIER=1 concurrent_major_satb_cbmc.c
 *   cbmc --mm pso -DUSE_SATB_GUARD=1 -DMUTANT_SKIP_LOCAL_MARK_FLUSH=1 concurrent_major_satb_cbmc.c
 */
#include <assert.h>
#include <stdint.h>

#ifndef USE_SATB_GUARD
#define USE_SATB_GUARD 1
#endif
#ifndef MUTANT_SKIP_WEAK_CLEAR
#define MUTANT_SKIP_WEAK_CLEAR 0
#endif
#ifndef MUTANT_SKIP_WEAK_READ_BARRIER
#define MUTANT_SKIP_WEAK_READ_BARRIER 0
#endif
#ifndef MUTANT_SKIP_LOCAL_MARK_FLUSH
#define MUTANT_SKIP_LOCAL_MARK_FLUSH 0
#endif

enum { PHASE_IDLE = 0, PHASE_MARKING = 1, PHASE_SWEEPING = 2 };

/* Mature objects:
 *   0 = A (root, initially BLACK, edge_a initially 1)
 *   1 = B (initially GREY on local mark buffer, edge_b initially 2)
 *   2 = C (initially WHITE, reachable only via B -> C, then moved to A -> C)
 *   3 = W (weak-table target, initially WHITE)
 *   4 = D (initially WHITE, reachable via C -> D, pushed into local mark buffer)
 */
static int major_phase = PHASE_MARKING;
static int satb_active = 1;
static int edge_a = 1;
static int edge_b = 2;
static int edge_c = 4;
static int weak_slot = 3;
static int mutator_strong_w = -1;

static uint32_t mark_bits = (1u << 0) | (1u << 1);
static int satb_entry0 = -1;
static int satb_entry1 = -1;
static int satb_count = 0;

static int local_mark_entry0 = -1;
static int local_mark_count = 0;

static int freed0 = 0, freed1 = 0, freed2 = 0, freed3 = 0, freed4 = 0;
static int mutator_phase1_done = 0;
static int remark_done = 0;
static int stale_weak_uaf = 0;
static int live_c_swept = 0;
static int live_d_swept = 0;
static int live_w_swept = 0;

static void satb_log_val(int val) {
  if (val >= 0) {
    __CPROVER_atomic_begin();
    if (satb_count == 0) {
      satb_entry0 = val;
      satb_count = 1;
    } else if (satb_count == 1) {
      satb_entry1 = val;
      satb_count = 2;
    }
    __CPROVER_atomic_end();
  }
}

static void mark_obj(int id) {
  if (id >= 0 && id < 5) {
    __CPROVER_atomic_begin();
    mark_bits |= (1u << id);
    __CPROVER_atomic_end();
  }
}

static void local_mark_push(int id) {
  if (id >= 0 && id < 5) {
    __CPROVER_atomic_begin();
    if (local_mark_count == 0) {
      local_mark_entry0 = id;
      local_mark_count = 1;
    }
    __CPROVER_atomic_end();
  }
}

static int is_freed(int id) {
  if (id == 0) return freed0;
  if (id == 1) return freed1;
  if (id == 2) return freed2;
  if (id == 3) return freed3;
  if (id == 4) return freed4;
  return 0;
}

static void mutator_thread(int do_weak_read) {
  int old_b = edge_b;
#if USE_SATB_GUARD
  if (satb_active) {
    satb_log_val(old_b);
    __CPROVER_fence("WWfence", "RWfence");
  }
#endif
  edge_a = old_b;
  edge_b = -1;

  if (do_weak_read) {
    int w = weak_slot;
    __CPROVER_fence("RRfence", "RWfence");
    if (w >= 0) {
#if USE_SATB_GUARD && !MUTANT_SKIP_WEAK_READ_BARRIER
      if (satb_active) {
        satb_log_val(w);
        __CPROVER_fence("WWfence", "RWfence");
      }
#endif
      mutator_strong_w = w;
    }
  }

  if (satb_active) {
    local_mark_push(2);
    __CPROVER_fence("WWfence", "RWfence");
  }

  __CPROVER_fence("WWfence", "RWfence");
  mutator_phase1_done = 1;
}

static void marker_and_remark_thread(void) {
  int b_child = edge_b;
  if (b_child >= 0)
    mark_obj(b_child);

  __CPROVER_assume(mutator_phase1_done == 1);
  __CPROVER_fence("RRfence", "RWfence");

  if (satb_count >= 1) {
    int v0 = satb_entry0;
    mark_obj(v0);
    if (v0 == 2 && edge_c >= 0) local_mark_push(edge_c);
  }
  if (satb_count >= 2) {
    int v1 = satb_entry1;
    mark_obj(v1);
    if (v1 == 2 && edge_c >= 0) local_mark_push(edge_c);
  }
#if !MUTANT_SKIP_LOCAL_MARK_FLUSH
  if (local_mark_count >= 1) {
    int lm = local_mark_entry0;
    local_mark_count = 0;
    mark_obj(lm);
    if (lm == 2 && edge_c >= 0)
      mark_obj(edge_c);
  }
#endif

#if !MUTANT_SKIP_WEAK_CLEAR
  if (weak_slot >= 0 && ((mark_bits & (1u << weak_slot)) == 0))
    weak_slot = -1;
#endif

  satb_active = 0;
  major_phase = PHASE_SWEEPING;
  __CPROVER_fence("WWfence", "RWfence");

  if ((mark_bits & (1u << 0)) == 0) freed0 = 1;
  if ((mark_bits & (1u << 1)) == 0) freed1 = 1;
  if ((mark_bits & (1u << 2)) == 0) freed2 = 1;
  if ((mark_bits & (1u << 3)) == 0) freed3 = 1;
  if ((mark_bits & (1u << 4)) == 0) freed4 = 1;

  __CPROVER_fence("WWfence", "RWfence");
  remark_done = 1;

  if (edge_a >= 0 && is_freed(edge_a)) live_c_swept = 1;
  if (edge_a == 2 && edge_c >= 0 && is_freed(edge_c)) live_d_swept = 1;
  if (mutator_strong_w >= 0 && is_freed(mutator_strong_w)) live_w_swept = 1;
  if (weak_slot >= 0 && is_freed(weak_slot)) stale_weak_uaf = 1;
}

int main(void) {
  int do_weak_read;
  __CPROVER_ASYNC_1: mutator_thread(do_weak_read);
  marker_and_remark_thread();

  assert(!freed0);
  assert(!live_c_swept);
  assert(!live_d_swept);
  assert(!live_w_swept);
  assert(!stale_weak_uaf);
  return 0;
}
