/*
 * Direct CBMC PSO weak-memory verification of seqlock-guarded lock-free
 * symbol/keyword table lookup, resize publication, and DRF-0 interned-predicate
 * reads (`lib/_mem/symbols-and-keywords.inc.c`, `include/_gambit/memory_state.h.in`,
 * `include/_gambit/gvm_operations_objects.h.in`).
 *
 * Verified with: `cbmc --mm pso --bounds-check --unwind 6`
 *
 * Adversarial Mutants (all 5 MUST be killed with rc=10 under PSO):
 *   -DMUTANT_DROP_NODE_PUBLISH_RELEASE : publish bucket head without RELEASE
 *   -DMUTANT_RELINK_BEFORE_ODD_SEQ     : mutate NEXT during resize before seq odd
 *   -DMUTANT_SKIP_MIDWALK_SEQ_CHECK    : omit per-step seq recheck in bucket walk
 *   -DMUTANT_SKIP_FINAL_SEQ_CHECK      : omit final seq recheck on probe == NUL
 *   -DMUTANT_PLAIN_INTERNED_PRED_READ  : non-atomic read of NEXT in ___SYMBOLINTERNEDP
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

enum {
  NODE_NUL       = -1,
  NODE_A         = 0,
  NODE_B         = 1,
  NODE_NEW       = 2,
  NODE_COUNT     = 3,
  NAME_UNINIT    = 0,
  NAME_A         = 101,
  NAME_B         = 202,
  NAME_NEW       = 303,
  NAME_MISSING   = 404,
  LOOKUP_HIT_A   = 1,
  LOOKUP_MISS    = 0,
  LOOKUP_RETRY   = -1,
  WALK_BUDGET    = 4
};

typedef struct {
  volatile int name;
  volatile int hash;
  volatile int next;
} symkey_node_t;

static symkey_node_t g_nodes[NODE_COUNT];
static volatile int g_tbl0_head;
static volatile int g_tbl1_head;
static volatile int g_active_tbl;
static volatile int g_resize_seq;
static volatile int g_writer_mutating_next;
static volatile int g_plain_pred_race_hit;
static int g_saw_uninit;
static int g_hit_cycle;
static int g_visited_twice;
static volatile int g_new_visible_in_tbl1;
static int g_existed_before_probe;

#define ATOMIC_LOAD_ACQUIRE(dst, lval) \
  do { \
    __CPROVER_atomic_begin(); \
    (dst) = (lval); \
    __CPROVER_atomic_end(); \
    __CPROVER_fence("RRfence", "RWfence"); \
  } while (0)

#define ATOMIC_STORE_RELEASE(lval, val) \
  do { \
    __CPROVER_fence("WWfence", "RWfence"); \
    __CPROVER_atomic_begin(); \
    (lval) = (val); \
    __CPROVER_atomic_end(); \
  } while (0)

#define FULL_BARRIER() \
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")

static int read_tbl_head_acquire(int tbl_id) {
  int h;
  if (tbl_id == 0) {
    ATOMIC_LOAD_ACQUIRE(h, g_tbl0_head);
  } else {
    ATOMIC_LOAD_ACQUIRE(h, g_tbl1_head);
  }
  return h;
}

static int read_node_name_acquire(int idx) {
  int nm;
  if (idx == NODE_A) {
    ATOMIC_LOAD_ACQUIRE(nm, g_nodes[NODE_A].name);
  } else if (idx == NODE_B) {
    ATOMIC_LOAD_ACQUIRE(nm, g_nodes[NODE_B].name);
  } else {
    ATOMIC_LOAD_ACQUIRE(nm, g_nodes[NODE_NEW].name);
  }
  return nm;
}

static int read_node_next_acquire(int idx) {
  int nx;
  if (idx == NODE_A) {
    ATOMIC_LOAD_ACQUIRE(nx, g_nodes[NODE_A].next);
  } else if (idx == NODE_B) {
    ATOMIC_LOAD_ACQUIRE(nx, g_nodes[NODE_B].next);
  } else {
    ATOMIC_LOAD_ACQUIRE(nx, g_nodes[NODE_NEW].next);
  }
  return nx;
}

/*
 * Lock-free seqlock-guarded lookup faithfully mirroring
 * `find_symkey_from_scheme_string_lockfree` in `lib/_mem/symbols-and-keywords.inc.c`.
 */
static int symkey_lookup_lockfree(int target_name) {
  int seq1;
  ATOMIC_LOAD_ACQUIRE(seq1, g_resize_seq);
  if ((seq1 & 1) != 0) {
    return LOOKUP_RETRY;
  }

  int tbl;
  ATOMIC_LOAD_ACQUIRE(tbl, g_active_tbl);
  ATOMIC_LOAD_ACQUIRE(g_existed_before_probe, g_new_visible_in_tbl1);
  int probe = read_tbl_head_acquire(tbl);
  int steps = 0;
  int visited_mask = 0;

  while (probe != NODE_NUL) {
    if ((visited_mask & (1 << probe)) != 0) {
      g_visited_twice = 1;
      return LOOKUP_RETRY;
    }
    visited_mask |= (1 << probe);

    if (steps >= WALK_BUDGET) {
      g_hit_cycle = 1;
      return LOOKUP_RETRY;
    }
    steps++;

    int nm = read_node_name_acquire(probe);
    if (nm == NAME_UNINIT) {
      g_saw_uninit = 1;
    }
    if (nm == target_name) {
      return LOOKUP_HIT_A;
    }

    probe = read_node_next_acquire(probe);
#ifndef MUTANT_SKIP_MIDWALK_SEQ_CHECK
    {
      int seq_now;
      ATOMIC_LOAD_ACQUIRE(seq_now, g_resize_seq);
      if (seq_now != seq1) {
        return LOOKUP_RETRY;
      }
    }
#endif
  }

#ifndef MUTANT_SKIP_FINAL_SEQ_CHECK
  {
    int seq_end;
    ATOMIC_LOAD_ACQUIRE(seq_end, g_resize_seq);
    if (seq_end != seq1) {
      return LOOKUP_RETRY;
    }
  }
#endif

  return LOOKUP_MISS;
}

/* --- Scenario 0: Concurrent new_symkey_locked prepend vs lock-free reader --- */
static void writer_intern_new(void) {
  g_nodes[NODE_NEW].name = NAME_NEW;
  g_nodes[NODE_NEW].hash = NAME_NEW;
  g_nodes[NODE_NEW].next = NODE_A;
#ifdef MUTANT_DROP_NODE_PUBLISH_RELEASE
  /* Non-release store allows PSO store-buffer reordering before NAME_NEW is visible. */
  g_tbl0_head = NODE_NEW;
#else
  ATOMIC_STORE_RELEASE(g_tbl0_head, NODE_NEW);
#endif
}

static void verify_publish_release_pso(void) {
  g_nodes[NODE_A].name = NAME_A;
  g_nodes[NODE_A].hash = NAME_A;
  g_nodes[NODE_A].next = NODE_NUL;
  g_nodes[NODE_NEW].name = NAME_UNINIT;
  g_nodes[NODE_NEW].hash = 0;
  g_nodes[NODE_NEW].next = NODE_NUL;
  g_tbl0_head = NODE_A;
  g_tbl1_head = NODE_NUL;
  g_active_tbl = 0;
  g_resize_seq = 0;

  g_saw_uninit = 0;
  g_hit_cycle = 0;
  g_visited_twice = 0;
__CPROVER_ASYNC_1:
  writer_intern_new();

  (void)symkey_lookup_lockfree(NAME_NEW);
  assert(g_saw_uninit == 0);
  assert(g_hit_cycle == 0);
  assert(g_visited_twice == 0);
}

/* --- Scenario 1 & 2: Concurrent resize reversing chain A -> B into B -> A --- */
static void writer_resize_relink(void) {
  int seq = g_resize_seq;
#ifndef MUTANT_RELINK_BEFORE_ODD_SEQ
  ATOMIC_STORE_RELEASE(g_resize_seq, seq + 1);
  FULL_BARRIER();
#endif

  g_writer_mutating_next = 1;
  /* Rehash bucket from tbl0 (A -> B -> NUL) into tbl1 (B -> A -> NUL). */
  ATOMIC_STORE_RELEASE(g_nodes[NODE_A].next, NODE_NUL);
  ATOMIC_STORE_RELEASE(g_tbl1_head, NODE_A);
  ATOMIC_STORE_RELEASE(g_nodes[NODE_B].next, NODE_A);
  ATOMIC_STORE_RELEASE(g_tbl1_head, NODE_B);
  g_writer_mutating_next = 0;

#ifdef MUTANT_RELINK_BEFORE_ODD_SEQ
  ATOMIC_STORE_RELEASE(g_resize_seq, seq + 1);
  FULL_BARRIER();
#endif

  ATOMIC_STORE_RELEASE(g_active_tbl, 1);
  ATOMIC_STORE_RELEASE(g_resize_seq, seq + 2);
}

static void verify_resize_no_cycle_and_no_false_miss_pso(void) {
  g_nodes[NODE_A].name = NAME_A;
  g_nodes[NODE_A].hash = NAME_A;
  g_nodes[NODE_A].next = NODE_B;
  g_nodes[NODE_B].name = NAME_B;
  g_nodes[NODE_B].hash = NAME_B;
  g_nodes[NODE_B].next = NODE_NUL;
  g_tbl0_head = NODE_A;
  g_tbl1_head = NODE_NUL;
  g_active_tbl = 0;
  g_resize_seq = 0;
  g_writer_mutating_next = 0;

  g_saw_uninit = 0;
  g_hit_cycle = 0;
  g_visited_twice = 0;
  int search_missing = nondet_int();
  int target = search_missing ? NAME_MISSING : NAME_B;

__CPROVER_ASYNC_1:
  writer_resize_relink();

  /* Strict acyclic walk (no node ever revisited) and no false miss for NODE_B. */
  int res = symkey_lookup_lockfree(target);
  assert(g_saw_uninit == 0);
  assert(g_hit_cycle == 0);
  assert(g_visited_twice == 0);
  if (!search_missing) {
    assert(res != LOOKUP_MISS);
  }
}

/* --- Scenario 3: Concurrent resize NEXT write vs ___SYMBOLINTERNEDP read --- */
static void verify_interned_predicate_drf0_pso(void) {
  g_nodes[NODE_A].name = NAME_A;
  g_nodes[NODE_A].hash = NAME_A;
  g_nodes[NODE_A].next = NODE_B;
  g_nodes[NODE_B].name = NAME_B;
  g_nodes[NODE_B].hash = NAME_B;
  g_nodes[NODE_B].next = NODE_NUL;
  g_tbl0_head = NODE_A;
  g_tbl1_head = NODE_NUL;
  g_active_tbl = 0;
  g_resize_seq = 0;
  g_writer_mutating_next = 0;
  g_plain_pred_race_hit = 0;

__CPROVER_ASYNC_1:
  writer_resize_relink();

#ifdef MUTANT_PLAIN_INTERNED_PRED_READ
  if (g_writer_mutating_next) {
    g_plain_pred_race_hit = 1;
  }
  int next_val = g_nodes[NODE_A].next;
#else
  int next_val;
  ATOMIC_LOAD_ACQUIRE(next_val, g_nodes[NODE_A].next);
#endif
  assert(g_plain_pred_race_hit == 0);
  assert(next_val == NODE_B || next_val == NODE_NUL);
}

/* --- Scenario 3: Empty bucket in tbl0 while resize publishes NODE_NEW in tbl1 --- */
static void writer_resize_and_intern_new(void) {
  int seq = g_resize_seq;
  ATOMIC_STORE_RELEASE(g_resize_seq, seq + 1);
  FULL_BARRIER();
  g_nodes[NODE_NEW].name = NAME_NEW;
  g_nodes[NODE_NEW].hash = NAME_NEW;
  g_nodes[NODE_NEW].next = NODE_NUL;
  ATOMIC_STORE_RELEASE(g_tbl1_head, NODE_NEW);
  ATOMIC_STORE_RELEASE(g_active_tbl, 1);
  ATOMIC_STORE_RELEASE(g_resize_seq, seq + 2);
  ATOMIC_STORE_RELEASE(g_new_visible_in_tbl1, 1);
}

static void verify_empty_bucket_final_seq_check_pso(void) {
  g_nodes[NODE_NEW].name = NAME_UNINIT;
  g_nodes[NODE_NEW].hash = 0;
  g_nodes[NODE_NEW].next = NODE_NUL;
  g_tbl0_head = NODE_NUL;
  g_tbl1_head = NODE_NUL;
  g_active_tbl = 0;
  g_resize_seq = 0;
  g_new_visible_in_tbl1 = 0;
  g_existed_before_probe = 0;
  g_saw_uninit = 0;
  g_hit_cycle = 0;
  g_visited_twice = 0;

__CPROVER_ASYNC_1:
  writer_resize_and_intern_new();

  int res = symkey_lookup_lockfree(NAME_NEW);
  assert(g_saw_uninit == 0);
  if (g_existed_before_probe) {
    /* NODE_NEW was already published in tbl1 before head probe -> MISS is illegal. */
    assert(res != LOOKUP_MISS);
  }
}

int main(void) {
  int scenario = nondet_int();
  __CPROVER_assume(scenario >= 0 && scenario <= 3);

  if (scenario == 0) {
    verify_publish_release_pso();
  } else if (scenario == 1) {
    verify_resize_no_cycle_and_no_false_miss_pso();
  } else if (scenario == 2) {
    verify_interned_predicate_drf0_pso();
  } else {
    verify_empty_bucket_final_seq_check_pso();
  }
  return 0;
}
