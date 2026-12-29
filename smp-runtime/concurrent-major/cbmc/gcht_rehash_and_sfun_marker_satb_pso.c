/*
 * CBMC PSO Verification: Concurrent GC Hash-Table In-Situ Rehash & C-to-Scheme
 * Stack-Marker Invalidation under Concurrent SATB Major GC.
 *
 * Models the exact weak-memory and SATB protocols implemented in:
 *   - lib/_mem/wills-and-weak-tables.inc.c (gc_hash_table_rehash_in_situ + GCHT_REHASH_STORE_SLOT)
 *   - lib/_mem/hash-table-ops.inc.c (gc_hash_table_rehash_barriered_ps)
 *   - lib/_c_intf/c-to-scm-wide-strings.inc (___kill_sfun_stack_marker + ___GC_STORE_SLOT)
 *   - lib/_mem/concurrent-satb-mark.inc.c (major_scan_slot)
 *
 * Proves under CPROVER PSO (--mm pso) that:
 *   1. When a mutator relocates a freshly-initialized heap value during
 *      gc_hash_table_rehash_in_situ after ___gc_satb_barrier_range and stores
 *      via release ordering (GCHT_REHASH_STORE_SLOT), a concurrent Major GC
 *      marker scanning with acquire load NEVER observes an uninitialized
 *      object payload and NEVER loses any pre-rehash live value.
 *   2. When ___kill_sfun_stack_marker overwrites marker[0] with #f via
 *      ___GC_STORE_SLOT during active SATB marking, the pre-existing closure
 *      reference is shaded into the SATB buffer before being cleared, so it
 *      is NEVER lost even if major_scan_slot observes #f.
 *
 * Negative Mutants (must fail with exit=10 under --mm pso):
 *   -DMUTANT_SKIP_SATB_BEFORE_KILL_MARKER
 *   -DMUTANT_REHASH_NO_RELEASE_STORE
 *   -DMUTANT_SKIP_REHASH_SATB_RANGE
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

static inline void store_release(volatile int *p, int v) {
  fence_release();
  *p = v;
}

static inline void store_relaxed(volatile int *p, int v) {
  *p = v;
}

static inline int load_acquire(volatile int *p) {
  int v = *p;
  fence_acquire();
  return v;
}

/* --- Sub-model A: gc_hash_table_rehash_in_situ vs major_scan_slot --- */

/* Heap objects: id=1 (pre-rehash live value), id=2 (freshly-allocated moved value) */
static volatile int obj2_payload = 0;
static volatile int ht_slot0 = 1; /* pre-rehash holds obj 1 */
static volatile int ht_slot1 = 0; /* destination slot during in-situ rehash */
static volatile int satb_marked_obj1 = 0;
static volatile int major_marked_obj1 = 0;
static volatile int major_observed_bad_obj2 = 0;

static void *mutator_rehash_thread(void *arg) {
  (void)arg;
  /* 1. Pre-rehash SATB range barrier (gc_hash_table_rehash_barriered_ps). */
#ifndef MUTANT_SKIP_REHASH_SATB_RANGE
  {
    int old0 = ht_slot0;
    if (old0 == 1) {
      store_release(&satb_marked_obj1, 1);
    }
  }
#endif

  /* 2. Initialize fresh heap object 2 right before slot publication. */
  obj2_payload = 777;

  /* 3. In-situ rehash moves old slot0 (obj1) to slot1 and publishes obj2 in slot0. */
  store_relaxed(&ht_slot0, 0); /* temporarily cleared to UNUSED during move */
#ifdef MUTANT_REHASH_NO_RELEASE_STORE
  store_relaxed(&ht_slot0, 2);
#else
  /* GCHT_REHASH_STORE_SLOT: release store for MEM_ALLOCATED pointer. */
  store_release(&ht_slot0, 2);
#endif
  store_release(&ht_slot1, 1);
  return 0;
}

static void *marker_rehash_thread(void *arg) {
  (void)arg;
  /* Concurrent Major GC scans slot1 first, then slot0 (worst-case scan order). */
  int v1 = load_acquire(&ht_slot1);
  if (v1 == 1) {
    major_marked_obj1 = 1;
  }
  int v0 = load_acquire(&ht_slot0);
  if (v0 == 1) {
    major_marked_obj1 = 1;
  } else if (v0 == 2) {
    if (obj2_payload != 777) {
      major_observed_bad_obj2 = 1;
    }
  }
  return 0;
}

/* --- Sub-model B: ___kill_sfun_stack_marker vs major_scan_slot --- */

static volatile int marker_slot0 = 10; /* holds live c-define Scheme closure */
static volatile int satb_marked_closure = 0;
static volatile int major_marked_closure = 0;
static volatile int done_kill = 0;

static void *mutator_kill_sfun_marker_thread(void *arg) {
  (void)arg;
  /* ___kill_sfun_stack_marker: ___GC_STORE_SLOT shades old value before clearing. */
#ifndef MUTANT_SKIP_SATB_BEFORE_KILL_MARKER
  {
    int old = marker_slot0;
    if (old == 10) {
      store_release(&satb_marked_closure, 1);
    }
  }
#endif
  store_relaxed(&marker_slot0, 0); /* overwrite with ___FAL */
  /* Reach STW Remark safepoint (flushes local SATB buffer to coordinator). */
  store_release(&done_kill, 1);
  return 0;
}

static void *marker_sfun_thread(void *arg) {
  (void)arg;
  int v = load_acquire(&marker_slot0);
  if (v == 10) {
    major_marked_closure = 1;
  }
  return 0;
}

int main(void) {
  __CPROVER_ASYNC_1: mutator_rehash_thread(0);
  __CPROVER_ASYNC_2: marker_rehash_thread(0);
  __CPROVER_ASYNC_3: mutator_kill_sfun_marker_thread(0);
  __CPROVER_ASYNC_4: marker_sfun_thread(0);

  /* Post-concurrent-phase STW Remark drains SATB buffers. */
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  /* Wait until both rehash and marker_kill completed in a complete trace. */
  if (load_acquire(&ht_slot1) == 1 && load_acquire(&ht_slot0) == 2) {
    /* Property 1: major_scan_slot NEVER observes uninitialized obj2 payload. */
    assert(!major_observed_bad_obj2);

    /* Property 2: pre-rehash live obj1 is NEVER lost (marked by scan OR SATB). */
    assert(major_marked_obj1 || load_acquire(&satb_marked_obj1));
  }

  if (load_acquire(&done_kill) == 1) {
    /* Property 3: live c-define closure in marker[0] is NEVER lost under SATB. */
    assert(major_marked_closure || load_acquire(&satb_marked_closure));
  }

  return 0;
}
