/*
 * CBMC Weak-Memory (PSO) Formal Verification Harness:
 *   C-Side Concurrent Scheme Slot Stores vs Concurrent SATB `major_scan_slot`:
 *   Models two real C runtime mutation sites that run concurrently with
 *   Concurrent SATB marking (`major_scan_slot`):
 *     1. `___raise_high_level_interrupt_pstate` / `___get_next_high_level_interrupt_pstate`
 *        mutating `___PROCESSOR_INTERRUPTS_HEAD/TAIL_FIELD(ps)` with
 *        `___GC_WRITE_BARRIER` (SATB shade of overwritten pointer) BEFORE
 *        `___WORD_STORE_RELAXED`.
 *     2. `___os_port_encode_chars` / `___os_port_decode_chars` mutating fixnum
 *        port cursor slots atomically while `major_scan_slot` reads slots with
 *        `___WORD_LOAD_ACQUIRE`.
 *
 * Safe verification:
 *   cbmc --mm pso --bounds-check --signed-overflow-check --unwind 4 \
 *     modern-design/concurrent-major/cbmc/satb_concurrent_slot_store_pso.c
 *
 * Mutation-killing checks (each MUST fail with exit code 10):
 *   -DMUTANT_SKIP_SATB_ON_INTR_QUEUE
 *   -DMUTANT_NON_ATOMIC_SLOT_TEAR
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);

static inline void fence_release(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static inline void fence_acquire(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

/* Snapshot object 100 is initially stored in ps->interrupts_head at Initial Mark. */
#define OBJ_OLD_INTR 100
#define OBJ_NEW_INTR 200

static int g_intr_head = OBJ_OLD_INTR;
static int g_satb_shaded_old = 0;
static int g_marker_saw_old = 0;
static int g_mutator_done = 0;
static int g_marker_done = 0;

/* Port fixnum field (encoded as two halves when torn by non-atomic write mutant). */
static uint32_t g_port_lo = 0x0001u;
static uint32_t g_port_hi = 0x0001u;
static int g_port_torn_observed = 0;

static void c_mutator_thread(void) {
  /* 1. Overwrite interrupts_head from OBJ_OLD_INTR -> OBJ_NEW_INTR under SATB. */
  int old_val = g_intr_head;
#ifndef MUTANT_SKIP_SATB_ON_INTR_QUEUE
  if (old_val == OBJ_OLD_INTR) {
    g_satb_shaded_old = 1;
    fence_release();
  }
#endif
  __CPROVER_atomic_begin();
  g_intr_head = OBJ_NEW_INTR;
  __CPROVER_atomic_end();

  /* 2. Update port cursor field atomically (___WORD_STORE_RELAXED). */
#ifdef MUTANT_NON_ATOMIC_SLOT_TEAR
  g_port_lo = 0x0002u;
  g_port_hi = 0x0002u;
#else
  __CPROVER_atomic_begin();
  g_port_lo = 0x0002u;
  g_port_hi = 0x0002u;
  __CPROVER_atomic_end();
#endif

  fence_release();
  g_mutator_done = 1;
}

static void satb_marker_thread(void) {
  int seen;
  uint32_t lo, hi;

  /* Concurrent major_scan_slot reads interrupts_head atomically. */
  __CPROVER_atomic_begin();
  seen = g_intr_head;
  __CPROVER_atomic_end();
  fence_acquire();
  if (seen == OBJ_OLD_INTR)
    g_marker_saw_old = 1;

  /* Concurrent major_scan_slot reads port field atomically. */
  __CPROVER_atomic_begin();
  lo = g_port_lo;
  hi = g_port_hi;
  __CPROVER_atomic_end();
  if (lo != hi)
    g_port_torn_observed = 1;

  fence_release();
  g_marker_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  c_mutator_thread();

  satb_marker_thread();

  if (g_mutator_done && g_marker_done) {
    fence_acquire();
    /* Yuasa SATB invariant: snapshotted OBJ_OLD_INTR must be marked either
     * directly by major_scan_slot OR via the C mutator's SATB write barrier. */
    assert(g_marker_saw_old || g_satb_shaded_old);
    /* DRF-0 atomic slot store invariant: marker never observes a torn word. */
    assert(!g_port_torn_observed);
  }
  return 0;
}
