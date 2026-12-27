/*
 * CBMC Weak-Memory (PSO) Formal Verification Harness:
 *   Safe Heap-Slot Pointer Publication (`___GC_STORE_SLOT`):
 *   Models a mutator allocating a boxed Scheme object (plain stores to header
 *   and payload) and publishing its pointer into a shared vector slot while a
 *   concurrent reader core loads the slot and dereferences header + payload.
 *
 *   Under PSO/ARM64 weak memory, a plain relaxed store to the shared slot can
 *   reorder ahead of the header/payload initialization stores, causing a reader
 *   to observe a partially constructed object (type confusion on header tag or
 *   uninitialized payload). Release ordering (`___WORD_STORE_RELEASE` / stlr)
 *   for heap-allocated values eliminates this hazard.
 *
 * Safe verification:
 *   cbmc --mm pso --bounds-check --signed-overflow-check --unwind 4 \
 *     generational-gc/generational-nursery/cbmc/safe_heap_slot_publication_pso.c
 *
 * Mutation-killing checks (each MUST fail with exit code 10):
 *   -DMUTANT_RELAXED_STORE_PUBLICATION
 *   -DMUTANT_PUBLISH_BEFORE_HEADER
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

#define BOX_HDR_TAG 0x4201
#define BOX_PAYLOAD 777

static int g_box_hdr = 0;
static int g_box_val = 0;
static int g_shared_slot = 0; /* 0 = null, 1 = pointer to g_box */

static int g_reader_saw_ptr = 0;
static int g_reader_hdr = 0;
static int g_reader_val = 0;

static void writer_thread(void) {
#ifdef MUTANT_PUBLISH_BEFORE_HEADER
  /* Buggy: publishes pointer before initializing object header. */
  g_box_val = BOX_PAYLOAD;
  fence_release();
  g_shared_slot = 1;
  g_box_hdr = BOX_HDR_TAG;
#else
  /* Fresh nursery allocation: plain stores to header and payload. */
  g_box_hdr = BOX_HDR_TAG;
  g_box_val = BOX_PAYLOAD;

  /* ___GC_STORE_SLOT: release store when ___MEM_ALLOCATED(val). */
#ifndef MUTANT_RELAXED_STORE_PUBLICATION
  fence_release();
#endif
  g_shared_slot = 1;
#endif
}

static void reader_thread(void) {
  int ptr = g_shared_slot;
  if (ptr == 1) {
    /* Hardware address dependency on ARM64 / acquire ordering in CBMC PSO. */
    fence_acquire();
    g_reader_saw_ptr = 1;
    g_reader_hdr = g_box_hdr;
    g_reader_val = g_box_val;
  }
}

int main(void) {
__CPROVER_ASYNC_1:
  writer_thread();

  reader_thread();

  if (g_reader_saw_ptr) {
    /* Reader MUST NEVER observe an uninitialized header tag or payload. */
    assert(g_reader_hdr == BOX_HDR_TAG);
    assert(g_reader_val == BOX_PAYLOAD);
  }
  return 0;
}
