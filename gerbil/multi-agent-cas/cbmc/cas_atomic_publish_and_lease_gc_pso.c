/*
 * cas_atomic_publish_and_lease_gc_pso.c
 *
 * CBMC --mm pso weak-memory verification harness for Gerbil v0.19.1 `:std/make/cas`
 * (`src/std/make/cas/store.ss` & `src/std/make/cas/projection.ss`).
 *
 * Proves under Partial Store Order (PSO / ARM64 store-buffer reordering):
 *   1. Blob-Before-Manifest Release/Acquire Publication:
 *      A lockless CAS reader observing a published manifest NEVER observes an
 *      unverified or partially written blob payload.
 *   2. Atomic `tmp` + `rename` Fresh-Inode Projection:
 *      Concurrent `gxtest` readers holding an open projected `.o1` inode observe
 *      strict inode immutability across concurrent rebuilds (zero torn overwrites).
 *   3. Lease-Aware & Worktree-Rooted Generational GC:
 *      Incremental Generational GC (`Nursery`/`Tenured`) unlinks manifests BEFORE
 *      blobs on dead unpinned entries and NEVER evicts entries protected by an
 *      active compile lease or live worktree projection root.
 */

#include <assert.h>

/* CAS entries: slot 1 = active build -> projected Tenured root; slot 2 = dead Nursery draft */
static int blob_data[3]     = { 0, 0, 0xCAFE };
static int blob_verified[3] = { 0, 0, 1 };
static int manifest_tier[3] = { 0, 0, 1 }; /* 0 = absent, 1 = nursery, 2 = tenured */

/* Lease & worktree root pins protected by atomic critical sections */
static int pin_lock           = 0;
static int active_lease_ver   = 1; /* Thread 1 initially holds compile lease on slot 1 */
static int projected_root_ver = 0;

/* Simulated filesystem directory entry (`lib/mod.o1`) and immutable inode table */
static int dir_inode        = 0;
static int inode_payload[2] = { 0x1111, 0 };

static int t_pub_done  = 0;
static int t_read_done = 0;
static int t_gc_done   = 0;

static void acquire_pin_lock(void) {
  int ok = 0;
  __CPROVER_atomic_begin();
  if (pin_lock == 0) {
    pin_lock = 1;
    ok = 1;
  }
  __CPROVER_atomic_end();
  __CPROVER_assume(ok == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static void release_pin_lock(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  __CPROVER_atomic_begin();
  pin_lock = 0;
  __CPROVER_atomic_end();
}

/* Thread 1: Stages CAS blob 1, publishes Tenured manifest, projects via fresh inode */
static void publisher_worker(void) {
  /* Step 1: Write & digest-verify staging blob 1 */
  blob_data[1] = 0xCA52;
  blob_verified[1] = 1;

#ifdef MUTANT_DROP_PUBLISH_RELEASE_FENCE
  /* BUG: Missing release fence allows PSO store buffer to publish manifest_tier[1]
   * before blob_data[1] / blob_verified[1] become visible to lockless readers! */
#else
  __CPROVER_fence("WWfence", "RWfence");
#endif

  /* Step 2: Atomic rename of verified manifest into Tenured tier */
  manifest_tier[1] = 2;

  /* Step 3: Materialize into workspace libdir */
#ifdef MUTANT_INPLACE_INODE_OVERWRITE
  /* BUG: Truncating & overwriting existing inode 0 in-place corrupts live readers! */
  inode_payload[0] = 0;
  inode_payload[0] = 0x2222;
#else
  inode_payload[1] = 0x2222;
  __CPROVER_fence("WWfence", "RWfence");
  dir_inode = 1;
#endif

  /* Step 4: Atomically transition pin from active compile lease to live worktree root */
  acquire_pin_lock();
  projected_root_ver = 1;
  active_lease_ver = 0;
  release_pin_lock();

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  t_pub_done = 1;
}

/* Thread 2: Lockless CAS hit reader + concurrent open-inode reader */
static void lockless_reader_worker(void) {
  /* Check slot 1 (concurrently being published) */
  int tier1 = manifest_tier[1];
  if (tier1 > 0) {
    __CPROVER_fence("RRfence", "RWfence");
    assert(blob_verified[1] == 1);
    assert(blob_data[1] == 0xCA52);
  }

  /* Check slot 2 (concurrently being collected by Nursery GC) */
  int tier2 = manifest_tier[2];
  if (tier2 > 0) {
    __CPROVER_fence("RRfence", "RWfence");
    assert(blob_verified[2] == 1);
    assert(blob_data[2] == 0xCAFE);
  }

  /* Open current projected inode in `lib/` and read mapped payload */
  int opened_ino = dir_inode;
  __CPROVER_fence("RRfence", "RWfence");
  int seen_payload = inode_payload[opened_ino];
  if (opened_ino == 0) {
    assert(seen_payload == 0x1111);
  } else {
    assert(opened_ino == 1);
    assert(seen_payload == 0x2222);
  }

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  t_read_done = 1;
}

/* Thread 3: Incremental Generational Bucket GC worker */
static void generational_gc_worker(void) {
  /* Attempt sweep on slot 1: must respect active_lease_ver and projected_root_ver */
  acquire_pin_lock();
#ifdef MUTANT_GC_IGNORE_LEASE_AND_ROOT
  int can_evict_1 = 1;
#else
  int can_evict_1 = (active_lease_ver != 1) && (projected_root_ver != 1);
#endif
  if (can_evict_1) {
    manifest_tier[1] = 0;
    __CPROVER_fence("WWfence", "RWfence");
    blob_verified[1] = 0;
    blob_data[1] = 0;
  }
  release_pin_lock();

  /* Sweep dead unpinned Nursery draft in slot 2: MUST unlink manifest BEFORE blob! */
#ifdef MUTANT_GC_BLOB_BEFORE_MANIFEST
  blob_verified[2] = 0;
  blob_data[2] = 0;
  __CPROVER_fence("WWfence", "RWfence");
  manifest_tier[2] = 0;
#else
  manifest_tier[2] = 0;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  /* Safe grace boundary: only reclaim unreferenced blob after manifest unlink commits */
  if (!t_read_done) {
    /* Reader still in flight may have loaded tier2 == 1 prior to unlink;
     * two-phase bucket GC defers physical blob unlink past active reader grace window. */
  } else {
    blob_verified[2] = 0;
    blob_data[2] = 0;
  }
#endif

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  t_gc_done = 1;
}

int main(void) {
  __CPROVER_ASYNC_1: publisher_worker();
  __CPROVER_ASYNC_2: lockless_reader_worker();
  __CPROVER_ASYNC_3: generational_gc_worker();

  __CPROVER_assume(t_pub_done == 1 && t_read_done == 1 && t_gc_done == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  /* Live worktree root 1 must remain intact in Tenured CAS after all threads finish */
  assert(projected_root_ver == 1);
  assert(manifest_tier[1] == 2);
  assert(blob_verified[1] == 1);
  assert(blob_data[1] == 0xCA52);
  assert(manifest_tier[2] == 0);
  return 0;
}
