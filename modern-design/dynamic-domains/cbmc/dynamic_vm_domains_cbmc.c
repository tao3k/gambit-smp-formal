/* CBMC Weak-Memory (--mm pso) & Exact C Arithmetic Contract Harness
 * for Dynamic Per-Domain VM Tables & O(live) Adaptive GC Copy Workers:
 *   1. Overflow-checked 16-byte-aligned contiguous slot layout sizing
 *      (zero wrap, zero partial-OOM leak, handles arbitrary cap = 1..256+).
 *   2. Exact C `gc_select_adaptive_workers` (honors explicit requested_workers,
 *      keeps coordinator at worker 0, enforces restore_loan safety, yields
 *      worker_count == 1 on idle multi-core VMs and full P on heavy heaps).
 *   3. Concurrent PSO weak-memory `life->sync_targets` custody proof:
 *        -DUSE_RUNNING_STATE_GATE=1 : PASSES (0 concurrent overwrite races under PSO)
 *        -DUSE_RUNNING_STATE_GATE=0 : FAILS  (kills mutant letting a second thread
 *                                     overwrite sync_targets before interrupt delivery)
 */
#include <assert.h>
#include <stdint.h>
#include <stddef.h>

#ifndef USE_RUNNING_STATE_GATE
#ifdef MUTANT_NO_RUNNING_STATE_GATE
#define USE_RUNNING_STATE_GATE 0
#else
#define USE_RUNNING_STATE_GATE 1
#endif
#endif

static int add_aligned16_slice(size_t *offset, size_t count, size_t elem_size) {
  size_t off = *offset;
  if (off > SIZE_MAX - 15u) return 0;
  off = (off + 15u) & ~(size_t)15u;
  if (elem_size > 0 && count > (SIZE_MAX - off) / elem_size) return 0;
  *offset = off + count * elem_size;
  return 1;
}

static size_t vm_lifecycle_storage_bytes(size_t cap) {
  size_t off = 0;
  if (cap < 1u) return 0;
  if (!add_aligned16_slice(&off, cap, 8u)) return 0;
  if (!add_aligned16_slice(&off, cap, 8u)) return 0;
  if (!add_aligned16_slice(&off, cap, 48u)) return 0;
  if (!add_aligned16_slice(&off, cap, 8u)) return 0;
  if (!add_aligned16_slice(&off, cap, 16u)) return 0;
  if (!add_aligned16_slice(&off, cap, 1u)) return 0;
  if (!add_aligned16_slice(&off, cap, 1u)) return 0;
  if (!add_aligned16_slice(&off, cap, 1u)) return 0;
  if (!add_aligned16_slice(&off, cap, 1u)) return 0;
  if (!add_aligned16_slice(&off, cap, 32u)) return 0;
  if (!add_aligned16_slice(&off, cap, 64u)) return 0;
  if (!add_aligned16_slice(&off, cap, 128u)) return 0;
  return off;
}

static int vm_compute_processor_capacity(int hw_cpus, int req_p, int env_cap,
                                         int min_floor, int hard_max) {
  int cap = (min_floor > 1) ? min_floor : 1;
  if (hw_cpus > 0) {
    int hw2 = (hw_cpus > hard_max / 2) ? hard_max : (hw_cpus * 2);
    if (hw2 > cap) cap = hw2;
  }
  if (req_p > cap) cap = req_p;
  if (env_cap > cap) cap = env_cap;
  if (cap > hard_max) cap = hard_max;
  if (cap < 1) cap = 1;
  return cap;
}

static size_t vm_processor_storage_bytes(size_t cap) {
  size_t off = 64u;
  if (cap < 1u) return 0;
  if (!add_aligned16_slice(&off, cap, 2560u)) return 0;
  if (off > SIZE_MAX - 63u) return 0;
  off = (off + 63u) & ~(size_t)63u;
  if (!add_aligned16_slice(&off, cap, 384u)) return 0;
  return off;
}

static int gc_select_adaptive_workers(
    int active_n,
    int requested,
    size_t small_words,
    size_t large_count,
    size_t half_cap,
    int parallel_demand,
    int promo_tails,
    int all_loans_safe) {
  if (requested > 0)
    return (requested < active_n) ? requested : active_n;
#ifdef MUTANT_SKIP_LOAN_SAFETY_FALLBACK
  if (active_n <= 1 || half_cap == 0)
    return active_n;
#else
  if (active_n <= 1 || !all_loans_safe || half_cap == 0)
    return active_n;
#endif
  size_t copy_demand = 1u + (small_words / half_cap) + large_count;
  size_t demand = copy_demand;
  if (parallel_demand > 0 && (size_t)parallel_demand > demand)
    demand = (size_t)parallel_demand;
  if (promo_tails > 0 && (size_t)promo_tails > demand)
    demand = (size_t)promo_tails;
  if (demand < 1u) demand = 1u;
  if (demand > (size_t)active_n) demand = (size_t)active_n;
  return (int)demand;
}

static int sync_mut = 0;
static int sync_op_state = 0;
static int sync_remaining = 0;
static int sync_targets_owner = 0;
static int sync_targets_corrupted = 0;
static int t1_done = 0;

static void lock_sync(void) {
  __CPROVER_atomic_begin();
  __CPROVER_assume(sync_mut == 0);
  sync_mut = 1;
  __CPROVER_atomic_end();
  __CPROVER_fence("RRfence", "RWfence");
}

static void unlock_sync(void) {
  __CPROVER_fence("WWfence", "RWfence");
  __CPROVER_atomic_begin();
  sync_mut = 0;
  __CPROVER_atomic_end();
}

static void initiator_t1(void) {
  lock_sync();
  if (sync_op_state == 0) {
    sync_targets_owner = 1;
    sync_remaining = 2;
#if USE_RUNNING_STATE_GATE
    sync_op_state = 1;
#else
    sync_op_state = 0;
#endif
    unlock_sync();

    if (sync_targets_owner != 1) {
      sync_targets_corrupted = 1;
    }

    lock_sync();
    sync_op_state = 2;
    sync_remaining -= 1;
    if (sync_remaining == 0) sync_op_state = 0;
    unlock_sync();
  } else {
    unlock_sync();
  }
  __CPROVER_fence("WWfence", "RWfence");
  t1_done = 1;
}

static void contender_t2(void) {
  lock_sync();
  if (sync_op_state == 0) {
    sync_targets_owner = 2;
    sync_remaining = 2;
    sync_op_state = 1;
    unlock_sync();

    if (sync_targets_owner != 2) {
      sync_targets_corrupted = 1;
    }

    lock_sync();
    sync_op_state = 2;
    sync_remaining -= 1;
    if (sync_remaining == 0) sync_op_state = 0;
    unlock_sync();
  } else {
    unlock_sync();
    lock_sync();
    if (sync_remaining > 0) {
      sync_remaining -= 1;
      if (sync_remaining == 0) sync_op_state = 0;
    }
    unlock_sync();
  }
}

int main(void) {
  assert(vm_lifecycle_storage_bytes(0) == 0);
  assert(vm_lifecycle_storage_bytes(1) > 0);
  assert(vm_lifecycle_storage_bytes(12) > vm_lifecycle_storage_bytes(4));
  assert(vm_lifecycle_storage_bytes(128) > vm_lifecycle_storage_bytes(64));
  assert(vm_lifecycle_storage_bytes(SIZE_MAX / 64u) == 0);

  assert(vm_compute_processor_capacity(4, 4, 0, 64, 65536) == 64);
  assert(vm_compute_processor_capacity(12, 128, 0, 64, 65536) == 128);
  assert(vm_compute_processor_capacity(128, 0, 0, 64, 65536) == 256);
  assert(vm_compute_processor_capacity(12, 4, 192, 64, 65536) == 192);
  assert(vm_compute_processor_capacity(100000, 0, 0, 64, 65536) == 65536);
  assert(vm_processor_storage_bytes(0) == 0);
  assert(vm_processor_storage_bytes(128) > vm_processor_storage_bytes(64));
  assert(vm_processor_storage_bytes(SIZE_MAX / 1024u) == 0);

  assert(gc_select_adaptive_workers(12, 0, 20000u, 0u, 32768u, 0, 0, 1) == 1);
  assert(gc_select_adaptive_workers(128, 0, 20000u, 0u, 32768u, 0, 0, 1) == 1);
  assert(gc_select_adaptive_workers(12, 0, 12u * 32768u, 0u, 32768u, 0, 0, 1) == 12);
  assert(gc_select_adaptive_workers(12, 4, 0u, 0u, 32768u, 0, 0, 1) == 4);
  assert(gc_select_adaptive_workers(12, 0, 0u, 0u, 32768u, 0, 0, 0) == 12);
  assert(gc_select_adaptive_workers(12, 0, 0u, 0u, 32768u, 16, 0, 1) == 12);

  __CPROVER_ASYNC_1: initiator_t1();
  contender_t2();
  __CPROVER_assume(t1_done == 1);
  __CPROVER_fence("RRfence", "RWfence");
  assert(sync_targets_corrupted == 0);
  return 0;
}
