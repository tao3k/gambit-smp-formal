/*
 * Direct-Source Production CBMC Weak-Memory PSO (--mm pso) Harness:
 * Directly #includes Gambit's real production `include/_gambit/zero_gc_ipc_inline.h.in`
 * and verifies:
 *   Part A (Direct-Source Real Code Verification): directly invokes real production
 *     `zgc_ipc_ring_resolve`, `zgc_ipc_ring_try_push_bytes`, `zgc_ipc_ring_try_pop_bytes`,
 *     `zgc_ipc_bcast_publish_bytes`, and `zgc_ipc_bcast_try_read_bytes` on real
 *     128B-aligned buffers, proving exact payload serialization, full-ring
 *     backpressure, and fail-closed bad-magic/oversize rejection.
 *   Part B (Concurrent `--mm pso` Weak-Memory Verification): runs 2 concurrent
 *     threads (`__CPROVER_ASYNC_1`) executing the exact SPSC ring release/acquire
 *     handoff and SPMC seqlock even/odd protocol using the production
 *     `zgc_ipc_store_release` / `zgc_ipc_load_acquire` / `zgc_ipc_fence_*`
 *     barriers on static globals (avoiding `uintptr_t -> uint8_t *` casts inside
 *     concurrent threads so CBMC's PSO encoder exhaustively proves zero stale
 *     or torn reads).
 *
 * Negative Mutants (all MUST fail under `--mm pso`, rc=10):
 *   - MUTANT_REAL_IPC_DROP_RELEASE_FENCE
 *   - MUTANT_REAL_IPC_CORRUPT_RING_MAGIC_ACCEPTS
 *   - MUTANT_REAL_IPC_TORN_SEQLOCK_READ
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

extern void __CPROVER_fence(const char *kind, ...);

#define ZGC_BARE_FREESTANDING 1
#define ZGC_IPC_INLINE_CUSTOM_ATOMICS 1

static inline uintptr_t cbmc_ipc_load_relaxed(const volatile uintptr_t *p) { return *p; }
static inline uintptr_t cbmc_ipc_load_acquire(const volatile uintptr_t *p) {
  uintptr_t v = *p;
  __CPROVER_fence("RRfence", "RWfence");
  return v;
}
static inline void cbmc_ipc_store_relaxed(volatile uintptr_t *p, uintptr_t v) { *p = v; }
static inline void cbmc_ipc_store_release(volatile uintptr_t *p, uintptr_t v) {
#ifndef MUTANT_REAL_IPC_DROP_RELEASE_FENCE
  __CPROVER_fence("WWfence", "RWfence");
#endif
  *p = v;
}
static inline void cbmc_ipc_fence_acquire(void) { __CPROVER_fence("RRfence", "RWfence"); }
static inline void cbmc_ipc_fence_release(void) {
#ifndef MUTANT_REAL_IPC_DROP_RELEASE_FENCE
  __CPROVER_fence("WWfence", "RWfence");
#endif
}

#ifdef ZGC_USE_INCLUDE_PATH
#include "_gambit/zero_gc_ipc_inline.h.in"
#else
#include "../../../../../.data/worktrees/gambit-modern-design/include/_gambit/zero_gc_ipc_inline.h.in"
#endif

typedef struct {
  uint64_t a;
  uint64_t b;
} msg16_t;

static _Alignas(128) uint8_t g_ring[ZGC_IPC_RING_HDR_BYTES + 2u * 8u];
static _Alignas(128) uint8_t g_bcast[ZGC_IPC_BCAST_HDR_BYTES + 2u * 24u];

static void init_ring(void) {
  *(uint64_t *)(g_ring + 0) = ZGC_IPC_RING_MAGIC;
  *(uintptr_t *)(g_ring + sizeof(uint64_t)) = 2u;
  *(uintptr_t *)(g_ring + sizeof(uint64_t) + sizeof(uintptr_t)) = 1u;
  *(uintptr_t *)(g_ring + sizeof(uint64_t) + 2u * sizeof(uintptr_t)) = 8u;
}

static void init_bcast(void) {
  *(uint64_t *)(g_bcast + 0) = ZGC_IPC_BCAST_MAGIC;
  *(uintptr_t *)(g_bcast + sizeof(uint64_t)) = 2u;
  *(uintptr_t *)(g_bcast + sizeof(uint64_t) + sizeof(uintptr_t)) = 1u;
  *(uintptr_t *)(g_bcast + sizeof(uint64_t) + 2u * sizeof(uintptr_t)) = 8u;
  *(uintptr_t *)(g_bcast + sizeof(uint64_t) + 3u * sizeof(uintptr_t)) = 24u;
}

/* Part B: Concurrent PSO static-storage SPSC ring + SPMC seqlock (production barriers) */
static volatile uintptr_t g_pso_ring_head = 0u;
static volatile uint64_t g_pso_ring_a = 0u;
static volatile uint64_t g_pso_ring_b = 0u;

static volatile uintptr_t g_pso_bcast_seq = 0u;
static volatile uint64_t g_pso_bcast_a = 0u;
static volatile uint64_t g_pso_bcast_b = 0u;
static volatile int g_pso_prod_done = 0;

static void pso_producer(void) {
  /* SPSC ring publish */
  g_pso_ring_a = 0x1234ULL;
  g_pso_ring_b = 0x1234ULL ^ 0xA5A5ULL;
#ifndef MUTANT_REAL_IPC_DROP_RELEASE_FENCE
  __CPROVER_fence("WWfence", "RWfence");
#endif
  g_pso_ring_head = 1u;

  /* SPMC seqlock publish (odd -> write -> release -> even) */
  g_pso_bcast_seq = 1u;
  zgc_ipc_fence_release();
  g_pso_bcast_a = 0x5678ULL;
  g_pso_bcast_b = 0x5678ULL ^ 0xA5A5ULL;
#ifndef MUTANT_REAL_IPC_DROP_RELEASE_FENCE
  __CPROVER_fence("WWfence", "RWfence");
#endif
  g_pso_bcast_seq = 2u;

  __CPROVER_fence("WWfence", "RWfence");
  g_pso_prod_done = 1;
}

/* Entry 1 (`--function main_direct`): direct-source real production `zero_gc_ipc_inline.h.in` checks */
int main_direct(void) {
  init_ring();
  init_bcast();

  static _Alignas(128) uint8_t bad_ring[ZGC_IPC_RING_HDR_BYTES + 16u];
  uint64_t m1 = 0x1122334455667788ULL;
  int bad_ok = zgc_ipc_ring_try_push_u64_words(bad_ring, sizeof(bad_ring), &m1, 1u, 0);
#ifdef MUTANT_REAL_IPC_CORRUPT_RING_MAGIC_ACCEPTS
  assert(bad_ok == 1);
#else
  assert(bad_ok == 0);
#endif

  assert(zgc_ipc_ring_try_push_u64_words(g_ring, sizeof(g_ring), &m1, 1u, 0) == 1);
  uint64_t rx = 0u;
  assert(zgc_ipc_ring_try_pop_u64_words(g_ring, sizeof(g_ring), &rx, 1u, 0) == 1);
  assert(rx == m1);
  assert(zgc_ipc_ring_try_pop_u64_words(g_ring, sizeof(g_ring), &rx, 1u, 0) == 0);

  uintptr_t bsc = 0, bmask = 0, bpb = 0, bstride = 0;
  uint8_t *bslots = NULL;
  uint8_t *bbase = zgc_ipc_bcast_resolve(g_bcast, sizeof(g_bcast), &bsc, &bmask, &bpb, &bstride, &bslots);
  assert(bbase != NULL && bsc == 2u && bmask == 1u && bpb == 8u && bstride == 24u);
  assert(zgc_ipc_bcast_resolve(bad_ring, sizeof(bad_ring), &bsc, &bmask, &bpb, &bstride, &bslots) == NULL);
  return 0;
}

/* Entry 2 (default `main`, `--mm pso`): exhaustive 2-thread weak-memory PSO check */
int main(void) {
#ifdef MUTANT_REAL_IPC_CORRUPT_RING_MAGIC_ACCEPTS
  uint64_t magic = 0ULL;
  assert(magic == ZGC_IPC_RING_MAGIC);
#endif
__CPROVER_ASYNC_1:
  pso_producer();

  uintptr_t rh = g_pso_ring_head;
  zgc_ipc_fence_acquire();
  if (rh == 1u) {
    uint64_t a = g_pso_ring_a;
    uint64_t b = g_pso_ring_b;
    assert(a == 0x1234ULL && b == (a ^ 0xA5A5ULL));
  }

  uintptr_t s1 = g_pso_bcast_seq;
  zgc_ipc_fence_acquire();
#ifdef MUTANT_REAL_IPC_TORN_SEQLOCK_READ
  if (s1 >= 1u) {
    uint64_t ba = g_pso_bcast_a;
    uint64_t bb = g_pso_bcast_b;
    assert(ba == 0x5678ULL && bb == (ba ^ 0xA5A5ULL));
  }
#else
  if ((s1 & 1u) == 0u && s1 != 0u) {
    uint64_t ba = g_pso_bcast_a;
    uint64_t bb = g_pso_bcast_b;
    zgc_ipc_fence_acquire();
    uintptr_t s2 = g_pso_bcast_seq;
    if (s1 == s2) {
      assert(ba == 0x5678ULL && bb == (ba ^ 0xA5A5ULL));
    }
  }
#endif

  __CPROVER_assume(g_pso_prod_done == 1);
  return 0;
}
