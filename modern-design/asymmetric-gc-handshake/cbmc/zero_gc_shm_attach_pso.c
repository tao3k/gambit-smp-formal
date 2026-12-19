/*
 * CBMC Weak-Memory PSO (--mm pso) Harness for External SHM Region Attach Custody.
 *
 * Models cross-process shared-memory ring/slab header initialization, release/acquire
 * magic handshake, bounds/alignment validation, concurrent operation pinning, and
 * safe detach/unmap coordination under Partial Store Order (PSO).
 *
 * Positive check:
 *   cbmc --mm pso --unwind 6 zero_gc_shm_attach_pso.c
 *
 * Calibrated mutants (every mutant must fail with exit code 10):
 *   -DMUTANT_SHM_DROP_PUBLISH_FENCE   (creator publishes magic before header stores)
 *   -DMUTANT_SHM_SKIP_ALIGN_CHECK     (attacher accepts unaligned base)
 *   -DMUTANT_SHM_SKIP_SIZE_CHECK      (attacher accepts undersized mapping)
 *   -DMUTANT_SHM_SKIP_ABI_CHECK       (attacher accepts mismatched ABI version)
 *   -DMUTANT_SHM_PIN_AFTER_DETACH     (operation pins after DETACHED bit set)
 *   -DMUTANT_SHM_UNMAP_WHILE_PINNED   (caller unmaps before active_pins reaches 0)
 */

#include <stdint.h>
#include <stddef.h>
#include <assert.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern uint32_t nondet_u32(void);

#define SHM_MAGIC_READY  0x5A474353u
#define SHM_ABI_V1       1u
#define SHM_HDR_BYTES    192u
#define SHM_SLOTS        8u
#define SHM_STRIDE       64u
#define SHM_MIN_BYTES    (SHM_HDR_BYTES + SHM_SLOTS * SHM_STRIDE)
#define SHM_DETACHED_BIT 0x80000000u

/* Simulated cross-process SHM header */
static volatile uint32_t g_hdr_slots = 0u;
static volatile uint32_t g_hdr_stride = 0u;
static volatile uint32_t g_hdr_abi = 0u;
static volatile uint32_t g_hdr_magic = 0u;

/* Local descriptor custody word: bit 31 = DETACHED, bits 0..30 = active_pins */
static volatile uint32_t g_custody = 0u;
static volatile uint32_t g_unmapped = 0u;
static volatile uint32_t g_peer_done = 0u;
static volatile uint32_t g_peer_attached = 0u;

static void release_fence(void) {
  __CPROVER_fence("WWfence", "RWfence");
}

static void acquire_fence(void) {
  __CPROVER_fence("RRfence", "RWfence");
}

static void full_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static int validate_layout(uint64_t base_addr, size_t byte_len, uint32_t abi_ver) {
#ifndef MUTANT_SHM_SKIP_ALIGN_CHECK
  if (base_addr == 0u || (base_addr & 63u) != 0u)
    return 0;
#endif
#ifndef MUTANT_SHM_SKIP_SIZE_CHECK
  if (byte_len < SHM_MIN_BYTES)
    return 0;
#endif
#ifndef MUTANT_SHM_SKIP_ABI_CHECK
  if (abi_ver != SHM_ABI_V1)
    return 0;
#endif
  return 1;
}

static int try_pin(void) {
  int ok = 0;
  __CPROVER_atomic_begin();
  uint32_t c = g_custody;
#ifdef MUTANT_SHM_PIN_AFTER_DETACH
  g_custody = c + 1u;
  ok = 1;
#else
  if ((c & SHM_DETACHED_BIT) == 0u && g_unmapped == 0u) {
    g_custody = c + 1u;
    ok = 1;
  }
#endif
  __CPROVER_atomic_end();
  return ok;
}

static void unpin(void) {
  __CPROVER_atomic_begin();
  assert((g_custody & ~SHM_DETACHED_BIT) > 0u);
  g_custody = g_custody - 1u;
  __CPROVER_atomic_end();
}

static void mark_detached(void) {
  __CPROVER_atomic_begin();
  g_custody = g_custody | SHM_DETACHED_BIT;
  __CPROVER_atomic_end();
  full_fence();
}

static void peer_thread(void) {
  /* Peer polls magic with acquire semantics */
  if (g_hdr_magic == SHM_MAGIC_READY) {
    acquire_fence();
    uint32_t slots = g_hdr_slots;
    uint32_t stride = g_hdr_stride;
    uint32_t abi = g_hdr_abi;
    /* Must never observe half-initialized header after seeing READY magic */
    assert(slots == SHM_SLOTS);
    assert(stride == SHM_STRIDE);
    assert(abi == SHM_ABI_V1);
    if (validate_layout(4096u, SHM_MIN_BYTES, abi)) {
      g_peer_attached = 1u;
      if (try_pin()) {
        /* While pinned, backing mapping MUST NOT be unmapped */
        assert(g_unmapped == 0u);
        assert((g_custody & SHM_DETACHED_BIT) == 0u ||
               (g_custody & ~SHM_DETACHED_BIT) >= 1u);
        unpin();
      }
    }
  }
  release_fence();
  g_peer_done = 1u;
}

int main(void) {
  /* 1. Validation boundary tests (alignment, size, ABI) */
  assert(validate_layout(4096u, SHM_MIN_BYTES, SHM_ABI_V1) == 1);
  assert(validate_layout(4100u, SHM_MIN_BYTES, SHM_ABI_V1) == 0);
  assert(validate_layout(4096u, SHM_HDR_BYTES, SHM_ABI_V1) == 0);
  assert(validate_layout(4096u, SHM_MIN_BYTES, 99u) == 0);

  /* 2. Concurrent PSO creator init + peer attach/pin + caller detach/unmap */
  __CPROVER_ASYNC_1: peer_thread();

  g_hdr_slots = SHM_SLOTS;
  g_hdr_stride = SHM_STRIDE;
  g_hdr_abi = SHM_ABI_V1;
#ifndef MUTANT_SHM_DROP_PUBLISH_FENCE
  release_fence();
#endif
  g_hdr_magic = SHM_MAGIC_READY;

  /* Detach initiated concurrently */
  mark_detached();

  /* Post-detach pin must be rejected */
  if (try_pin()) {
    assert(0 && "pin succeeded after detach");
  }

  /* Caller can unmap only once active_pins == 0 */
#ifdef MUTANT_SHM_UNMAP_WHILE_PINNED
  g_unmapped = 1u;
  assert((g_custody & ~SHM_DETACHED_BIT) == 0u);
#else
  if ((g_custody & ~SHM_DETACHED_BIT) == 0u) {
    full_fence();
    if ((g_custody & ~SHM_DETACHED_BIT) == 0u) {
      g_unmapped = 1u;
    }
  }
#endif

  /* Wait for peer completion and assert final conservation */
  if (g_peer_done == 1u) {
    acquire_fence();
    assert((g_custody & ~SHM_DETACHED_BIT) == 0u);
  }
  return 0;
}
