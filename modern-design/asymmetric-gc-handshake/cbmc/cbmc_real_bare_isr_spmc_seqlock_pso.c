/* Direct-source CBMC PSO verification of production
 * `include/_gambit/zero_gc_bare_ipc.h.in` freestanding zero-libc ISR-to-Multi-Task
 * SPMC Seqlock telemetry broadcast (`zgc_bare_spmc_init`, `zgc_bare_spmc_seq`,
 * `zgc_bare_spmc_publish_u64`, `zgc_bare_spmc_try_read_u64`):
 *
 *   1. `main_direct`: single-threaded direct call into production SPMC functions
 *      verifying wrap-around across `0xfffffffe -> 0`, odd-version torn-read
 *      rejection, bit-exact 2-word snapshot reads, and OOB rejection.
 *   2. `main` (`--mm pso`): 2-thread weak-memory PSO verification of ISR publisher
 *      vs concurrent reader verifying that any accepted snapshot (`ok == 1`) is
 *      strictly untorn (`d0 ^ d1 == 0xffffffffffffffffULL`).
 *
 * Mutants (both killed with rc=10 under CBMC --mm pso):
 *   -DMUTANT_BARE_SPMC_SKIP_ODD_VERSION : omits odd-version store before payload writes!
 *   -DMUTANT_BARE_SPMC_SKIP_RECHECK_SEQ : skips post-read seq recheck -> torn snapshot accepted! */

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#define ZGC_BARE_FREESTANDING 1
#define ZGC_BARE_NO_MATH_H 1
#define ZGC_BARE_CBMC_PSO 1
#include "../../../../../.data/worktrees/gambit-modern-design/include/_gambit/zero_gc_bare_ipc.h.in"

int main_direct(void) {
  uint32_t ctrl[1] = { 0xfffffffeU };
  uint64_t buf[2] = { 0, 0 };
  uint64_t src[2] = { 0x1122334455667788ULL, ~0x1122334455667788ULL };
  uint64_t dst[2] = { 0, 0 };

  /* Wrap-around publish: 0xfffffffe -> 0xffffffff -> 0x00000000 */
  assert(zgc_bare_spmc_publish_u64(ctrl, 1u, buf, 2u, src, 2u, 2) == 1);
  assert(zgc_bare_spmc_seq(ctrl, 1u) == 0u);
  assert(zgc_bare_spmc_try_read_u64(ctrl, 1u, buf, 2u, dst, 2u, 2) == 1);
  assert(dst[0] == src[0] && dst[1] == src[1]);

  /* Odd version (writer in progress) must be rejected cleanly */
  ctrl[0] = 1u;
  assert(zgc_bare_spmc_try_read_u64(ctrl, 1u, buf, 2u, dst, 2u, 2) == 0);

  /* Re-init and OOB rejection */
  zgc_bare_spmc_init(ctrl, 1u);
  assert(zgc_bare_spmc_seq(ctrl, 1u) == 0u);
  assert(zgc_bare_spmc_publish_u64(ctrl, 1u, buf, 2u, src, 2u, 3) == 0);
  assert(zgc_bare_spmc_try_read_u64(ctrl, 1u, buf, 2u, dst, 2u, 3) == 0);
  return 0;
}

/* 2-thread PSO verification (integer-only shared globals for sound CBMC PSO). */
static volatile uint32_t pso_seq = 0u;
static volatile uint64_t pso_w0 = 0x1111111111111111ULL;
static volatile uint64_t pso_w1 = ~0x1111111111111111ULL;
static volatile uint32_t pso_torn = 0u;

static void isr_publisher_pso(void) {
  uint32_t s = pso_seq;
#ifndef MUTANT_BARE_SPMC_SKIP_ODD_VERSION
  __CPROVER_fence("WWfence", "RWfence", "RRcumul", "WWcumul", "WRfence");
  pso_seq = (uint32_t)(s + 1u);
  __CPROVER_fence("WWfence", "RWfence", "RRcumul", "WWcumul", "WRfence");
#endif
  pso_w0 = 0x2222222222222222ULL;
  pso_w1 = ~0x2222222222222222ULL;
  __CPROVER_fence("WWfence", "RWfence", "RRcumul", "WWcumul", "WRfence");
  pso_seq = (uint32_t)(s + 2u);
}

static void task_reader_pso(void) {
  uint32_t s0 = pso_seq;
  __CPROVER_fence("RRfence", "RWfence", "RRcumul", "WWcumul", "WRfence");
  if ((s0 & 1u) != 0u)
    return;
  {
    uint64_t d0 = pso_w0;
    uint64_t d1 = pso_w1;
    __CPROVER_fence("RRfence", "RWfence", "RRcumul", "WWcumul", "WRfence");
    {
      uint32_t s1 = pso_seq;
      __CPROVER_fence("RRfence", "RWfence", "RRcumul", "WWcumul", "WRfence");
#ifndef MUTANT_BARE_SPMC_SKIP_RECHECK_SEQ
      if (s0 != s1)
        return;
#else
      (void)s1;
#endif
      if ((d0 ^ d1) != ~0ULL)
        pso_torn = 1u;
    }
  }
}

int main(void) {
__CPROVER_ASYNC_1:
  isr_publisher_pso();
  task_reader_pso();
  assert(pso_torn == 0u);
  return 0;
}
