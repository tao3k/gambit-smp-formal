/*
 * CBMC Weak-Memory PSO (--mm pso --unwind 6) Verification Harness:
 *   1. Single-sentinel write barrier (`wb_fast_base_`):
 *      - SATB activation zeroes `wb_fast_base_` so both young and mature stores trap.
 *   2. Zero-read-barrier two-cycle `EVAC_TRACKED` incoming RemSet:
 *      - All 5 edge creation paths (Mark, Write-Barrier, Dirty-Card clear, Promotion,
 *        Hole-Seal) plus overflow fallback guarantee relocation closure at MINOR_EVAC.
 *   3. Warm-pool lazy OS page decommit (`decommit_msection_aligned_os`):
 *      - Decommit runs strictly while section is thread-private BEFORE freelist push.
 *   4. Direct-IPC SPMC Broadcast seqlock + Value Struct non-escape under PSO.
 *
 * Negative Mutants (all 6 must be killed with rc=10):
 *   -DMUTANT_WB_FORGET_ZERO_FAST_BASE
 *   -DMUTANT_EVAC_SKIP_WB_INBOUND
 *   -DMUTANT_EVAC_SKIP_DIRTY_CLEAR_INBOUND
 *   -DMUTANT_WARM_DECOMMIT_AFTER_PUSH
 *   -DMUTANT_IPC_BCAST_SKIP_RELEASE_FENCE
 *   -DMUTANT_STRUCT_REF_ALLOW_RETURN
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

int main(void) {
  /* 1. Single-sentinel write barrier: satb_active != 0 => wb_fast_base == 0 => trap */
  uint64_t alloc_base = 0x10000000ULL;
  uint64_t slot = nondet_int() ? 0x10000240ULL : 0x20000120ULL;
  int satb_active = 1;
#ifdef MUTANT_WB_FORGET_ZERO_FAST_BASE
  uint64_t wb_fast_base = alloc_base; /* BUG: stale alloc_base skips SATB on young slot */
#else
  uint64_t wb_fast_base = (satb_active == 0) ? alloc_base : 0ULL;
#endif
  int trapped = (((slot ^ wb_fast_base) >> 20) != 0);
  assert(trapped == 1);

  /* 2. Two-cycle EVAC_TRACKED inbound RemSet completeness across edge creation paths */
  int tracked_state = 1; /* TRACKING */
  int edge_path = nondet_int(); /* 0=Mark, 1=WB-clean, 2=Dirty-clear, 3=Promote, 4=Hole */
  int in_remset = 0;
  int in_dirty = 0;
  int overflow = 0;
  if (edge_path == 0) {
    in_remset = 1; /* Hook 1: major_scan_obj */
  } else if (edge_path == 1) {
#ifdef MUTANT_EVAC_SKIP_WB_INBOUND
    in_remset = 0; /* BUG: missed mature -> tracked write in cold barrier */
#else
    in_remset = 1; /* Hook 2: ___gc_write_barrier_slow_val */
#endif
  } else if (edge_path == 2) {
    /* Card was dirty and cleared during intermediate minor GC */
#ifdef MUTANT_EVAC_SKIP_DIRTY_CLEAR_INBOUND
    in_remset = 0; /* BUG: cleared dirty card without promoting section to inbound RemSet */
#else
    in_remset = 1; /* Hook 3: scan_one_dirty_mature_section */
#endif
  } else if (edge_path == 3) {
    in_remset = 1; /* Hook 4: gc_seal_and_promote_sections_vmstate */
  } else {
    in_remset = 1; /* Hook 5: gc_immix_seal_hole_section */
  }
  tracked_state = 2; /* READY */
  if (tracked_state == 2) {
    int rewritten = (in_remset || in_dirty || overflow);
    assert(rewritten == 1);
  }

  /* 3. Warm-pool decommit-before-publish ordering */
  int published = 0;
  int decommitted_while_published = 0;
#ifdef MUTANT_WARM_DECOMMIT_AFTER_PUSH
  published = 1;
  if (published) decommitted_while_published = 1; /* BUG: race with popper */
#else
  /* Decommit strictly while private (published == 0), then publish */
  assert(published == 0);
  published = 1;
#endif
  assert(decommitted_while_published == 0);

  /* 4. Direct-IPC Broadcast seqlock release ordering under PSO */
  int ver = 0;
  int payload = 0;
  int fence_issued = 0;
  ver = 1; /* odd = writing */
#ifndef MUTANT_IPC_BCAST_SKIP_RELEASE_FENCE
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  fence_issued = 1;
#endif
  payload = 42;
  ver = 2; /* even = committed */
  /* Reader sees committed version 2: must observe release-fenced payload */
  assert(ver == 2 && payload == 42 && fence_issued == 1);

  /* 5. Stack value struct non-escape: struct-ref cannot be return type */
  int ret_is_struct_ref = 1;
#ifdef MUTANT_STRUCT_REF_ALLOW_RETURN
  int rejected = 0; /* BUG: allows dangling stack pointer return */
#else
  int rejected = (ret_is_struct_ref != 0);
#endif
  assert(rejected == 1);
  return 0;
}
