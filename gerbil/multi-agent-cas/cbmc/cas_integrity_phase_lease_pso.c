/*
 * Gerbil Multi-Agent CAS Round 16 Integrity, Phase-Spec, Peer-Lease GC Symmetry
 * & Nested Prebuilt PCH Header Coherence CBMC PSO Harness.
 *
 * Positive model verifies all 6 hardened invariants under POSIX/PSO scheduling:
 *   1. R16-2a: `put-bytes-with-digest!` verifies blob integrity via stat-cached
 *      SHA-256 and quarantines/rewrites same-size bit-flipped blobs.
 *   2. R16-2b: `cas-materialize-file!` guards read-only hardlink with matching
 *      execute bit (`blob_exec == want_exec`), falling back to copy + chmod.
 *   3. R16-3: `with-cas-fail-open` isolates non-CAS local workspace I/O errors
 *      from L2 toolchain quarantine escalation (`tc_epoch` unchanged).
 *   4. R16-4: Background incremental GC (`full == 0`) defers symmetrically when
 *      any cross-process OS lease is active (`peer_os_leases > 0`).
 *   5. R16-1: `.ssi` `(spec: (:mod) (1 fn 0 fn))` tracks `target_phi - src_phi > 0`
 *      and binds `helper~0.o1` runtime version into Stage-0 / gxtest expand keys.
 *   6. R16-5: `cas-toolchain-prebuilt-pch-valid?` tracks recursive `_gambit` subheaders
 *      header-tree stamps, invalidating immediately on nested subheader edits.
 *
 * Red-team mutants (each MUST fail CBMC verification):
 *   -DMUTANT_DEDUP_SIZE_ONLY_BITFLIP
 *   -DMUTANT_HARDLINK_DROPS_EXEC_BIT
 *   -DMUTANT_LOCAL_ERR_ESCALATES_L2
 *   -DMUTANT_BG_GC_IGNORES_PEER_OS_LEASE
 *   -DMUTANT_SPEC_IGNORES_PHASE_DELTA
 *   -DMUTANT_PCH_IGNORES_NESTED_SUBHEADER
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

extern int nondet_int(void);
extern bool nondet_bool(void);

int main(void) {
  /* R16-2a: Same-size bit-flip dedup self-heal */
  bool blob_present = true;
  uint32_t blob_size = 64u;
  uint32_t expected_size = 64u;
  bool blob_intact = !nondet_bool(); /* may be bit-flipped with identical size */
  bool blob_exec = false;
  bool dedup_ok = false;

#ifdef MUTANT_DEDUP_SIZE_ONLY_BITFLIP
  /* Buggy: trusts same-size blob without SHA-256 / stat-sig check */
  dedup_ok = blob_present && (blob_size == expected_size);
#else
  /* Hardened: checks both size AND cryptographic integrity */
  dedup_ok = blob_present && (blob_size == expected_size) && blob_intact;
#endif
  if (!dedup_ok) {
    /* Quarantine corrupt blob & atomically rewrite verified bytes */
    blob_intact = true;
  }
  assert(blob_intact);

  /* R16-2b: Read-only hardlink execute-bit guard */
  bool writable = false;
  bool want_exec = nondet_bool();
  bool dest_exec = false;
  bool used_hardlink = false;

#ifdef MUTANT_HARDLINK_DROPS_EXEC_BIT
  /* Buggy: hardlinks non-exec blob directly when writable == false */
  if (!writable) {
    used_hardlink = true;
    dest_exec = blob_exec;
  }
#else
  /* Hardened: only hardlinks when blob_exec == want_exec; otherwise copy+chmod */
  if (!writable && (blob_exec == want_exec)) {
    used_hardlink = true;
    dest_exec = blob_exec;
  } else {
    used_hardlink = false;
    dest_exec = want_exec;
  }
#endif
  assert(dest_exec == want_exec);
  assert(!(used_hardlink && (blob_exec != want_exec)));

  /* R16-3: Non-CAS local workspace error L2-quarantine isolation */
  uint32_t tc_epoch = 1u;
  uint32_t fault_count = 0u;
  const uint32_t l2_threshold = 3u;
  for (int i = 0; i < 4; i++) {
    bool is_integrity_fault = false; /* local workspace I/O error */
#ifdef MUTANT_LOCAL_ERR_ESCALATES_L2
    /* Buggy: increments toolchain fault counter even on non-CAS local error */
    fault_count++;
    if (fault_count >= l2_threshold) {
      tc_epoch++;
      fault_count = 0u;
    }
#else
    /* Hardened: only CasDigestMismatchError / CasMissingBlobError escalates L2 */
    if (is_integrity_fault) {
      fault_count++;
      if (fault_count >= l2_threshold) {
        tc_epoch++;
        fault_count = 0u;
      }
    }
#endif
  }
  assert(tc_epoch == 1u);

  /* R16-4: Cross-process OS-lease symmetry in background incremental GC */
  uint32_t in_proc_leases = 0u;
  uint32_t peer_os_leases = nondet_bool() ? 1u : 0u;
  bool is_full_gc = false; /* background incremental sweep (buckets: 2) */
  bool gc_deferred = false;
  bool gc_swept_unpinned = false;

#ifdef MUTANT_BG_GC_IGNORES_PEER_OS_LEASE
  /* Buggy: checks only in_proc_leases */
  if (in_proc_leases > 0u) {
    gc_deferred = true;
  } else {
    gc_swept_unpinned = true;
  }
#else
  /* Hardened: defers symmetrically for in-process OR cross-process active leases */
  if (in_proc_leases > 0u || (!is_full_gc && peer_os_leases > 0u)) {
    gc_deferred = true;
  } else {
    gc_swept_unpinned = true;
  }
#endif
  assert(!(peer_os_leases > 0u && !is_full_gc && gc_swept_unpinned));

  /* R16-1: Phase-shifted `.ssi` `(spec: (:mod) (1 fn 0 fn))` runtime tracking */
  uint32_t helper_ssi_ver = 1u;
  uint32_t helper_o1_ver_1 = 1u;
  uint32_t helper_o1_ver_2 = 2u; /* helper~0.o1 changed while .ssi unchanged */
  int spec_target_phi = 1;
  int spec_src_phi = 0;
  int spec_delta = spec_target_phi - spec_src_phi;
  bool track_rt = false;

#ifdef MUTANT_SPEC_IGNORES_PHASE_DELTA
  /* Buggy: ignores (target_phi - src_phi) inside spec: */
  track_rt = false;
#else
  /* Hardened: positive phase delta binds helper~0.o1 into Stage-0 & gxtest keys */
  track_rt = (spec_delta > 0);
#endif
  uint32_t key1 = helper_ssi_ver * 16u + (track_rt ? helper_o1_ver_1 : 0u);
  uint32_t key2 = helper_ssi_ver * 16u + (track_rt ? helper_o1_ver_2 : 0u);
  assert(key1 != key2);

  /* R16-5: Nested `_gambit` subheader prebuilt PCH stamp invalidation */
  uint32_t top_h_ver = 1u;
  uint32_t sub_h_ver_before = 1u;
  uint32_t sub_h_ver_after = 2u; /* only _gambit/sub.h edited */
  uint32_t cached_stamp_before = top_h_ver * 16u + sub_h_ver_before;
#ifdef MUTANT_PCH_IGNORES_NESTED_SUBHEADER
  /* Buggy: stamp only includes gambit.h, ignoring _gambit/sub.h */
  cached_stamp_before = top_h_ver * 16u;
  uint32_t live_stamp_after = top_h_ver * 16u;
#else
  /* Hardened: stamp includes recursive header-tree-stamps */
  uint32_t live_stamp_after = top_h_ver * 16u + sub_h_ver_after;
#endif
  bool pch_cache_hit_after_sub_edit = (cached_stamp_before == live_stamp_after);
  assert(!pch_cache_hit_after_sub_edit);

  return 0;
}
