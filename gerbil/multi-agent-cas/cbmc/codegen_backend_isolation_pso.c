/*
 * codegen_backend_isolation_pso.c
 *
 * CBMC --mm pso weak-memory verification harness for Gerbil CAS adaptation to
 * Gambit LLVM Codegen (`src/std/make/cas/toolchain.ss` + `sharding.ss`):
 *   1. LLVM ThinLTO / Host-Mode PCH & Sharding Guards (`cas-is-pch-override-flag?`,
 *      `cas-sharding-allowed?`):
 *      - `-flto*`, `-D___GENERATIONAL_GC*`, `-D___DYNAMIC_TLS*`, `-D___GC_SCHEDULER*`,
 *        or `CORCXXFLAGS_GAMBUILD` MUST disable non-matching PCH reuse.
 *      - `-flto*`, `-D___SINGLE_HOST*`, `-D___GAMBIT_SHARD*`, or explicit
 *        `GAMBIT_SHARD_LD_R=""` MUST disable `ld -r` host sharding.
 *   2. Direct-MIR Dynamic `.o1` (`#!GMIRB` / `#!GMIR1`) Isolation:
 *      - `abi-key` binds `(direct_mir_mode, libmir_digest, mir_opt)`.
 *      - Concurrent agents toggling `GAMBIT_DIRECT_MIR` / `GAMBIT_LIBMIR` NEVER
 *        serve a `#!GMIRB` blob when `libmir` is absent or a stale native `.o1`
 *        when Direct-MIR + `libmir` is active.
 *   3. `c2m` Direct-MIR Static `.o` + `.o.mir.bmir` Sidecar Atomic Publication:
 *      - Under `c2m` with `.mir` emitted, both `.o` and `.o.mir.bmir` are staged
 *        before the PSO release barrier (`WWfence`) so peer linkers never observe
 *        a mismatched or missing `.o.mir.bmir` sidecar.
 *   4. Modular Gambit Header Tree (`include/_gambit/*.h`) Live Stamp Coherency:
 *      - Concurrent edits to `include/_gambit/*.h` (without touching `gambit.h`)
 *        invalidate the on-disk `toolchains/cache` stamp and force a fresh `abi-key`.
 */

#include <assert.h>

extern int nondet_int(void);

/* Format tags for dynamic `.o1` outputs */
#define FMT_NONE   0
#define FMT_NATIVE 1
#define FMT_GMIR1  2
#define FMT_GMIRB  3

/* Shared Gambit modular header state (`include/gambit.h` vs `include/_gambit/*.h`) */
static int gambit_h_ver        = 1;
static int gambit_subhdr_ver   = 1;

/* On-disk `toolchains/cache` entry */
static int tc_cache_valid      = 1;
static int tc_cache_h_ver      = 1;
static int tc_cache_subhdr_ver = 1;
static int tc_cache_abi_ver    = 1;

/* Shared CAS slots for Direct-MIR dynamic `.o1` (keyed by abi_key) */
static int dyn_cas_ready[4]    = {0, 0, 0, 0};
static int dyn_cas_fmt[4]      = {0, 0, 0, 0};
static int dyn_cas_libmir[4]   = {0, 0, 0, 0};

/* Shared CAS slot for `c2m` static module (`.o` + `.o.mir.bmir`) */
static int c2m_manifest_ready  = 0;
static int c2m_blob_o_ver      = 0;
static int c2m_blob_bmir_ver   = 0;

/* Worker completion flags */
static int w_lto_done          = 0;
static int w_mir_pub_done      = 0;
static int w_mir_cons_done     = 0;
static int w_c2m_pub_done      = 0;
static int w_c2m_link_done     = 0;
static int w_hdr_edit_done     = 0;
static int w_tc_probe_done     = 0;

/* Observed outcomes for end-of-execution assertions */
static int obs_lto_used_pch    = 0;
static int obs_lto_used_shard  = 0;
static int obs_cons_fmt        = FMT_NONE;
static int obs_cons_need_mir   = 0;
static int obs_cons_has_libmir = 0;
static int obs_link_o_ver      = 0;
static int obs_link_bmir_ver   = 0;
static int obs_tc_abi_ver      = 0;
static int obs_tc_subhdr_seen  = 0;

static int compute_dyn_abi_slot(int direct_mir, int libmir_ver) {
#ifdef MUTANT_OMIT_LIBMIR_FROM_ABI_KEY
  /* BUG: Ignores `libmir_ver`, colliding `libmir=0` (native) with `libmir=1` (#!GMIRB)! */
  (void)libmir_ver;
  return direct_mir ? 1 : 0;
#else
  if (!direct_mir) return 0;
  return (libmir_ver > 0) ? 2 : 1;
#endif
}

/* Worker 1: Clang ThinLTO / Host-Mode Compile Guard */
static void lto_compile_worker(void) {
  int flto_active      = nondet_int() ? 1 : 0;
  int gengc_flag       = nondet_int() ? 1 : 0;
  int single_host_flag = nondet_int() ? 1 : 0;
  int shard_ld_r_empty = nondet_int() ? 1 : 0;
  int host_shards      = 4;

  int pch_override = (flto_active || gengc_flag);
  int shard_blocked = (flto_active || single_host_flag || shard_ld_r_empty);

#ifdef MUTANT_SKIP_FLTO_SHARD_PCH_GUARD
  /* BUG: Forgets `-flto*` and `-D___GENERATIONAL_GC*` in PCH & sharding guards! */
  pch_override = 0;
  shard_blocked = single_host_flag;
#endif

  int use_pch = !pch_override;
  int use_shard = (host_shards > 1) && !shard_blocked;

  if (flto_active) {
    obs_lto_used_pch = use_pch;
    obs_lto_used_shard = use_shard;
  }
  if (gengc_flag) {
    assert(!use_pch);
  }
  if (single_host_flag || shard_ld_r_empty) {
    assert(!use_shard);
  }

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w_lto_done = 1;
}

/* Worker 2: Direct-MIR Publisher (`GAMBIT_DIRECT_MIR=1`, `GAMBIT_LIBMIR=v1` -> `#!GMIRB`) */
static void mir_dyn_publisher_worker(void) {
  int direct_mir = 1;
  int libmir_ver = 1;
  int slot = compute_dyn_abi_slot(direct_mir, libmir_ver);

  dyn_cas_fmt[slot] = FMT_GMIRB;
  dyn_cas_libmir[slot] = libmir_ver;
  __CPROVER_fence("WWfence", "RWfence");
  dyn_cas_ready[slot] = 1;

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w_mir_pub_done = 1;
}

/* Worker 3: Direct-MIR Consumer (`GAMBIT_DIRECT_MIR=1`, `GAMBIT_LIBMIR=""` -> libmir absent!) */
static void mir_dyn_consumer_worker(void) {
  int direct_mir = 1;
  int libmir_ver = 0; /* libmir unavailable on this agent */
  int slot = compute_dyn_abi_slot(direct_mir, libmir_ver);

  obs_cons_need_mir = direct_mir;
  obs_cons_has_libmir = (libmir_ver > 0);

  if (dyn_cas_ready[slot]) {
    __CPROVER_fence("RRfence", "RWfence");
    obs_cons_fmt = dyn_cas_fmt[slot];
  } else {
    /* Cache miss -> falls back cleanly to native C `.o1` */
    obs_cons_fmt = FMT_NATIVE;
  }

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w_mir_cons_done = 1;
}

/* Worker 4: `c2m` Static Module Publisher (`.o` + `.o.mir.bmir`) */
static void c2m_static_publisher_worker(void) {
  c2m_blob_o_ver = 7;
#ifdef MUTANT_DROP_MIR_BMIR_SIDECAR
  /* BUG: Publishes manifest with `.o` only, dropping `.o.mir.bmir` sidecar! */
  c2m_blob_bmir_ver = 0;
#else
  c2m_blob_bmir_ver = 7;
#endif
  __CPROVER_fence("WWfence", "RWfence");
  c2m_manifest_ready = 1;

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w_c2m_pub_done = 1;
}

/* Worker 5: `c2m` Executable Linker */
static void c2m_exe_linker_worker(void) {
  if (c2m_manifest_ready) {
    __CPROVER_fence("RRfence", "RWfence");
    obs_link_o_ver = c2m_blob_o_ver;
    obs_link_bmir_ver = c2m_blob_bmir_ver;
  }

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w_c2m_link_done = 1;
}

/* Worker 6: Modular Gambit Header Editor (`include/_gambit/module_generation.h` edited) */
static void modular_header_editor_worker(void) {
  gambit_subhdr_ver = 2; /* Note: top-level `gambit_h_ver` stays 1! */
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w_hdr_edit_done = 1;
}

/* Worker 7: Toolchain Cache Probe (`cas-current-toolchain` / `toolchain-live-stamps`) */
static void toolchain_probe_worker(void) {
  __CPROVER_assume(w_hdr_edit_done == 1);
  __CPROVER_fence("RRfence", "RWfence");

  int cur_h = gambit_h_ver;
  int cur_sub = gambit_subhdr_ver;
  obs_tc_subhdr_seen = cur_sub;

#ifdef MUTANT_STALE_SUBHEADER_STAMP
  /* BUG: Only stamps top-level `gambit.h`, missing `include/_gambit/*.h` edit! */
  int stamp_match = (tc_cache_valid && tc_cache_h_ver == cur_h);
#else
  int stamp_match = (tc_cache_valid &&
                     tc_cache_h_ver == cur_h &&
                     tc_cache_subhdr_ver == cur_sub);
#endif

  if (stamp_match) {
    obs_tc_abi_ver = tc_cache_abi_ver;
  } else {
    obs_tc_abi_ver = cur_sub; /* Re-digests header tree -> fresh abi-key */
  }

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  w_tc_probe_done = 1;
}

int main(void) {
  __CPROVER_ASYNC_1: lto_compile_worker();
  __CPROVER_ASYNC_2: mir_dyn_publisher_worker();
  __CPROVER_ASYNC_3: mir_dyn_consumer_worker();
  __CPROVER_ASYNC_4: c2m_static_publisher_worker();
  __CPROVER_ASYNC_5: c2m_exe_linker_worker();
  __CPROVER_ASYNC_6: modular_header_editor_worker();
  __CPROVER_ASYNC_7: toolchain_probe_worker();

  __CPROVER_assume(w_lto_done == 1 &&
                   w_mir_pub_done == 1 &&
                   w_mir_cons_done == 1 &&
                   w_c2m_pub_done == 1 &&
                   w_c2m_link_done == 1 &&
                   w_hdr_edit_done == 1 &&
                   w_tc_probe_done == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  /* 1. ThinLTO never uses incompatible non-LTO PCH or `ld -r` sharding */
  assert(obs_lto_used_pch == 0);
  assert(obs_lto_used_shard == 0);

  /* 2. Consumer without `libmir` never receives a `#!GMIRB` / `#!GMIR1` `.o1` */
  if (!obs_cons_has_libmir) {
    assert(obs_cons_fmt == FMT_NATIVE);
  }

  /* 3. `c2m` linker observing a cached `.o` always observes its matching `.o.mir.bmir` */
  if (obs_link_o_ver > 0) {
    assert(obs_link_bmir_ver == obs_link_o_ver);
  }

  /* 4. Editing `include/_gambit/*.h` always invalidates stale `abi-key` */
  assert(obs_tc_abi_ver == obs_tc_subhdr_seen);

  return 0;
}
