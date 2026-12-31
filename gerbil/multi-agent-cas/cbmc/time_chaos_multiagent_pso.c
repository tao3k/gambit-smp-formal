/*
 * time_chaos_multiagent_pso.c
 *
 * CBMC --mm pso weak-memory verification harness for Gerbil CAS Time/Chaos
 * and Multi-Agent Atomicity hardening (`src/std/make/cas/store.ss` + `stat-index.ss`):
 *   1. Cross-Process GC-vs-Publisher Birth-Grace Window (`cas-gc-incremental!` min-age):
 *      - Freshly written blobs whose age `(now - mtime) < GC_MIN_AGE` (including
 *        negative age under NTP backward clock jumps) are NEVER unlinked by a
 *        concurrent GC sweep before the peer finishes publishing/pinning.
 *   2. Cross-Process `stat-index.ss` Flock-Merged RMW Flush (`cas-stat-cache-flush!`):
 *      - Concurrent agents flushing different dirty keys in the same directory
 *        acquire a per-shard `flock`, reload on-disk rows, merge dirty keys, and
 *        atomically rename, preserving 100% of peer entries (zero lost updates).
 *   3. Corrupt External Blob Self-Heal Convergence (`cas-get-bytes` + `cas-put-bytes!`):
 *      - Bit-flipped external (>16KB) blobs are atomically quarantined inside
 *        `cas-get-bytes` BEFORE raising `CasDigestMismatchError`, preventing
 *        `cas-put-bytes!` from deduping onto a corrupt blob (zero heal livelock).
 *   4. Backward Clock-Jump Quarantine & Stat-Cache Soundness:
 *      - Signed elapsed time checks prevent premature quarantine deletion and
 *        stale coarse-timestamp stat-cache hits when the wall clock jumps backward.
 */

#include <assert.h>

/* --- 1. Cross-Process GC-vs-Publisher Birth-Grace --- */
static int clock_now            = 100;
static int gc_min_age           = 60;
static int pub_blob_present     = 0;
static int pub_blob_mtime       = 0;
static int pub_blob_published   = 0;
static int gc_bg_done           = 0;

/* --- 2. Cross-Process stat-index.ss Flock-Merged Flush --- */
static int stat_shard_flock     = 0;
static int disk_shard_mask      = 0; /* bit 0 = Agent A's file, bit 1 = Agent B's file */
static int stat_a_done          = 0;
static int stat_b_done          = 0;

/* --- 3. Corrupt External Blob Self-Heal Convergence --- */
static int ext_blob_present     = 1;
static int ext_blob_intact      = 0; /* injected disk bit-flip */
static int heal_done            = 0;

/* --- 4. Backward Clock-Jump Quarantine Protection --- */
static int quar_present         = 1;
static int quar_mtime           = 200; /* future relative to backward-jumped clock_now=100 */
static int quar_grace           = 30;
static int quar_done            = 0;

static void acquire_stat_flock(void) {
#ifndef MUTANT_STAT_BLIND_OVERWRITE
  __CPROVER_atomic_begin();
  __CPROVER_assume(stat_shard_flock == 0);
  stat_shard_flock = 1;
  __CPROVER_atomic_end();
#endif
}

static void release_stat_flock(void) {
#ifndef MUTANT_STAT_BLIND_OVERWRITE
  __CPROVER_atomic_begin();
  stat_shard_flock = 0;
  __CPROVER_atomic_end();
#endif
}

/* Worker 1: Publisher writes fresh blob before lease/manifest is visible to GC */
static void peer_publisher_worker(void) {
  pub_blob_mtime = clock_now;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  pub_blob_present = 1;
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  pub_blob_published = 1;
}

/* Worker 2: Concurrent GC sweeps unpinned blobs using birth-grace check */
static void gc_birth_grace_worker(void) {
  __CPROVER_assume(pub_blob_present == 1);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  int age = clock_now - pub_blob_mtime;
#ifdef MUTANT_GC_IGNORE_BIRTH_GRACE
  /* BUG: Evicts freshly written unpinned blob immediately without birth-grace! */
  pub_blob_present = 0;
#else
  if (age >= gc_min_age) {
    pub_blob_present = 0;
  }
#endif

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  gc_bg_done = 1;
}

/* Workers 3 & 4: Concurrent cross-process stat-index flushes on same directory shard */
static void stat_flush_worker(int key_bit, int *done_flag) {
  acquire_stat_flock();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

#ifdef MUTANT_STAT_BLIND_OVERWRITE
  /* BUG: Blindly overwrites on-disk shard with local view without reloading/merging! */
  disk_shard_mask = key_bit;
#else
  int cur = disk_shard_mask;
  disk_shard_mask = cur | key_bit;
#endif

  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  release_stat_flock();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  *done_flag = 1;
}

static void stat_flush_a(void) { stat_flush_worker(1, &stat_a_done); }
static void stat_flush_b(void) { stat_flush_worker(2, &stat_b_done); }

/* Worker 5: Corrupt external blob read -> heal -> republish convergence */
static void ext_blob_heal_worker(void) {
  /* Step 1: cas-get-bytes detects digest mismatch */
  if (ext_blob_present && !ext_blob_intact) {
#ifndef MUTANT_GET_BYTES_NO_EVICT
    /* SAFE: Quarantine corrupt blob before raising mismatch */
    ext_blob_present = 0;
#endif
  }
  /* Step 2: Re-execute & cas-put-bytes! (dedups if blob still present) */
  if (!ext_blob_present) {
    ext_blob_present = 1;
    ext_blob_intact = 1;
  }
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  heal_done = 1;
}

/* Worker 6: Quarantine purge under backward clock jump (clock_now < quar_mtime) */
static void quar_purge_worker(void) {
  int delta = clock_now - quar_mtime; /* -100 under backward jump */
#ifdef MUTANT_PURGE_ABS_CLOCK_DELTA
  int eff = (delta < 0) ? -delta : delta;
  if (eff >= quar_grace) {
    quar_present = 0;
  }
#else
  if (delta >= quar_grace) {
    quar_present = 0;
  }
#endif
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  quar_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1: peer_publisher_worker();
__CPROVER_ASYNC_2: gc_birth_grace_worker();
__CPROVER_ASYNC_3: stat_flush_a();
__CPROVER_ASYNC_4: stat_flush_b();
__CPROVER_ASYNC_5: ext_blob_heal_worker();
__CPROVER_ASYNC_6: quar_purge_worker();

  __CPROVER_assume(pub_blob_published && gc_bg_done && stat_a_done && stat_b_done && heal_done && quar_done);
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

  /* 1. In-flight freshly written blob MUST survive concurrent GC via birth-grace */
  assert(pub_blob_present == 1);

  /* 2. Concurrent stat-index flushes MUST preserve both Agent A and Agent B keys */
  assert(disk_shard_mask == 3);

  /* 3. Corrupt external blob MUST converge to intact after 1 heal + republish cycle */
  assert(ext_blob_present == 1 && ext_blob_intact == 1);

  /* 4. Backward clock jump MUST NOT prematurely purge quarantined artifact */
  assert(quar_present == 1);

  return 0;
}
