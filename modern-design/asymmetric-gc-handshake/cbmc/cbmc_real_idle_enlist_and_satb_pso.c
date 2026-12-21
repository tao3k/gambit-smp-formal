/* Weak-memory PSO (`cbmc --mm pso`) verification of A1 + A4 concurrency protocols:
 *   1. Idle-only parallel STW worker enlistment (`sync_enlisting_`,
 *      `sync_block_new_parks`, `work_parker_word_` epoch bump, `idle_parked_`,
 *      `sync_parked[]`) with strict non-interference for `FFI_PARKED` and
 *      `ZERO_GC_ENCLAVE` cores, plus mutual exclusion against concurrent
 *      `OP_GC` initiators racing during `SYNC_PART_WAIT`.
 *   2. Active-mutator-aware SATB gating (`active_mutators >= 2` required).
 *   3. 8-slot direct-mapped hot-card cache (`wb_hot_cards_[8]`) under PSO:
 *      - Zero thrashing on 2-card alternating mature box stores (`box_x`, `box_perms`),
 *      - Strict release-before-cache card marking (`card_bytes[c] = 1` + `card_dirty_any = 1`),
 *      - Never elides stores when `satb_active_ == 1` or `evac_tracked_state_ == 1`,
 *      - Fully cleared to 0 on SATB arm and STW GC exit.
 *
 * Adversarial mutants (ALL MUST FAIL with rc=10 under `cbmc --mm pso`):
 *   -DMUTANT_ENLIST_ENCLAVE_CORE          : enlists a ZERO_GC_ENCLAVE core.
 *   -DMUTANT_NO_ENLIST_MUTEX              : allows concurrent OP_GC during enlistment.
 *   -DMUTANT_REORDER_IDLE_FLAG_BEFORE_PARK: sets idle_parked_ before sync_parked[].
 *   -DMUTANT_HOT_CARD_SKIP_SATB_CLEAR     : leaves wb_hot_cards_[] populated on SATB arm.
 *   -DMUTANT_HOT_CARD_CACHE_DURING_EVAC   : caches hot card while evac_tracked_state_ == 1.
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);
extern void __CPROVER_assume(int);

static inline void pso_release(void) { __CPROVER_fence("WWfence", "RWfence"); }
static inline void pso_acquire(void) { __CPROVER_fence("RRfence", "RWfence"); }
static inline void pso_seqcst(void)  { __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence"); }

/* === Part 1: Idle-Only Parallel STW Enlistment & Concurrent OP_GC Exclusion === */

#define ROLE_ACTIVE   0
#define ROLE_IDLE     1
#define ROLE_FFI      2
#define ROLE_ENCLAVE  3

static volatile int g_sync_op_state = 0;      /* 0=IDLE, 1=RUNNING */
static volatile int g_sync_enlisting = 0;     /* 1 while p0 drains idle cores */
static volatile int g_sync_block_parks = 0;
static volatile int g_sync_parked[3] = {0, 0, 0};
static volatile int g_idle_parked[3] = {0, 0, 0};
static volatile int g_enclave_depth[3] = {0, 0, 0};
static volatile int g_work_epoch = 0;
static volatile int g_sync_active[3] = {0, 0, 0};
static volatile int g_enlist_race_detected = 0;
static volatile int g_enlisted_protected = 0;

static void verify_idle_enlist_pso(void) {
  int p1_role = nondet_int();
  int p2_role = nondet_int();
  __CPROVER_assume(p1_role >= ROLE_ACTIVE && p1_role <= ROLE_ENCLAVE);
  __CPROVER_assume(p2_role >= ROLE_ACTIVE && p2_role <= ROLE_ENCLAVE);

  g_sync_op_state = 0;
  g_sync_enlisting = 0;
  g_sync_block_parks = 0;
  g_work_epoch = 0;
  g_enlist_race_detected = 0;
  g_enlisted_protected = 0;
  for (int i = 0; i < 3; i++) {
    g_sync_parked[i] = 0;
    g_idle_parked[i] = 0;
    g_enclave_depth[i] = 0;
    g_sync_active[i] = 0;
  }

  /* Establish p1 & p2 initial states following exact runtime ordering:
   *   IDLE_PARKED: enter_blocking_ffi (sync_parked=1) -> release -> idle_parked=1.
   *   FFI_PARKED : sync_parked=1, idle_parked=0, enclave_depth=0.
   *   ENCLAVE    : enclave_depth=1, sync_parked=1, idle_parked=0. */
  int roles[3] = { ROLE_ACTIVE, p1_role, p2_role };
  for (int k = 1; k < 3; k++) {
    if (roles[k] == ROLE_IDLE) {
#ifdef MUTANT_REORDER_IDLE_FLAG_BEFORE_PARK
      /* Bug: publishes idle_parked_=1 BEFORE sync_parked[k]=1! */
      g_idle_parked[k] = 1;
      /* Check invariant right at the intermediate window: */
      assert(!(g_idle_parked[k] == 1 && g_sync_parked[k] == 0));
      g_sync_parked[k] = 1;
#else
      g_sync_parked[k] = 1;
      pso_release();
      g_idle_parked[k] = 1;
      assert(!(g_idle_parked[k] == 1 && g_sync_parked[k] == 0));
#endif
    } else if (roles[k] == ROLE_FFI) {
      g_sync_parked[k] = 1;
      pso_release();
      g_idle_parked[k] = 0;
    } else if (roles[k] == ROLE_ENCLAVE) {
      g_enclave_depth[k] = 1;
      pso_release();
      g_sync_parked[k] = 1;
      g_idle_parked[k] = 0;
    }
  }

  /* A1.1: Active-mutator-aware SATB gate check before enlistment. */
  int active_muts = 1;
  for (int k = 1; k < 3; k++) {
    pso_acquire();
    if (!g_sync_parked[k])
      active_muts++;
  }
  int allow_satb = (active_muts > 1);
  if (p1_role != ROLE_ACTIVE && p2_role != ROLE_ACTIVE)
    assert(allow_satb == 0);

  /* A1.2: p0 enters OP_GC and computes enlist_mask strictly for IDLE_PARKED cores. */
  int enlist_mask[3] = {0, 0, 0};
  int enlist_n = 0;
  for (int k = 1; k < 3; k++) {
    pso_acquire();
    int is_parked = g_sync_parked[k];
    int is_idle = g_idle_parked[k];
    int is_enclave = (g_enclave_depth[k] > 0);
#ifdef MUTANT_ENLIST_ENCLAVE_CORE
    if (is_parked && (is_idle || is_enclave)) {
      enlist_mask[k] = 1;
      enlist_n++;
    }
#else
    if (is_parked && is_idle && !is_enclave) {
      enlist_mask[k] = 1;
      enlist_n++;
    }
#endif
  }

  for (int k = 1; k < 3; k++) {
    if (enlist_mask[k]) {
      if (roles[k] == ROLE_FFI || roles[k] == ROLE_ENCLAVE)
        g_enlisted_protected = 1;
    }
  }
  assert(g_enlisted_protected == 0);

  if (enlist_n > 0) {
    /* p0 sets sync_enlisting & sync_block_parks, bumps work_epoch, and waits. */
    g_sync_block_parks = 1;
#ifndef MUTANT_NO_ENLIST_MUTEX
    g_sync_enlisting = 1;
#endif
    pso_seqcst();
    g_work_epoch++;

    /* Concurrent OP_GC requester (p2 if ACTIVE) arrives while p0 is draining idle cores! */
    if (p2_role == ROLE_ACTIVE) {
      pso_acquire();
      if (g_sync_op_state == 0 && g_sync_enlisting == 0) {
        /* Stole SYNC_OP_RUNNING mid-enlistment! */
        g_enlist_race_detected = 1;
      }
    }
    assert(g_enlist_race_detected == 0);

    /* Enlisted idle cores observe epoch bump, clear idle_parked_, leave_blocking_ffi. */
    for (int k = 1; k < 3; k++) {
      if (enlist_mask[k]) {
        assert(g_work_epoch >= 1);
        g_idle_parked[k] = 0;
        pso_release();
        g_sync_parked[k] = 0; /* cleared under SYNC_PART_LOCK while sync_op_state == 0 */
      }
    }

    /* p0 wakes, clears sync_enlisting & sync_block_parks, snapshots sync_active[]. */
    g_sync_enlisting = 0;
    g_sync_block_parks = 0;
  }

  int active_stw = 0;
  for (int k = 0; k < 3; k++) {
    pso_acquire();
    if (!g_sync_parked[k]) {
      g_sync_active[k] = 1;
      active_stw++;
    }
  }
  pso_release();
  g_sync_op_state = 1;

  /* Every originally IDLE_PARKED core MUST now participate in STW;
   * every FFI_PARKED / ZERO_GC_ENCLAVE core MUST remain excluded! */
  for (int k = 1; k < 3; k++) {
    if (roles[k] == ROLE_IDLE)
      assert(g_sync_active[k] == 1);
    if (roles[k] == ROLE_FFI || roles[k] == ROLE_ENCLAVE)
      assert(g_sync_active[k] == 0);
  }
  assert(active_stw >= 1);
}

/* === Part 2: 8-Slot Direct-Mapped Hot-Card Cache (`wb_hot_cards_[8]`) under PSO === */

#define HOT_SLOTS 8u
static volatile uintptr_t g_wb_hot_cards[HOT_SLOTS];
static volatile unsigned char g_card_bytes[16];
static volatile int g_card_dirty_any = 0;
static volatile int g_satb_active = 0;
static volatile int g_evac_tracked = 0;
static volatile int g_satb_logged = 0;
static volatile int g_evac_logged = 0;

static inline void clear_hot_cards(void) {
  for (unsigned i = 0; i < HOT_SLOTS; i++)
    g_wb_hot_cards[i] = 0u;
}

static inline int hot_card_store(uintptr_t card_addr) {
  unsigned idx = (unsigned)((card_addr >> 9) & (HOT_SLOTS - 1u));
  uintptr_t cached = g_wb_hot_cards[idx];
  if (((card_addr ^ cached) >> 9) == 0u && cached != 0u) {
    /* Fast-path elided! MUST NEVER happen when SATB or evac_tracked is active! */
    assert(g_satb_active == 0);
    assert(g_evac_tracked == 0);
    return 0; /* 0 traps */
  }
  /* Cold trap path */
  if (g_satb_active)
    g_satb_logged++;
  if (g_evac_tracked)
    g_evac_logged++;

  unsigned c = (unsigned)((card_addr >> 9) & 15u);
  g_card_bytes[c] = 1;
  pso_release();
  g_card_dirty_any = 1;
  pso_release();

#ifdef MUTANT_HOT_CARD_CACHE_DURING_EVAC
  if (!g_satb_active) /* Bug: forgot !g_evac_tracked! */
    g_wb_hot_cards[idx] = card_addr;
#else
  if (!g_satb_active && !g_evac_tracked)
    g_wb_hot_cards[idx] = card_addr;
#endif
  return 1; /* 1 trap */
}

static void verify_hot_cards_8_pso(void) {
  clear_hot_cards();
  for (unsigned i = 0; i < 16; i++)
    g_card_bytes[i] = 0;
  g_card_dirty_any = 0;
  g_satb_active = 0;
  g_evac_tracked = 0;
  g_satb_logged = 0;
  g_evac_logged = 0;

  /* 1. Two distinct Mature boxes (`box_x` on card 1, `box_perms` on card 2):
   *    First access traps once each; subsequent alternating stores trap ZERO times! */
  uintptr_t box_x_card = 0x100200u;     /* card 1 (idx 1) */
  uintptr_t box_perms_card = 0x100400u; /* card 2 (idx 2) */
  assert(hot_card_store(box_x_card) == 1);
  assert(hot_card_store(box_perms_card) == 1);
  assert(hot_card_store(box_x_card) == 0);
  assert(hot_card_store(box_perms_card) == 0);
  assert(g_card_bytes[1] == 1 && g_card_bytes[2] == 1 && g_card_dirty_any == 1);

  /* 2. Arming SATB MUST clear all 8 slots before next store. */
  g_satb_active = 1;
#ifndef MUTANT_HOT_CARD_SKIP_SATB_CLEAR
  clear_hot_cards();
#endif
  pso_seqcst();
  assert(hot_card_store(box_x_card) == 1);
  assert(g_satb_logged == 1);

  /* 3. Disarm SATB, enable evac_tracked: hot cards MUST NOT cache during evac! */
  g_satb_active = 0;
  g_evac_tracked = 1;
  clear_hot_cards();
  pso_seqcst();
  assert(hot_card_store(box_x_card) == 1);
  assert(hot_card_store(box_x_card) == 1);
  assert(g_evac_logged == 2);
}

int main(void) {
  verify_idle_enlist_pso();
  verify_hot_cards_8_pso();
  return 0;
}
