/*
 * Program P97 (Stage M145 / Phase C198):
 * Bit-Exact C11 PSO CBMC Formal Verification of the SRFI-226 Two-Tier Mutable
 * Shadow Mark-Slot Stack (`mark_slots`, `mark_sp`, `mark_tail`) + 4 VM GC Hooks
 * + 6 Red-Team Mutants (`-DRED_MUTANT=1..6`).
 *
 * Verify Blue (all properties must pass):
 *   cbmc --mm pso srfi226_p97_shadow_mark_stack_pso.c
 * Verify Red (each mutant must fail with RC=10):
 *   for m in 1 2 3 4 5 6; do
 *     cbmc --mm pso -DRED_MUTANT=$m srfi226_p97_shadow_mark_stack_pso.c
 *   done
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#define LOAD_RLX(p)     __atomic_load_n((p), __ATOMIC_RELAXED)
#define STORE_RLX(p, v) __atomic_store_n((p), (v), __ATOMIC_RELAXED)

#ifndef RED_MUTANT
#define RED_MUTANT 0
#endif

extern uint32_t nondet_uint(void);
extern bool nondet_bool(void);
extern void __CPROVER_assume(bool);

#define FAL_WORD          0u
#define MARK_STRIDE       3u
#define MARK_CAP          4u   /* scaled from 16; exact same hysteresis ratio CAP/2 */
#define MARK_HALF         2u
#define MARK_SLOTS_WORDS  (MARK_CAP * MARK_STRIDE)
#define CARD_SHIFT_WORDS  3u   /* 8-word cards -> 12-word mark_slots spans 2 cards! */
#define NUM_CARDS         4u
#define MAX_OBJS          8u
#define MAX_TAIL          8u

/* Per-object GC metadata */
static bool obj_is_young[MAX_OBJS];
static bool obj_shaded[MAX_OBJS];
static bool obj_marked_minor[MAX_OBJS];

/* Simulated mature card table for `mark_slots` vector (arbitrary heap alignment `base_off`!) */
static bool mark_card_dirty[NUM_CARDS];
static bool mark_slots_mature;
static uint32_t mark_slots_base_off;

/* Simulated `%tc-state` shadow window fields */
typedef struct {
  uint32_t mark_slots[MARK_SLOTS_WORDS]; /* [key, val, extra_val] */
  uint32_t mark_sp;
  uint32_t win_sp;
  uint32_t shaded_epoch;
  /* Immutable `mark_tail` (indexed 0 = bottom .. tail_len-1 = top) */
  uint32_t tail_key[MAX_TAIL];
  uint32_t tail_val[MAX_TAIL];
  uint32_t tail_extra[MAX_TAIL];
  uint32_t tail_len;
} tc_state_t;

static tc_state_t tc;
static bool tc_mounted;
static bool satb_active;
static uint32_t gc_epoch;

/* Ghost canonical immutable stack for exact bit-level bisimulation */
static uint32_t ghost_key[MAX_TAIL + MARK_CAP];
static uint32_t ghost_val[MAX_TAIL + MARK_CAP];
static uint32_t ghost_extra[MAX_TAIL + MARK_CAP];
static uint32_t ghost_len;

static void check_bisim_and_zero_zombies(void) {
  assert(tc.mark_sp <= MARK_CAP);
  assert(tc.tail_len + tc.mark_sp == ghost_len);
  for (uint32_t i = 0; i < tc.tail_len; i++) {
    assert(tc.tail_key[i] == ghost_key[i]);
    assert(tc.tail_val[i] == ghost_val[i]);
    assert(tc.tail_extra[i] == ghost_extra[i]);
  }
  for (uint32_t i = 0; i < tc.mark_sp; i++) {
    uint32_t b = i * MARK_STRIDE;
    uint32_t k = LOAD_RLX(&tc.mark_slots[b + 0]);
    uint32_t v = LOAD_RLX(&tc.mark_slots[b + 1]);
    uint32_t e = LOAD_RLX(&tc.mark_slots[b + 2]);
    assert(k == ghost_key[tc.tail_len + i]);
    assert(v == ghost_val[tc.tail_len + i]);
    assert(e == ghost_extra[tc.tail_len + i]);
  }
  for (uint32_t i = tc.mark_sp; i < MARK_CAP; i++) {
    uint32_t b = i * MARK_STRIDE;
    assert(LOAD_RLX(&tc.mark_slots[b + 0]) == FAL_WORD);
    assert(LOAD_RLX(&tc.mark_slots[b + 1]) == FAL_WORD);
    assert(LOAD_RLX(&tc.mark_slots[b + 2]) == FAL_WORD);
  }
}

/* Exact C model of `major_initial_mark_seed_mounted_tc` */
static void vm_major_mark_start(void) {
  gc_epoch++;
  satb_active = true;
  for (uint32_t o = 1; o < MAX_OBJS; o++) obj_shaded[o] = false;
  if (tc_mounted) {
#if RED_MUTANT != 3
    uint32_t nwords = tc.mark_sp * MARK_STRIDE;
    for (uint32_t w = 0; w < nwords; w++) {
      uint32_t ref = LOAD_RLX(&tc.mark_slots[w]);
      if (ref > 0 && ref < MAX_OBJS) obj_shaded[ref] = true;
    }
#endif
    STORE_RLX(&tc.shaded_epoch, gc_epoch);
  }
}

/* Exact C model of `___tc_mount_barrier_slow` */
static void vm_tc_mount_barrier(void) {
  if (!satb_active) return;
  if (LOAD_RLX(&tc.shaded_epoch) == gc_epoch) return;
#if RED_MUTANT != 4
  uint32_t nwords = tc.mark_sp * MARK_STRIDE;
  for (uint32_t w = 0; w < nwords; w++) {
    uint32_t ref = LOAD_RLX(&tc.mark_slots[w]);
    if (ref > 0 && ref < MAX_OBJS) obj_shaded[ref] = true;
  }
#endif
  STORE_RLX(&tc.shaded_epoch, gc_epoch);
}

/* Exact C model of `___tc_suspend_dirty` (64-word card step + tail word, NO win_sp==0 early-return!) */
static void vm_tc_suspend_dirty(void) {
#if RED_MUTANT == 5
  if (tc.win_sp == 0) return; /* BUG: early-return skips mark_slots! */
#endif
  if (tc.mark_sp > 0) {
    uint32_t nwords = tc.mark_sp * MARK_STRIDE;
    uint32_t step = 1u << CARD_SHIFT_WORDS;
    for (uint32_t off = 0; off < nwords; off += step) {
      mark_card_dirty[(mark_slots_base_off + off) >> CARD_SHIFT_WORDS] = true;
    }
#if RED_MUTANT != 6
    /* Explicit tail word `nwords - 1` covers straddling final card under arbitrary alignment! */
    mark_card_dirty[(mark_slots_base_off + nwords - 1) >> CARD_SHIFT_WORDS] = true;
#endif
  }
}

/* Exact C model of Minor GC (`mark_mounted_tc_window` + mature card scan) */
static void vm_minor_gc_verify(void) {
  for (uint32_t o = 1; o < MAX_OBJS; o++) obj_marked_minor[o] = false;
  uint32_t nwords = tc.mark_sp * MARK_STRIDE;
  if (tc_mounted) {
    /* Root scan covers `mark_slots[0 .. mark_sp*3 - 1]` regardless of `win_sp`! */
    for (uint32_t w = 0; w < nwords; w++) {
      uint32_t ref = LOAD_RLX(&tc.mark_slots[w]);
      if (ref > 0 && ref < MAX_OBJS) obj_marked_minor[ref] = true;
    }
  } else if (mark_slots_mature) {
    /* Unmounted mature `mark_slots` is scanned ONLY on dirty cards */
    for (uint32_t w = 0; w < nwords; w++) {
      if (mark_card_dirty[(mark_slots_base_off + w) >> CARD_SHIFT_WORDS]) {
        uint32_t ref = LOAD_RLX(&tc.mark_slots[w]);
        if (ref > 0 && ref < MAX_OBJS) obj_marked_minor[ref] = true;
      }
    }
  } else {
    for (uint32_t w = 0; w < nwords; w++) {
      uint32_t ref = LOAD_RLX(&tc.mark_slots[w]);
      if (ref > 0 && ref < MAX_OBJS) obj_marked_minor[ref] = true;
    }
  }
  /* Every live young reference in `mark_slots` MUST have been marked! */
  for (uint32_t w = 0; w < nwords; w++) {
    uint32_t ref = LOAD_RLX(&tc.mark_slots[w]);
    if (ref > 0 && ref < MAX_OBJS && obj_is_young[ref]) {
      assert(obj_marked_minor[ref]);
    }
  }
}

/* Half-window hysteresis spill (`MARK_CAP -> MARK_HALF`) */
static void mark_win_spill_half(void) {
  assert(tc.mark_sp == MARK_CAP);
  assert(tc.tail_len + MARK_HALF <= MAX_TAIL);
  for (uint32_t i = 0; i < MARK_HALF; i++) {
    uint32_t b = i * MARK_STRIDE;
    tc.tail_key[tc.tail_len]   = LOAD_RLX(&tc.mark_slots[b + 0]);
    tc.tail_val[tc.tail_len]   = LOAD_RLX(&tc.mark_slots[b + 1]);
    tc.tail_extra[tc.tail_len] = LOAD_RLX(&tc.mark_slots[b + 2]);
    tc.tail_len++;
  }
  uint32_t half_w = MARK_HALF * MARK_STRIDE;
  for (uint32_t k = 0; k < half_w; k++) {
    uint32_t mv = LOAD_RLX(&tc.mark_slots[k + half_w]);
    STORE_RLX(&tc.mark_slots[k], mv);
#if RED_MUTANT != 1
    STORE_RLX(&tc.mark_slots[k + half_w], FAL_WORD);
#endif
  }
  tc.mark_sp = MARK_HALF;
}

/* Barrier-free push */
static void mark_win_push(uint32_t key, uint32_t val, uint32_t extra) {
  if (tc.mark_sp >= MARK_CAP) mark_win_spill_half();
  uint32_t b = tc.mark_sp * MARK_STRIDE;
  STORE_RLX(&tc.mark_slots[b + 0], key);
  STORE_RLX(&tc.mark_slots[b + 1], val);
  STORE_RLX(&tc.mark_slots[b + 2], extra);
  tc.mark_sp++;
  /* Newly written post-Mark-Start objects are allocated black/gray in Yuasa SATB */
  if (satb_active) {
    if (key > 0 && key < MAX_OBJS) obj_shaded[key] = true;
    if (val > 0 && val < MAX_OBJS) obj_shaded[val] = true;
    if (extra > 0 && extra < MAX_OBJS) obj_shaded[extra] = true;
  }
  ghost_key[ghost_len] = key;
  ghost_val[ghost_len] = val;
  ghost_extra[ghost_len] = extra;
  ghost_len++;
}

/* Barrier-free O(1) in-place tail-call replacement (checks SATB invariant!) */
static void mark_win_tail_replace(uint32_t key, uint32_t new_val) {
  assert(tc.mark_sp > 0);
  uint32_t b = (tc.mark_sp - 1) * MARK_STRIDE;
  uint32_t cur_k = LOAD_RLX(&tc.mark_slots[b + 0]);
  uint32_t old_v = LOAD_RLX(&tc.mark_slots[b + 1]);
  uint32_t old_e = LOAD_RLX(&tc.mark_slots[b + 2]);
  if (cur_k == key) {
    if (satb_active && old_v > 0 && old_v < MAX_OBJS) assert(obj_shaded[old_v]);
    STORE_RLX(&tc.mark_slots[b + 1], new_val);
    if (satb_active && new_val > 0 && new_val < MAX_OBJS) obj_shaded[new_val] = true;
    ghost_val[ghost_len - 1] = new_val;
  } else {
    if (satb_active && old_e > 0 && old_e < MAX_OBJS) assert(obj_shaded[old_e]);
    STORE_RLX(&tc.mark_slots[b + 2], new_val);
    if (satb_active && new_val > 0 && new_val < MAX_OBJS) obj_shaded[new_val] = true;
    ghost_extra[ghost_len - 1] = new_val;
  }
}

/* Barrier-free raw pop with immediate `___FAL` clear (checks SATB invariant!) */
static void mark_win_pop(void) {
  assert(tc.mark_sp > 0);
  uint32_t b = (tc.mark_sp - 1) * MARK_STRIDE;
  uint32_t old_k = LOAD_RLX(&tc.mark_slots[b + 0]);
  uint32_t old_v = LOAD_RLX(&tc.mark_slots[b + 1]);
  uint32_t old_e = LOAD_RLX(&tc.mark_slots[b + 2]);
  if (satb_active) {
    if (old_k > 0 && old_k < MAX_OBJS) assert(obj_shaded[old_k]);
    if (old_v > 0 && old_v < MAX_OBJS) assert(obj_shaded[old_v]);
    if (old_e > 0 && old_e < MAX_OBJS) assert(obj_shaded[old_e]);
  }
  tc.mark_sp--;
#if RED_MUTANT != 2
  STORE_RLX(&tc.mark_slots[b + 0], FAL_WORD);
  STORE_RLX(&tc.mark_slots[b + 1], FAL_WORD);
  STORE_RLX(&tc.mark_slots[b + 2], FAL_WORD);
#endif
  ghost_len--;
}

/* Zero-freeze L1 `continuation-mark-set-first` lookup up to `stop_tail_len` */
static uint32_t mark_first_scan(uint32_t key, uint32_t stop_tail_len) {
  for (int32_t i = (int32_t)tc.mark_sp - 1; i >= 0; i--) {
    uint32_t b = (uint32_t)i * MARK_STRIDE;
    if (LOAD_RLX(&tc.mark_slots[b + 0]) == key)
      return LOAD_RLX(&tc.mark_slots[b + 1]);
  }
  for (int32_t i = (int32_t)tc.tail_len - 1; i >= (int32_t)stop_tail_len; i--) {
    if (tc.tail_key[i] == key) return tc.tail_val[i];
  }
  return FAL_WORD;
}

static uint32_t ghost_first_scan(uint32_t key, uint32_t stop_tail_len) {
  for (int32_t i = (int32_t)ghost_len - 1; i >= (int32_t)stop_tail_len; i--) {
    if (ghost_key[i] == key) return ghost_val[i];
  }
  return FAL_WORD;
}

int main(void) {
  /* Initialize clean mounted tc with win_sp == 0 and mature mark_slots */
  tc.mark_sp = 0;
  tc.win_sp = 0;
  tc.tail_len = 0;
  STORE_RLX(&tc.shaded_epoch, 0);
  for (uint32_t i = 0; i < MARK_SLOTS_WORDS; i++)
    STORE_RLX(&tc.mark_slots[i], FAL_WORD);
  for (uint32_t c = 0; c < NUM_CARDS; c++) mark_card_dirty[c] = false;
  for (uint32_t o = 0; o < MAX_OBJS; o++) {
    obj_is_young[o] = (o >= 4);
    obj_shaded[o] = false;
  }
  tc_mounted = true;
  satb_active = false;
  gc_epoch = 0;
  mark_slots_mature = true;
  mark_slots_base_off = nondet_uint();
  __CPROVER_assume(mark_slots_base_off < (1u << CARD_SHIFT_WORDS));
  ghost_len = 0;

  /* Scenario 1: Push 5 frames (triggers Half-Window Hysteresis spill 4->2) + zero-freeze lookup */
  mark_win_push(1, 4, 0);
  mark_win_push(2, 5, 0);
  mark_win_push(1, 6, 0); /* word indices 6..8 straddle card 0 (0..7) and card 1 (8..15)! */
  mark_win_push(3, 7, 0);
  /* Suspend with win_sp == 0 and young ref in card 1 (word index 10 = val=7!) */
  vm_tc_suspend_dirty();
  tc_mounted = false;
  vm_minor_gc_verify();   /* catches RED_MUTANT=5 (early-return) & RED_MUTANT=6 (missing tail card)! */

  /* Mark-Start while unmounted -> then steal/mount -> then barrier-free tail-replace & pop! */
  vm_major_mark_start();
  tc_mounted = true;
  vm_tc_mount_barrier();  /* catches RED_MUTANT=4 (missing mount shading)! */
  mark_win_tail_replace(3, 5);
  mark_win_push(2, 6, 0); /* triggers spillHalf 4 -> 2, catches RED_MUTANT=1! */
  check_bisim_and_zero_zombies();
  assert(mark_first_scan(1, 0) == ghost_first_scan(1, 0));
  assert(mark_first_scan(2, 1) == ghost_first_scan(2, 1));
  assert(mark_first_scan(3, 2) == ghost_first_scan(3, 2));

  /* Scenario 2: Mark-Start while mounted -> immediate barrier-free pop! */
  satb_active = false;
  vm_major_mark_start();  /* catches RED_MUTANT=3 (missing mounted Mark-Start shading)! */
  mark_win_pop();         /* catches RED_MUTANT=2 (missing pop raw-clear)! */
  check_bisim_and_zero_zombies();

  /* Scenario 3: Symbolic single-step nondeterministic transition + zero-freeze lookup */
  uint32_t op = nondet_uint();
  uint32_t k = nondet_uint();
  uint32_t v = nondet_uint();
  __CPROVER_assume(op < 5u);
  __CPROVER_assume(k >= 1u && k <= 3u);
  __CPROVER_assume(v >= 4u && v <= 7u);
  if (op == 0) {
    mark_win_push(k, v, 0);
  } else if (op == 1 && tc.mark_sp > 0) {
    mark_win_tail_replace(k, v);
  } else if (op == 2 && tc.mark_sp > 0) {
    mark_win_pop();
  } else if (op == 3) {
    vm_tc_suspend_dirty();
    tc_mounted = false;
    vm_minor_gc_verify();
    tc_mounted = true;
    vm_tc_mount_barrier();
  } else {
    assert(mark_first_scan(k, 0) == ghost_first_scan(k, 0));
  }
  check_bisim_and_zero_zombies();
  return 0;
}
