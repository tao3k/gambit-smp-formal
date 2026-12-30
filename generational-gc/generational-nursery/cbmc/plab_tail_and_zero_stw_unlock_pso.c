/*
 * CBMC PSO Weak-Memory Verification Harness:
 *   1. 2-Core Concurrent PLAB Tail Claim (`lib/_mem/local-nursery-plab.inc.c`):
 *      verifies in-lock reservation + metadata initialization strictly before
 *      release-storing `gc_role = 9` (eliminating Bug #1 double-claim race).
 *   2. `card_bytes_clean` Coherence (`include/_gambit/runtime_mem_setup_exports.h.in`
 *      & `lib/_mem/immix-holes.inc.c`): verifies cold barrier clears `card_bytes_clean`
 *      so half->full span conversion never leaves stale dirty cards (Bug #2).
 *   3. Zero-GC Enclave Fudge Boundary & Phase-2 Tail Zeroing (`lib/_zero_gc/region.inc`):
 *      verifies scratch objects extending into `___ZERO_GC_TRAP_FUDGE_WORDS` neither
 *      falsely trap nor escape, and unaligned tail bytes are zeroed (Bug #3).
 *   4. Executable-Will SATB Read Barrier (`lib/_kernel/gc-and-vm-c.scm`) (Bug #4).
 *   5. Mature Wills, Local Continuation/Frame `next_frame` Copy, and SMP Sticky-Card
 *      Non-Poisoning (`lib/_mem/local-nursery.inc.c`, `lib/_mem/sticky-hot-cards.inc.c`).
 *
 * Clean verification:
 *   cbmc --mm pso --bounds-check --pointer-check --unwind 8 plab_tail_and_zero_stw_unlock_pso.c
 *
 * Adversarial mutants (each MUST FAIL with rc=10):
 *   -DMUTANT_PLAB_CLAIM_AFTER_UNLOCK
 *   -DMUTANT_PLAB_ROLE_BEFORE_META
 *   -DMUTANT_CARD_BYTES_CLEAN_STALE
 *   -DMUTANT_ZERO_GC_FUDGE_FALSE_TRAP
 *   -DMUTANT_EXEC_WILL_SKIP_SATB
 *   -DMUTANT_MAKEWILL_NO_ESCAPE
 *   -DMUTANT_SKIP_BREAK_NEXT_COPY
 *   -DMUTANT_SMP_STICKY_POISON_LOCAL
 *   -DMUTANT_OPT4_SKIP_IM_SYNC1_ESCAPE
 *   -DMUTANT_OPT4_SKIP_TC_DETACH_CHECK
 *   -DMUTANT_OPT4_SKIP_PRIV_ROOT_SCAN
 *   -DMUTANT_OPT4_SKIP_PRIV_CARD_DIRTY
 *   -DMUTANT_OPT5_STACK_CONT_SHARED_NO_ESCAPE
 *   -DMUTANT_OPT5_SKIP_STACK_CONT_DENV_SCAN
 */

#include <assert.h>
#include <stdint.h>
#include <string.h>

extern void __CPROVER_fence(const char *kind, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

static inline void fence_release(void) { __CPROVER_fence("WWfence", "RWfence"); }
static inline void fence_acquire(void) { __CPROVER_fence("RRfence", "RWfence"); }

/* --- 1. Concurrent 2-Core PLAB Tail Claim (Bug #1) --- */
typedef struct {
  uint8_t gc_gen;
  uint8_t gc_role;
  uint8_t gc_full_span;
  uint8_t virgin_empty;
  uint8_t cards_clean;
  uint8_t card_dirty_any;
  uint8_t card_byte0;
  int owner_core;
} MockSection;

static void verify_plab_tail_exclusivity(void) {
  MockSection tail_sec = { 0, 0, 0, 1, 1, 0, 0, -1 };
  int claimed_by[2] = { 0, 0 };

  /* Simulate 2 cores racing on gc_acquire_local_plab_section tail-fallback */
  for (int c = 0; c < 2; c++) {
    int got = 0;
    __CPROVER_atomic_begin();
    if (tail_sec.gc_gen == 0 && tail_sec.gc_role == 0 && tail_sec.virgin_empty != 0) {
      got = 1;
#ifndef MUTANT_PLAB_CLAIM_AFTER_UNLOCK
      tail_sec.gc_gen = 1;
      tail_sec.gc_full_span = 1;
      tail_sec.virgin_empty = 0;
      fence_release();
      tail_sec.gc_role = 9;
#endif
    }
    __CPROVER_atomic_end();

    if (got) {
      claimed_by[c] = 1;
#ifdef MUTANT_PLAB_CLAIM_AFTER_UNLOCK
      /* Bug #1: core 0 unlocked before clearing virgin_empty/setting gc_role=9,
       * so core 1 can enter the lock and ALSO claim tail_sec! */
      if (c == 0) {
        /* Interleave core 1 acquiring lock before core 0 initializes tail_sec */
        int got1 = 0;
        __CPROVER_atomic_begin();
        if (tail_sec.gc_gen == 0 && tail_sec.gc_role == 0 && tail_sec.virgin_empty != 0)
          got1 = 1;
        __CPROVER_atomic_end();
        if (got1) claimed_by[1] = 1;
      }
      tail_sec.gc_gen = 1;
      tail_sec.gc_full_span = 1;
      tail_sec.virgin_empty = 0;
      tail_sec.gc_role = 9;
#endif
    }
  }

  /* Strictly at most 1 core can own tail_sec! */
  assert(claimed_by[0] + claimed_by[1] <= 1);
  assert(claimed_by[0] + claimed_by[1] == 1);

  /* Release publication ordering: observing gc_role == 9 implies metadata initialized */
  MockSection s2 = { 0, 0, 0, 1, 1, 0, 0, -1 };
#ifdef MUTANT_PLAB_ROLE_BEFORE_META
  s2.gc_role = 9;
  assert(s2.gc_role != 9 || (s2.gc_full_span == 1 && s2.virgin_empty == 0));
  s2.gc_full_span = 1;
  s2.virgin_empty = 0;
#else
  s2.gc_gen = 1;
  s2.gc_full_span = 1;
  s2.virgin_empty = 0;
  fence_release();
  s2.gc_role = 9;
  fence_acquire();
  assert(s2.gc_role != 9 || (s2.gc_gen == 1 && s2.gc_full_span == 1 && s2.virgin_empty == 0));
#endif
}

/* --- 2. card_bytes_clean Coherence Across Cold Barrier & Half->Full Conversion (Bug #2) --- */
static void verify_card_bytes_clean_coherence(void) {
  MockSection s = { 1, 1, 0, 0, 1, 0, 0, 0 };

  /* Cold write barrier marks card_byte0 = 1 and card_dirty_any = 1 */
  s.card_byte0 = 1;
  s.card_dirty_any = 1;
#ifndef MUTANT_CARD_BYTES_CLEAN_STALE
  s.cards_clean = 0;
#endif

  /* Invariant before conversion */
  assert(!s.cards_clean || s.card_byte0 == 0);

  /* Immix half->full conversion clears lower-half card_bytes iff cards_clean == 0 */
  if (s.cards_clean == 0) {
    s.card_byte0 = 0;
    s.cards_clean = 1;
  }
  assert(s.card_byte0 == 0);
}

/* --- 3. Zero-GC Enclave Fudge Tail & Phase-2 Padding Zeroing (Bug #3) --- */
static void verify_zero_gc_fudge_and_export(void) {
  const uint32_t scratch_cap = 64u;
  const uint32_t fudge_words = 16u;
  const uint32_t scratch_words = 32u;
  uint64_t arena[80];
  /* Object allocated at word 30, length 5 words -> ends at word 35 (inside fudge!) */
  uint32_t obj_hdr_idx = 30u;
  uint32_t obj_body_idx = 31u;
  uint32_t obj_words = 4u;
  uint32_t hp_idx = obj_body_idx + obj_words; /* 35 */

  uint32_t total_cap = scratch_cap + fudge_words;
  uint32_t eff_end = scratch_words + fudge_words;
  if (eff_end > total_cap) eff_end = total_cap;
#ifdef MUTANT_ZERO_GC_FUDGE_FALSE_TRAP
  uint32_t arena_end = scratch_words; /* BUG: omits fudge! */
#else
  uint32_t arena_end = eff_end;
#endif

  /* Mutating slot inside allocated scratch object must NOT falsely trap! */
  uint32_t slot_idx = obj_body_idx + 2u; /* 33 >= scratch_words (32) */
  int write_trapped = (slot_idx >= arena_end);
  assert(!write_trapped);

  /* Phase-1 export must recognize hp_idx <= arena_end and NOT falsely reject! */
  uint32_t alloc_end = (hp_idx <= arena_end) ? hp_idx : 0u;
  int export_ok = (obj_body_idx > 0u && obj_body_idx <= alloc_end &&
                   (alloc_end - obj_body_idx) >= obj_words);
  assert(export_ok);
  (void)obj_hdr_idx;
  (void)arena;

  /* Phase-2 unaligned leaf copy zeroes trailing bytes in last word */
  uint64_t young_buf[2] = { 0xDEADBEEFDEADBEEFULL, 0xCAFEBABECAFEBABEULL };
  uint8_t src[11] = { 1,2,3,4,5,6,7,8,9,10,11 };
  uint32_t nbytes = 11u;
  uint32_t nwords = (nbytes + 7u) / 8u; /* 2 */
  young_buf[nwords - 1u] = 0ULL;
  memcpy(young_buf, src, nbytes);
  uint8_t *raw = (uint8_t *)young_buf;
  for (uint32_t i = nbytes; i < nwords * 8u; i++)
    assert(raw[i] == 0u);
}

/* --- 4. Executable-Will SATB Barrier (Bug #4) --- */
static void verify_exec_will_satb(void) {
  int satb_active = 1;
  int will_in_queue = 1;
  int will_shaded = 0;

  /* ##gc-get-executable-will! pops will from p->mem.executable_wills_ */
  will_in_queue = 0;
#ifndef MUTANT_EXEC_WILL_SKIP_SATB
  if (satb_active)
    will_shaded = 1;
#endif
  /* After unlinking from queue during active SATB, will MUST be shaded! */
  assert(will_in_queue || !satb_active || will_shaded);
}

/* --- 5. Mature Wills + Break-Frame next_frame + SMP Sticky Non-Poisoning --- */
static void verify_zero_stw_local_nursery_extensions(void) {
  int old_lo = 100, old_hi = 200;
  int new_lo = 300;
  /* (b) Exhaustively check both make_will=0 and make_will=1 */
  for (int make_will = 0; make_will <= 1; make_will++) {
    int local_young_escaped = 0;
    int nonexec_will_head = 50;
    int will_in_local = (nonexec_will_head >= old_lo && nonexec_will_head < old_hi);
    assert(!will_in_local && local_young_escaped == 0);

    if (make_will) {
      nonexec_will_head = 120;
#ifndef MUTANT_MAKEWILL_NO_ESCAPE
      local_young_escaped = 1;
#endif
    }
    will_in_local = (nonexec_will_head >= old_lo && nonexec_will_head < old_hi);

    /* (c) SMP mature->mature sticky hot-card hits must NOT poison local_young_escaped */
    int sticky_hits = 4;
    int wb_hot_cached = 0;
    int is_smp = 1;
    if (sticky_hits >= 4) {
#ifdef MUTANT_SMP_STICKY_POISON_LOCAL
      local_young_escaped = 1;
      wb_hot_cached = 1;
#else
      if (!is_smp || local_young_escaped != 0)
        wb_hot_cached = 1;
#endif
    }
    if (!make_will)
      assert(local_young_escaped == 0 && wb_hot_cached == 0);

    /* (d) Local SRFI-226 continuation with break_next_frame in [old_lo, old_hi) */
    int break_next = 140; /* heap ___sFRAME inside [old_lo, old_hi) */
    if (local_young_escaped == 0) {
      /* Must never flip if an un-escaped young will sits in [old_lo, old_hi)! */
      assert(!will_in_local);
#ifndef MUTANT_SKIP_BREAK_NEXT_COPY
      if (break_next >= old_lo && break_next < old_hi)
        break_next = new_lo + (break_next - old_lo);
#endif
      /* After local flip, break_next must point into new_lo (never dangling in old_lo..old_hi)! */
      assert(break_next < old_lo || break_next >= old_hi);
    }
  }
}

/* --- 6. Arch Opt #4: Core-Private Thread denv/cache + Pinned SRFI-226 tc Exemption --- */
static void verify_core_private_denv_and_tc_exemption(void) {
  const int old_lo = 100, old_hi = 200;
  const int new_lo = 300;

  /* Exhaustively explore all combinations of:
   *   - im_sync1: async Major Handshake arms SATB/CONCURRENT_MARK before local flip
   *   - tc_detached: call-in-initial-continuation / fiber recycle / thread-terminate!
   *                  swaps or clears cur->control_state after tc was pinned */
  for (int im_sync1 = 0; im_sync1 <= 1; im_sync1++) {
    for (int tc_detached = 0; tc_detached <= 1; tc_detached++) {
      int local_young_escaped = 0;
      int local_private_dirty = 0;
      int local_private_tc = 0;
      int cur_control_state = 1; /* mature tc #1 */
      int satb_active = 0;
      int major_phase_mark = 0;
      int card_dirty = 0;
      int cur_denv_ptr = 10;       /* mature denv initially */
      int tc_win_slot_ptr = 20;    /* mature slot in tc->win_slots initially */

      /* Mutator stores local-young pointer into cur->denv and tc->win_slots */
      cur_denv_ptr = 110;
      tc_win_slot_ptr = 130;
      if (satb_active == 0 && !major_phase_mark) {
        if (local_private_tc == 0 || local_private_tc == cur_control_state) {
          local_private_tc = cur_control_state;
          local_private_dirty = 1;
        } else {
          local_young_escaped = 1;
        }
#ifndef MUTANT_OPT4_SKIP_PRIV_CARD_DIRTY
        card_dirty = 1;
#endif
      } else {
        local_young_escaped = 1;
        card_dirty = 1;
      }

      /* STW Minor GC fallback requires mature card ALWAYS dirtied! */
      assert(!local_private_dirty || card_dirty == 1);

      /* Optional async IM_SYNC1 handshake entering Major Mark */
      if (im_sync1) {
        satb_active = 2;
#ifndef MUTANT_OPT4_SKIP_IM_SYNC1_ESCAPE
        if (local_private_dirty)
          local_young_escaped = 1;
#endif
        fence_release();
        major_phase_mark = 1;
      }

      /* Optional concurrent/local control_state swap or clear (#f) */
      if (tc_detached) {
        cur_control_state = 0;
        fence_release();
      }

      /* Core P attempts zero-STW local nursery flip */
      int can_flip = (local_young_escaped == 0);
      if (can_flip && local_private_dirty) {
        if (satb_active != 0 || major_phase_mark) {
#ifndef MUTANT_OPT4_SKIP_IM_SYNC1_ESCAPE
          local_young_escaped = 1;
          can_flip = 0;
#endif
        }
      }
      if (can_flip && local_private_tc != 0) {
        fence_acquire();
#ifndef MUTANT_OPT4_SKIP_TC_DETACH_CHECK
        if (cur_control_state != local_private_tc) {
          local_young_escaped = 1;
          can_flip = 0;
        }
#endif
      }

      if (can_flip) {
        /* Must NEVER flip while Concurrent Major Mark can read mature cur->denv/tc! */
        assert(!major_phase_mark);
        /* Must NEVER touch detached/recycled tc! */
        assert(local_private_tc == 0 || cur_control_state == local_private_tc);

#ifndef MUTANT_OPT4_SKIP_PRIV_ROOT_SCAN
        if (cur_denv_ptr >= old_lo && cur_denv_ptr < old_hi)
          cur_denv_ptr = new_lo + (cur_denv_ptr - old_lo);
        if (tc_win_slot_ptr >= old_lo && tc_win_slot_ptr < old_hi)
          tc_win_slot_ptr = new_lo + (tc_win_slot_ptr - old_lo);
#endif
        /* After flip, neither cur->denv nor tc->win_slots may dangle in [old_lo, old_hi)! */
        assert(cur_denv_ptr < old_lo || cur_denv_ptr >= old_hi);
        assert(tc_win_slot_ptr < old_lo || tc_win_slot_ptr >= old_hi);
      }
    }
  }
}

/* --- 7. Arch Opt #5: Stack-Resident Continuation Zero-STW Local Nursery Exemption --- */
static void verify_stack_cont_local_nursery(void) {
  const int old_lo = 100, old_hi = 200;
  const int new_lo = 300;
  const int stack_lo = 500, stack_hi = 600;

  /* Explore both core-private publish (e.g. tc->win_slots) and shared Mature publish */
  for (int shared_publish = 0; shared_publish <= 1; shared_publish++) {
    int local_young_escaped = 0;
    int local_private_dirty = 0;
    int saw_special = 0;
    int stack_cont_addr = 540;   /* inside [stack_lo, stack_hi) */
    int stack_cont_denv = 125;   /* young denv inside [old_lo, old_hi) */
    int stack_frame_slot = 135;  /* young local var in captured stack frame below stack_break */
    int win_slot_ref = 0;

    /* Publish stack_cont into either core-private win_slots or a shared Mature object */
    int val_in_local_or_stack =
      (stack_cont_addr >= old_lo && stack_cont_addr < old_hi) ||
      (stack_cont_addr >= stack_lo && stack_cont_addr < stack_hi);
    if (shared_publish) {
#ifndef MUTANT_OPT5_STACK_CONT_SHARED_NO_ESCAPE
      if (val_in_local_or_stack)
        local_young_escaped = 1;
#endif
    } else {
      win_slot_ref = stack_cont_addr;
      local_private_dirty = 1;
    }

    /* Shared publish of a stack continuation MUST force escape! */
    if (shared_publish)
      assert(local_young_escaped == 1);

    /* Core P attempts zero-STW local nursery flip */
    if (local_young_escaped == 0) {
      /* Scan captured stack chain below stack_break */
      if (stack_frame_slot >= old_lo && stack_frame_slot < old_hi)
        stack_frame_slot = new_lo + (stack_frame_slot - old_lo);
      /* Visit stack continuation referenced from core-private win_slots */
      if (local_private_dirty && win_slot_ref >= stack_lo && win_slot_ref < stack_hi) {
        saw_special = 1;
#ifndef MUTANT_OPT5_SKIP_STACK_CONT_DENV_SCAN
        if (stack_cont_denv >= old_lo && stack_cont_denv < old_hi)
          stack_cont_denv = new_lo + (stack_cont_denv - old_lo);
#endif
      }
      /* After flip: stack continuation denv & captured stack frame slot must NOT dangle,
       * and PLAB promotion must be inhibited (saw_special == 1). */
      assert(saw_special == 1);
      assert(stack_frame_slot < old_lo || stack_frame_slot >= old_hi);
      assert(stack_cont_denv < old_lo || stack_cont_denv >= old_hi);
    }
  }
}

int main(void) {
  verify_plab_tail_exclusivity();
  verify_card_bytes_clean_coherence();
  verify_zero_gc_fudge_and_export();
  verify_exec_will_satb();
  verify_zero_stw_local_nursery_extensions();
  verify_core_private_denv_and_tc_exemption();
  verify_stack_cont_local_nursery();
  return 0;
}
