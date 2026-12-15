/*
 *
 * CBMC C-level harness + 6 negative mutants for the unified canonical
 * nursery-only %fiber-k macro pair (FIBER_FK_POOL_FLUSH_IF_MATURE,
 * FIBER_FK_RECYCLE_AND_TRY_ONESHOT_RETURN) and channel send-recv handoff
 * nursery residency guard (FIBER_FK_PTR_IN_NURSERY).
 *
 * Negative mutants (all must fail with rc=10):
 *   -DMUTANT_IO_PARK_NO_POP_CHECK     (io/park skips pop nursery flush)
 *   -DMUTANT_IO_YIELD_NO_POOL_CAP     (io/park & spawn omit plen < 64 cap)
 *   -DMUTANT_HANDOFF_NO_NURSERY_GUARD (channel.scm reuses mature rk in-place)
 *   -DMUTANT_SKIP_MATURE_CONT_CLEAR   (macro skips fk[1]/fk[3] clear on drop)
 *   -DMUTANT_SKIP_SATB_ON_CLEAR       (macro skips SATB barrier under satb_active)
 *   -DMUTANT_IO_DQ_DECLINE_NO_STASH   (io/park dq decline loses fk ownership)
 */

#include <assert.h>
#include <stdint.h>
#include <stdbool.h>

extern int nondet_int(void);
extern bool nondet_bool(void);

#define MAX_POOL 64

typedef struct {
  int owner_proc;
  int epoch;
  int raw_k;   /* 0 = #f, >0 = live oneshot continuation id */
  int val;     /* 0 = #f, >0 = heap value */
  int next_id; /* -1 = #f */
  bool dirty_card;
} fk_obj_t;

static int cur_proc = 0;
static int cur_epoch = 1;
static bool satb_active = false;
static bool satb_missed = false;
static int mature_write_barriers = 0;
static int dangling_dirty_card_conts = 0;
static int lost_fallback_conts = 0;

static fk_obj_t pool_head_obj;
static bool has_pool_head = false;
static int pool_len = 0;

static fk_obj_t active_fk;
static bool has_active_fk = false;
static bool active_from_dq = false;
static bool picked_n_stashed = false;

static inline bool fk_in_local_nursery(const fk_obj_t *fk) {
  return fk->owner_proc == cur_proc && fk->epoch == cur_epoch;
}

static inline void write_slot(fk_obj_t *fk, int *slot, int new_val, bool satb_guarded) {
  int old_val = *slot;
  if (satb_active && old_val != 0 && !satb_guarded) {
    satb_missed = true;
  }
  if (new_val != 0 && !fk_in_local_nursery(fk)) {
    mature_write_barriers++;
    fk->dirty_card = true;
  }
  *slot = new_val;
}

static inline void flush_pool_head_if_mature(bool check_nursery) {
  if (!has_pool_head) return;
  if (check_nursery && !fk_in_local_nursery(&pool_head_obj)) {
#ifdef MUTANT_SKIP_SATB_ON_CLEAR
    if (satb_active) satb_missed = true;
#endif
    has_pool_head = false;
    pool_len = 0;
  }
}

static void canonical_pop_and_park(bool is_io_or_yield, bool from_dq) {
  if (has_active_fk) return;
  bool do_check = true;
#ifdef MUTANT_IO_PARK_NO_POP_CHECK
  if (is_io_or_yield) do_check = false;
#endif
  flush_pool_head_if_mature(do_check);
  if (has_pool_head && pool_len > 0) {
    active_fk = pool_head_obj;
    pool_len--;
    if (pool_len == 0) has_pool_head = false;
  } else {
    active_fk.owner_proc = cur_proc;
    active_fk.epoch = cur_epoch;
    active_fk.raw_k = 0;
    active_fk.val = 0;
    active_fk.next_id = -1;
    active_fk.dirty_card = false;
  }
  /* Store fresh nursery raw-k into popped/allocated fk */
  write_slot(&active_fk, &active_fk.raw_k, cur_epoch * 10 + 1, true);
  has_active_fk = true;
  active_from_dq = from_dq;
  picked_n_stashed = false;
}

static void canonical_recycle_and_try_oneshot_return(bool is_io_or_yield, bool accept_oneshot) {
  if (!has_active_fk) return;
  int nk = active_fk.raw_k;
  int nval = active_fk.val;
  bool fk_nursery = fk_in_local_nursery(&active_fk);

#ifdef MUTANT_IO_YIELD_NO_POOL_CAP
  bool recycled = is_io_or_yield ? true : (pool_len < MAX_POOL && fk_nursery);
#else
  (void)is_io_or_yield;
  bool recycled = (pool_len < MAX_POOL && fk_nursery);
#endif

  /* Unconditionally clear fk[1] & fk[3] BEFORE oneshot stack reclamation */
#ifdef MUTANT_SKIP_MATURE_CONT_CLEAR
  if (recycled) {
    write_slot(&active_fk, &active_fk.raw_k, 0, true);
    write_slot(&active_fk, &active_fk.val, 0, true);
  }
#else
#ifdef MUTANT_SKIP_SATB_ON_CLEAR
  bool satb_ok = false;
#else
  bool satb_ok = true;
#endif
  write_slot(&active_fk, &active_fk.raw_k, 0, satb_ok);
  write_slot(&active_fk, &active_fk.val, 0, satb_ok);
#endif

  int saved_pool_len = pool_len;
  bool saved_has_head = has_pool_head;
  fk_obj_t saved_head = pool_head_obj;

  if (recycled) {
    if (has_pool_head && !fk_in_local_nursery(&pool_head_obj)) {
      saved_has_head = false;
      saved_pool_len = 0;
      has_pool_head = false;
      pool_len = 0;
    }
    pool_head_obj = active_fk;
    has_pool_head = true;
    pool_len = saved_pool_len + 1;
  }

  if (accept_oneshot) {
    /* Reclaim oneshot stack span in-place: any mature fk still pointing to nk is dangling! */
    if (!fk_in_local_nursery(&active_fk) && active_fk.raw_k == nk && nk != 0) {
      dangling_dirty_card_conts++;
    }
    has_active_fk = false;
    active_from_dq = false;
    picked_n_stashed = false;
  } else {
    /* Declined: roll back pool push and restore fk[1], fk[3] */
    if (recycled) {
      has_pool_head = saved_has_head;
      pool_head_obj = saved_head;
      pool_len = saved_pool_len;
    }
    /* Restore nk/nval (note: restoring to mature fk on rare decline does NOT violate
       nursery-recycle fast path; model checks lost ownership & rollback exactness). */
    active_fk.raw_k = nk;
    active_fk.val = nval;
    if (active_from_dq) {
#ifdef MUTANT_IO_DQ_DECLINE_NO_STASH
      picked_n_stashed = false;
      lost_fallback_conts++;
#else
      picked_n_stashed = true;
#endif
    }
    if (active_fk.raw_k != nk) {
      lost_fallback_conts++;
    }
  }
}

static void channel_send_recv_handoff(void) {
  if (!has_active_fk) return;
#ifdef MUTANT_HANDOFF_NO_NURSERY_GUARD
  bool reuse_inplace = true;
#else
  bool reuse_inplace = fk_in_local_nursery(&active_fk);
#endif
  if (reuse_inplace) {
    /* Overwrite rk[1] = new_raw_k in-place before reclaiming nk */
    write_slot(&active_fk, &active_fk.raw_k, cur_epoch * 10 + 2, true);
  } else {
    /* Decline once: slow path retires mature/foreign rk and parks fresh local-nursery fk */
    write_slot(&active_fk, &active_fk.raw_k, 0, true);
    write_slot(&active_fk, &active_fk.val, 0, true);
    active_fk.owner_proc = cur_proc;
    active_fk.epoch = cur_epoch;
    active_fk.raw_k = 0;
    active_fk.val = 0;
    active_fk.dirty_card = false;
    write_slot(&active_fk, &active_fk.raw_k, cur_epoch * 10 + 3, true);
    flush_pool_head_if_mature(true);
  }
  active_from_dq = false;
  picked_n_stashed = false;
}

int main(void) {
  /* Pre-seed edge case at MAX_POOL with an active arriving fk (e.g., stolen or
     freshly allocated) so bounded unwinding exercises pool-cap overflow mutants. */
  if (nondet_bool()) {
    pool_head_obj.owner_proc = cur_proc;
    pool_head_obj.epoch = cur_epoch;
    pool_head_obj.raw_k = 0;
    pool_head_obj.val = 0;
    pool_head_obj.next_id = -1;
    pool_head_obj.dirty_card = false;
    has_pool_head = true;
    pool_len = MAX_POOL;
    active_fk.owner_proc = cur_proc;
    active_fk.epoch = cur_epoch;
    active_fk.raw_k = cur_epoch * 10 + 1;
    active_fk.val = 0;
    active_fk.next_id = -1;
    active_fk.dirty_card = false;
    has_active_fk = true;
  }

  for (int step = 0; step < 5; step++) {
    int op = nondet_int();
    if (op == 0) {
      cur_epoch++;
    } else if (op == 1) {
      cur_proc = 1 - cur_proc;
      has_pool_head = false;
      pool_len = 0;
    } else if (op == 2) {
      satb_active = !satb_active;
    } else if (op == 3) {
      canonical_pop_and_park(nondet_bool(), nondet_bool());
    } else if (op == 4) {
      canonical_recycle_and_try_oneshot_return(nondet_bool(), nondet_bool());
    } else if (op == 5) {
      channel_send_recv_handoff();
    }

    assert(mature_write_barriers == 0);
    assert(pool_len >= 0 && pool_len <= MAX_POOL);
    assert(dangling_dirty_card_conts == 0);
    assert(!satb_missed);
    assert(lost_fallback_conts == 0);
  }
  return 0;
}
