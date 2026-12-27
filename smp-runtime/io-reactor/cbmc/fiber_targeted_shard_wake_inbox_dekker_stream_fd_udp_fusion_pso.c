/*
 * protocol (runtime / runtime):
 * CBMC 6.11 PSO Weak-Memory Verification Model (`--mm pso --unwind 8`) for:
 * H0: Exact-shard targeted I/O driver wake (`io_driver_wid_arr` +
 * `fiber_parker_wake_io_drivers_for_mask`) on a 2-shard reactor where
 * Worker 0 sleeps on shard 0 and Worker 1 enters `mark_sleeping` on shard 1
 * concurrently with a sender pushing to Worker 1's private inbox +
 * `force-cover?` own-inbox Dekker check in `%io-park-and-poll-driver!`.
 * H1: Strict `fiber_io_driver_clear_sleeping` teardown ordering
 * (`driver_sleeping = 0` BEFORE `driver_wid = -1`) racing with concurrent
 * targeted-wake observer.
 * H2: Unified stream/fd/udp negative-fixnum codec roundtrip, fused acquire
 * `closed` UDP send-to check, and multi-iteration partial-progress byte
 * conservation.
 *
 * Mutant Kill Suite (8 mutants, all MUST FAIL with RC=10):
 * -DMUTANT=1: Legacy wake_io_driver_once (wakes shard 0, misses shard 1!)
 * -DMUTANT=2: Omit force-cover? own-inbox Dekker check
 * -DMUTANT=3: Relax mark_sleeping io_driver_bits store (PSO lost wake)
 * -DMUTANT=4: Clear driver_wid = -1 BEFORE clearing driver_sleeping = 0
 * -DMUTANT=5: Relax sender inbox_count store (PSO lost wake)
 * -DMUTANT=6: Wrong seen_gen decode offset (-1000000 - seen instead of -(seen+1))
 * -DMUTANT=7: Omit acquire closed check in fused UDP send-to fast path
 * -DMUTANT=8: Drop partial-progress offset accumulation in unified read-exact loop
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern void __CPROVER_assume(_Bool);
extern void __CPROVER_fence(const char *, const char *, const char *,
                            const char *, const char *);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);

static inline void fence_sc(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WRcumul");
}

static inline uint32_t load_sc_u32(volatile uint32_t *p) {
  fence_sc();
  uint32_t v = *p;
  fence_sc();
  return v;
}

static inline void store_sc_u32(volatile uint32_t *p, uint32_t v) {
  fence_sc();
  *p = v;
  fence_sc();
}

static inline int load_acq_int(volatile int *p) {
  int v = *p;
  __CPROVER_fence("RRfence", "RWfence", "", "", "");
  return v;
}

static inline void store_rel_int(volatile int *p, int v) {
  __CPROVER_fence("WWfence", "RWfence", "", "", "");
  *p = v;
}

static inline uint32_t fetch_or_sc_u32(volatile uint32_t *p, uint32_t bit) {
  fence_sc();
  __CPROVER_atomic_begin();
  uint32_t old = *p;
  *p = old | bit;
  __CPROVER_atomic_end();
  fence_sc();
  return old;
}

static inline uint32_t fetch_and_rel_u32(volatile uint32_t *p, uint32_t mask) {
  __CPROVER_fence("WWfence", "RWfence", "", "", "");
  __CPROVER_atomic_begin();
  uint32_t old = *p;
  *p = old & mask;
  __CPROVER_atomic_end();
  return old;
}

static inline int cas_sc_u32(volatile uint32_t *p, uint32_t exp, uint32_t des) {
  int ok = 0;
  fence_sc();
  __CPROVER_atomic_begin();
  if (*p == exp) {
    *p = des;
    ok = 1;
  }
  __CPROVER_atomic_end();
  fence_sc();
  return ok;
}

/* =========================================================================
 * H0: 2-shard targeted wake + force-cover? own-inbox Dekker check under PSO
 * ========================================================================= */
static volatile int      h0_wid0 = 0;
static volatile int      h0_wid1 = -1;
static volatile uint32_t h0_slp0 = 1u;
static volatile uint32_t h0_slp1 = 0u;
static volatile uint32_t h0_wake0 = 0u;
static volatile uint32_t h0_wake1 = 0u;
static volatile uint32_t h0_drv_bits = 1u; /* bit 0 set: Worker 0 sleeping on shard 0 */
static volatile uint32_t h0_inbox1 = 0u;
static volatile uint32_t h0_w1_aborted = 0u;
static volatile uint32_t h0_w1_in_kq = 0u;
static volatile uint32_t h0_w1_done = 0u;
static volatile uint32_t h0_snd_done = 0u;

static void h0_mark_sleeping_sh1(void) {
  store_rel_int(&h0_wid1, 1);
#if MUTANT == 3
  /* Relaxed without fence: PSO may reorder store past own-inbox load */
  h0_slp1 = 1u;
  h0_drv_bits = h0_drv_bits | 2u;
#else
  store_sc_u32(&h0_slp1, 1u);
  fetch_or_sc_u32(&h0_drv_bits, 2u);
#endif
}

static void h0_clear_sleeping_sh1(void) {
  store_sc_u32(&h0_slp1, 0u);
  fetch_and_rel_u32(&h0_drv_bits, ~2u);
  store_rel_int(&h0_wid1, -1);
}

static void h0_wake_for_mask(uint32_t hit_mask) {
#if MUTANT == 1
  /* Legacy wake_io_driver_once: wakes shard 0 (wrong worker!) and returns */
  if (load_sc_u32(&h0_slp0) == 1u && cas_sc_u32(&h0_slp0, 1u, 2u)) {
    store_sc_u32(&h0_wake0, 1u);
    return;
  }
  if (load_sc_u32(&h0_slp1) == 1u && cas_sc_u32(&h0_slp1, 1u, 2u)) {
    store_sc_u32(&h0_wake1, 1u);
    return;
  }
#else
  int dw0 = load_acq_int(&h0_wid0);
  if (dw0 >= 0 && dw0 < 2 && ((hit_mask & (1u << (unsigned int)dw0)) != 0u)) {
    if (load_sc_u32(&h0_slp0) == 1u && cas_sc_u32(&h0_slp0, 1u, 2u)) {
      store_sc_u32(&h0_wake0, 1u);
    }
  }
  int dw1 = load_acq_int(&h0_wid1);
  if (dw1 >= 0 && dw1 < 2 && ((hit_mask & (1u << (unsigned int)dw1)) != 0u)) {
    if (load_sc_u32(&h0_slp1) == 1u && cas_sc_u32(&h0_slp1, 1u, 2u)) {
      store_sc_u32(&h0_wake1, 1u);
    }
  }
#endif
}

static void h0_worker1(void) {
  h0_mark_sleeping_sh1();
#if MUTANT == 2
  uint32_t has_ib = 0u;
#elif MUTANT == 3
  /* No SC fence between h0_drv_bits store and h0_inbox1 load: PSO lost wake! */
  uint32_t has_ib = (h0_inbox1 > 0u) ? 1u : 0u;
#else
  uint32_t has_ib = (load_sc_u32(&h0_inbox1) > 0u) ? 1u : 0u;
#endif
  if (has_ib) {
    store_sc_u32(&h0_w1_aborted, 1u);
    h0_clear_sleeping_sh1();
  } else {
    store_sc_u32(&h0_w1_in_kq, 1u);
  }
  store_sc_u32(&h0_w1_done, 1u);
}

static void h0_sender(void) {
#if MUTANT == 5
  /* Relaxed without fence: PSO may reorder store past io_driver_bits load */
  h0_inbox1 = 1u;
  uint32_t bits = h0_drv_bits;
#else
  store_sc_u32(&h0_inbox1, 1u);
  uint32_t bits = load_sc_u32(&h0_drv_bits);
#endif
  uint32_t hit = 2u & bits;
  if (hit != 0u) {
    h0_wake_for_mask(hit);
  }
  store_sc_u32(&h0_snd_done, 1u);
}

/* =========================================================================
 * H1: Strict clear_sleeping teardown ordering (driver_sleeping=0 BEFORE wid=-1)
 * ========================================================================= */
static volatile int      h1_wid1 = 1;
static volatile uint32_t h1_slp1 = 1u;
static volatile uint32_t h1_drv_bits = 3u;
static volatile uint32_t h1_bad = 0u;
static volatile uint32_t h1_obs_done = 0u;
static volatile uint32_t h1_clr_done = 0u;

static void h1_observer(void) {
  /* Matches fiber_parker_wake_io_shards order: load_acq(driver_wid) BEFORE load_sc(driver_sleeping).
   * Whenever driver_wid has been cleared (!= 1), driver_sleeping MUST already be 0 (never 1). */
  int dw = load_acq_int(&h1_wid1);
  if (dw != 1 && load_sc_u32(&h1_slp1) == 1u) {
    store_sc_u32(&h1_bad, 1u);
  }
  store_sc_u32(&h1_obs_done, 1u);
}

static void h1_clearer(void) {
#if MUTANT == 4
  /* Buggy mutant: clears driver_wid BEFORE clearing driver_sleeping */
  store_rel_int(&h1_wid1, -1);
  store_sc_u32(&h1_slp1, 0u);
  fetch_and_rel_u32(&h1_drv_bits, ~2u);
#else
  store_sc_u32(&h1_slp1, 0u);
  fetch_and_rel_u32(&h1_drv_bits, ~2u);
  store_rel_int(&h1_wid1, -1);
#endif
  store_sc_u32(&h1_clr_done, 1u);
}

/* =========================================================================
 * H2: Unified stream/fd/udp codec, fused UDP acquire closed, partial progress
 * ========================================================================= */
static volatile uint32_t h2_udp_closed = 0u;
static volatile uint32_t h2_udp_done = 0u;

static void h2_closer(void) {
  store_sc_u32(&h2_udp_closed, 1u);
  store_sc_u32(&h2_udp_done, 1u);
}

static void verify_h2(void) {
  int seen = nondet_int();
  __CPROVER_assume(seen >= -1 && seen < 100000000);
  int enc_seen = -1000000 - (seen + 1);
  assert(enc_seen <= -1000000);
#if MUTANT == 6
  int dec_seen = -1000000 - enc_seen;
#else
  int dec_seen = (-1000000 - enc_seen) - 1;
#endif
  assert(dec_seen == seen);

  /* Fused UDP acquire closed check after concurrent close */
  h2_closer();
  __CPROVER_assume(load_sc_u32(&h2_udp_done) == 1u);
  int udp_did_send = 0;
  int udp_rc = 0;
#if MUTANT == 7
  udp_did_send = 1;
  udp_rc = 64;
#else
  uint32_t cl = h2_udp_closed;
  __CPROVER_fence("RRfence", "RWfence", "", "", "");
  if (cl != 0u) {
    udp_rc = -999999;
  } else {
    udp_did_send = 1;
    udp_rc = 64;
  }
#endif
  assert(udp_rc == -999999 && udp_did_send == 0);

  /* Unified read-exact partial-progress retry conservation */
  int start = 0, end = 64, pos = start;
  int d1 = nondet_int();
  __CPROVER_assume(d1 >= 1 && d1 < 64);
  int rc1 = 100000000 + d1;
  assert(rc1 >= 100000000 && rc1 < 200000000);
#if MUTANT == 8
  (void)rc1;
#else
  pos = pos + (rc1 - 100000000);
#endif
  int rc2 = end - pos;
  int total = (pos + rc2) - start;
  assert(pos == d1);
  assert(total == end - start);
}

int main(void) {
  /* H0 */
  __CPROVER_ASYNC_1: h0_worker1();
  __CPROVER_ASYNC_2: h0_sender();
  __CPROVER_assume(load_sc_u32(&h0_w1_done) == 1u);
  __CPROVER_assume(load_sc_u32(&h0_snd_done) == 1u);

  assert(load_sc_u32(&h0_wake0) == 0u);
  assert(load_sc_u32(&h0_slp0) == 1u);
  if (load_sc_u32(&h0_w1_in_kq) == 1u) {
    assert(load_sc_u32(&h0_wake1) == 1u);
    assert(load_sc_u32(&h0_slp1) == 2u);
  } else {
    assert(load_sc_u32(&h0_w1_aborted) == 1u);
  }

  /* H1 */
  __CPROVER_ASYNC_3: h1_observer();
  __CPROVER_ASYNC_4: h1_clearer();
  __CPROVER_assume(load_sc_u32(&h1_obs_done) == 1u);
  __CPROVER_assume(load_sc_u32(&h1_clr_done) == 1u);
  assert(load_sc_u32(&h1_bad) == 0u);

  /* H2 */
  verify_h2();
  return 0;
}
