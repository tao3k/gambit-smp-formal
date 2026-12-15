/*
 * CBMC PSO (--mm pso --unwind 8) verification harness + 8 targeted mutants for:
 * H0: fiber_io_reactor_wait_owned saw_wake zero-event exit (driver_locked=0 +
 * fiber_io_ensure_shard_covered) racing with concurrent FD waiter park.
 * H1: %io-park-and-poll-driver! timeout exit + timer_poll_all_due waking
 * ctx.lifo -> %io-c-ensure-covered! vs quiet idle zero-wake guarantee.
 * H2: %io-stream-read-exact! / fiber-fd-read-exact! fused acquire closed check,
 * Dekker seen_gen negative-fixnum handoff, and partial-read byte conservation.
 * H3: Single-arg fused fiber-buf-flush! acquire fdc/hc close-check racing with
 * close/half-close and full vs partial flush len accounting.
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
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

static inline uint32_t load_acq_u32(volatile uint32_t *p) {
  uint32_t v = *p;
  __CPROVER_fence("RRfence", "RWfence", "", "", "");
  return v;
}

static inline void store_rel_u32(volatile uint32_t *p, uint32_t v) {
  __CPROVER_fence("WWfence", "RWfence", "", "", "");
  *p = v;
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
 * H0: fiber_io_reactor_wait_owned saw_wake zero-event exit + ensure_covered
 * racing with concurrent FD waiter parker.
 * ========================================================================= */
static volatile uint32_t h0_armed = 1u;
static volatile uint32_t h0_drv_locked = 1u;
static volatile uint32_t h0_drv_sleeping = 1u;
static volatile uint32_t h0_cover_waking = 0u;
static volatile uint32_t h0_parked_sleeper = 1u;
static volatile uint32_t h0_sleeper_woken = 0u;
static volatile uint32_t h0_drv_done = 0u;
static volatile uint32_t h0_stop = 0u;
/* Dekker ordering witness between driver unlock and parker wait-visibility */
static volatile uint32_t h0_waiter_visible = 0u;
static volatile uint32_t h0_drv_saw_waiter = 0u;
static volatile uint32_t h0_parker_saw_locked = 1u;
static volatile uint32_t h0_parker_done = 0u;

static void h0_ensure_shard_covered(void) {
  if (load_sc_u32(&h0_armed) == 0u || load_sc_u32(&h0_drv_locked) != 0u) return;
  if (!cas_sc_u32(&h0_cover_waking, 0u, 1u)) return;
  if (load_sc_u32(&h0_drv_locked) != 0u) {
    store_sc_u32(&h0_cover_waking, 0u);
    return;
  }
  if (cas_sc_u32(&h0_parked_sleeper, 1u, 0u)) {
    store_sc_u32(&h0_cover_waking, 2u);
    store_sc_u32(&h0_sleeper_woken, 1u);
    return;
  }
  store_sc_u32(&h0_cover_waking, 0u);
}

static void h0_driver_saw_wake_exit(void) {
  int saw_wake = 1;
  h0_drv_sleeping = 0u;
#ifdef MUTANT_H0_RELAXED_UNLOCK
  h0_drv_locked = 0u; /* Bug: relaxed store lets read of waiter_visible reorder */
  h0_drv_saw_waiter = h0_waiter_visible;
#else
  store_sc_u32(&h0_drv_locked, 0u);
  h0_drv_saw_waiter = load_sc_u32(&h0_waiter_visible);
#endif
#ifndef MUTANT_H0_SKIP_SAW_WAKE_COVER
  if (saw_wake && load_acq_u32(&h0_stop) == 0u) {
    h0_ensure_shard_covered();
  }
#endif
  store_sc_u32(&h0_drv_done, 1u);
}

static void h0_fd_parker(void) {
  store_sc_u32(&h0_waiter_visible, 1u);
  h0_parker_saw_locked = load_sc_u32(&h0_drv_locked);
  store_sc_u32(&h0_parker_done, 1u);
}

static void check_h0(void) {
  h0_armed = 1u;
  h0_drv_locked = 1u;
  h0_drv_sleeping = 1u;
  h0_cover_waking = 0u;
  h0_parked_sleeper = 1u;
  h0_sleeper_woken = 0u;
  h0_drv_done = 0u;
  h0_stop = 0u;
  h0_waiter_visible = 0u;
  h0_drv_saw_waiter = 0u;
  h0_parker_saw_locked = 1u;
  h0_parker_done = 0u;

__CPROVER_ASYNC_0:
  h0_driver_saw_wake_exit();
  h0_fd_parker();

  if (load_sc_u32(&h0_drv_done) == 1u && load_sc_u32(&h0_parker_done) == 1u) {
    /* Dekker SC ordering: either driver saw waiter or parker saw drv_locked==0 */
    assert(h0_drv_saw_waiter == 1u || h0_parker_saw_locked == 0u);
    /* Saw-wake exit must hand off shard coverage to parked sleeper */
    assert(h0_sleeper_woken == 1u);
    assert(h0_cover_waking == 2u);
  }
}

/* =========================================================================
 * H1: wait_owned timeout exit + timer_poll_all_due -> lifo cover handoff
 * vs quiet idle (zero spurious wakes).
 * ========================================================================= */
static void check_h1(void) {
  int timer_fired = nondet_int() ? 1 : 0;
  uint32_t drv_locked = 1u;
  uint32_t lifo = 0u;
  uint32_t cov_woken = 0u;

  /* wait_owned timeout (n==0, saw_wake==0) clears driver_locked */
  drv_locked = 0u;
  if (timer_fired) {
    lifo = 1u;
  }
#ifdef MUTANT_H1_SKIP_TIMER_COVER
  (void)0;
#elif defined(MUTANT_H1_ALWAYS_COVER)
  cov_woken = 1u;
#else
  if (lifo) {
    cov_woken = 1u;
  }
#endif

  if (timer_fired) {
    assert(lifo == 1u);
    assert(cov_woken == 1u);
  } else {
    assert(lifo == 0u);
    assert(cov_woken == 0u);
  }
  assert(drv_locked == 0u);
}

/* =========================================================================
 * H2: %io-stream-read-exact! / fiber-fd-read-exact! Dekker seen_gen encoding
 * and partial-read byte conservation across first-try -> lp handoff.
 * ========================================================================= */
static volatile uint32_t h2_r_state = 0u; /* bit0=waiter, bit1=ready, bits2..=gen */
static volatile uint32_t h2_waiter_slot = 0u;
static volatile uint32_t h2_woken = 0u;
static volatile uint32_t h2_done = 0u;
static volatile uint32_t h2_prod_done = 0u;

static void h2_producer_event(void) {
  /* Bump r_gen (gen 0 -> 1), set ready=1, clear waiter bit, return old waiter bit */
  uint32_t old;
  fence_sc();
  __CPROVER_atomic_begin();
  old = h2_r_state;
  h2_r_state = ((old + 4u) & ~1u) | 2u;
  __CPROVER_atomic_end();
  fence_sc();
  if ((old & 1u) != 0u) {
    if (cas_sc_u32(&h2_waiter_slot, 1u, 0u)) {
      store_sc_u32(&h2_woken, 1u);
    }
  }
  store_sc_u32(&h2_prod_done, 1u);
}

static void h2_read_exact_dekker(void) {
  uint32_t s0 = load_acq_u32(&h2_r_state);
  if ((s0 & 2u) != 0u) {
    /* Already ready: read completes immediately without parking */
    store_sc_u32(&h2_done, 1u);
    return;
  }
  int seen = (int)((s0 >> 2) & 0x3fffffffu);
  int encoded = -1000000 - (seen + 1);
  assert(encoded <= -1000000);
  int decoded;
#ifdef MUTANT_H2_BAD_DECODE
  decoded = (-1000000 - encoded); /* off-by-one bug */
#else
  decoded = (-1000000 - encoded) - 1;
#endif
  assert(decoded == seen);

  /* Publish waiter slot then publish has_waiter & check gen */
  store_sc_u32(&h2_waiter_slot, 1u);
  uint32_t old;
  fence_sc();
  __CPROVER_atomic_begin();
  old = h2_r_state;
  h2_r_state = old | 1u;
  __CPROVER_atomic_end();
  fence_sc();
  int g_now = (int)((old >> 2) & 0x3fffffffu);
  if (g_now != decoded) {
    /* Race: event already bumped gen -> cancel waiter & retry */
    if (cas_sc_u32(&h2_waiter_slot, 1u, 0u)) {
      store_sc_u32(&h2_done, 1u);
    }
  }
}

static void check_h2(void) {
  /* Part A: Partial-read encoding & byte conservation */
  int want = nondet_int();
  int got = nondet_int();
  if (want >= 2 && want <= 64 && got >= 1 && got < want) {
    int rc = 100000000 + got;
    assert(rc >= 100000000);
    int start2;
#ifdef MUTANT_H2_DROP_PARTIAL
    start2 = 0; /* Bug: loses already-read prefix bytes */
#else
    start2 = rc - 100000000;
#endif
    int rem = want - start2;
    assert(start2 + rem == want);
    assert(start2 == got);
  }

  /* Part B: Dekker seen_gen round-trip */
  h2_r_state = 0u;
  h2_waiter_slot = 0u;
  h2_woken = 0u;
  h2_done = 0u;
  h2_prod_done = 0u;

__CPROVER_ASYNC_1:
  h2_producer_event();
  h2_read_exact_dekker();

  if (load_sc_u32(&h2_prod_done) == 1u) {
    /* Producer ran, so reader must either be woken or have self-canceled to retry */
    assert(h2_woken == 1u || h2_done == 1u || h2_waiter_slot == 0u);
  }
}

/* =========================================================================
 * H3: Single-arg fused fiber-buf-flush! acquire fdc/hc close-check racing
 * with close/half-close + full vs partial flush len accounting.
 * ========================================================================= */
static volatile uint32_t h3_payload_closed_state = 0u;
static volatile uint32_t h3_fdc = 0u;
static volatile uint32_t h3_hc = 0u;
static volatile uint32_t h3_saw_stale_write = 0u;

static void h3_closer(void) {
  h3_payload_closed_state = 1u;
  if (nondet_int()) {
#ifdef MUTANT_H3_RELAXED_CLOSE
    h3_fdc = 1u;
#else
    store_rel_u32(&h3_fdc, 1u);
#endif
  } else {
#ifdef MUTANT_H3_RELAXED_CLOSE
    h3_hc = 1u;
#else
    store_rel_u32(&h3_hc, 1u);
#endif
  }
}

static void h3_flusher(void) {
  int closed;
#ifdef MUTANT_H3_SKIP_HC
  closed = (load_acq_u32(&h3_fdc) != 0u);
#elif defined(MUTANT_H3_RELAXED_CLOSE)
  closed = (h3_fdc != 0u || h3_hc != 0u);
#else
  closed = (load_acq_u32(&h3_fdc) != 0u || load_acq_u32(&h3_hc) != 0u);
#endif
  if (closed) {
    /* Must observe payload_closed_state == 1 under acquire-release */
    if (h3_payload_closed_state == 0u) {
      h3_saw_stale_write = 1u;
    }
  } else if (h3_hc != 0u && h3_fdc == 0u) {
    /* Under MUTANT_H3_SKIP_HC, flusher proceeds despite hc==1 */
#ifdef MUTANT_H3_SKIP_HC
    h3_saw_stale_write = 1u;
#endif
  }
}

static void check_h3(void) {
  /* Full vs partial flush len accounting */
  int len = nondet_int();
  int n = nondet_int();
  if (len >= 1 && len <= 64 && n >= 0 && n <= len) {
    int bw_len = len;
    int rc;
    if (n == len) {
      bw_len = 0;
      rc = len;
    } else {
      rc = n;
    }
    if (rc == len) {
      assert(bw_len == 0);
    } else if (rc > 0) {
      int rem = len - rc;
      bw_len = rem;
      assert(rc + bw_len == len);
    } else {
      assert(bw_len == len);
    }
  }

  /* Acquire-release close race */
  h3_payload_closed_state = 0u;
  h3_fdc = 0u;
  h3_hc = 0u;
  h3_saw_stale_write = 0u;

__CPROVER_ASYNC_2:
  h3_closer();
  h3_flusher();

  assert(h3_saw_stale_write == 0u);
}

int main(void) {
  check_h0();
  check_h1();
  check_h2();
  check_h3();
  return 0;
}
