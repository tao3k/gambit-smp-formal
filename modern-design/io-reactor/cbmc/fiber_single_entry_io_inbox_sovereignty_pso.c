/*
 * 1-to-1 CBMC 6.11 PSO Model for protocol (runtime / runtime):
 * 1) Single-Lease Zero-Churn Cooperative I/O Driver:
 * - fiber_io_poll_one_shard_nowait skips kevent(0) whenever driver_locked != 0
 * - fiber_io_reactor_acquire_or_poll executes at most 1 kevent(0) under driver_locked
 * before releasing (on harvest) or setting driver_sleeping=1 (SEQ_CST)
 * - %worker-dispatch skips duplicate poll-mode=2 kevent(0) when OS parker exists
 * - Periodic in-band I/O poll gated at (ticks & 63) == 63 && driver_locked == 0
 * 2) Saturation-Aware P-Core Inbox Sovereignty (%sched-steal-peer-inbox!):
 * - E-cores never steal unsaturated P-core inboxes (inbox_count < 2)
 * - E-cores assist saturated P-core overflow (inbox_count >= 2)
 * 3) Per-Worker Dekker-Exact Own-Inbox Park Re-Check (%parker-own-inbox?):
 * - 2-thread PSO Dekker proof: own_inbox check vs SEQ_CST targeted wake (0 missed wakeups)
 * - Zero peer-inbox spin storm; deep-idle preserves global any_inbox check
 *
 * Verify:
 * cbmc --mm pso --unwind 8 fiber_single_entry_io_inbox_sovereignty_pso.c
 * Mutants (all 8 must fail):
 * MUTANT=1..8
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern void __CPROVER_assume(int);
extern void __CPROVER_fence(const char *, const char *, const char *,
                            const char *, const char *, const char *);

static inline void pso_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RWcumul");
}

/* ---------- Harness 1: 2-Thread PSO Dekker Handshake (P-Core Park Own-Inbox vs IO Route) ---------- */
static volatile uint32_t g_p_parked = 0u;
static volatile int g_p0_inbox = 0;
static volatile int g_p0_slept_missed = 0;
static volatile int g_io_woke_p0 = 0;
static volatile int g_done_p = 0;
static volatile int g_done_io = 0;

static void t_p0_park(void) {
  g_p_parked = 1u;
#if MUTANT != 1
  pso_seq_cst();
#endif
  if (g_p0_inbox == 0) {
    g_p0_slept_missed = 1;
  }
  pso_seq_cst();
  g_done_p = 1;
}

static void t_io_route_p0(void) {
  g_p0_inbox = 1;
#if MUTANT != 2
  pso_seq_cst();
#endif
  if (g_p_parked & 1u) {
    g_io_woke_p0 = 1;
  }
  pso_seq_cst();
  g_done_io = 1;
}

static void verify_pso_own_inbox_dekker(void) {
  g_p_parked = 0u;
  g_p0_inbox = 0;
  g_p0_slept_missed = 0;
  g_io_woke_p0 = 0;
  g_done_p = 0;
  g_done_io = 0;
__CPROVER_ASYNC_1:
  t_p0_park();
  t_io_route_p0();
  __CPROVER_assume(g_done_p == 1 && g_done_io == 1);
  pso_seq_cst();
  assert(!(g_p0_slept_missed == 1 && g_io_woke_p0 == 0));
}

/* ---------- Harness 2: Single-Lease Zero-Churn I/O Driver Discipline ---------- */
static void verify_single_lease_io_driver(void) {
  int armed = nondet_int(); __CPROVER_assume(armed == 0 || armed == 1);
  int driver_locked = nondet_int(); __CPROVER_assume(driver_locked == 0 || driver_locked == 1);
  int driver_sleeping = nondet_int(); __CPROVER_assume(driver_sleeping == 0 || driver_sleeping == 1);
  int nowait_locked = nondet_int(); __CPROVER_assume(nowait_locked == 0 || nowait_locked == 1);

  int poll_nowait_ok;
#if MUTANT == 3
  /* Bug: poll_nowait ignores driver_locked -> non-driver slams kevent(0) on kq_lock! */
  poll_nowait_ok = (armed > 0 && !driver_sleeping && !nowait_locked);
#else
  poll_nowait_ok = (armed > 0 && !driver_locked && !driver_sleeping && !nowait_locked);
#endif
  if (driver_locked) assert(poll_nowait_ok == 0);
  if (armed == 0) assert(poll_nowait_ok == 0);

  /* acquire_or_poll: strictly 1 kevent(0) poll under driver_locked */
  int ev_ready = nondet_int(); __CPROVER_assume(ev_ready == 0 || ev_ready == 1);
  int dl = 1, ds = 0, kevent_calls = 0, rc = 0;
#if MUTANT == 4
  /* Bug: redundant second poll_i=1 kevent(0) after 10ns yield */
  kevent_calls = ev_ready ? 1 : 2;
#else
  kevent_calls = 1;
#endif
  if (ev_ready) {
    dl = 0;
    rc = 1;
  } else {
    ds = 1;
    rc = -1;
  }
  assert(kevent_calls == 1);
  if (rc > 0) assert(dl == 0 && ds == 0);
  if (rc < 0) assert(dl == 1 && ds == 1);

  /* %worker-dispatch poll-mode: skip duplicate kevent(0) when OS parker exists */
  int has_parker = nondet_int(); __CPROVER_assume(has_parker == 0 || has_parker == 1);
  int poll_mode;
#if MUTANT == 5
  /* Bug: forces poll_mode=2 even with OS parker -> double kevent(0) before acquire_or_poll! */
  poll_mode = 2;
#else
  poll_mode = (!has_parker) ? 2 : 0;
#endif
  if (has_parker) assert(poll_mode == 0);
  if (!has_parker) assert(poll_mode == 2);
}

/* ---------- Harness 3: Saturation-Aware P-Core Inbox Sovereignty ---------- */
static void verify_saturation_aware_inbox_sovereignty(void) {
  int pcores = 8, nw = 12;
  int wid = nondet_int(); __CPROVER_assume(wid >= 0 && wid < nw);
  int victim = nondet_int(); __CPROVER_assume(victim >= 0 && victim < nw);
  int vcnt = nondet_int(); __CPROVER_assume(vcnt >= 0 && vcnt <= 4);

  int allowed_steal;
#if MUTANT == 6
  /* Bug: E-core steals unsaturated (vcnt < 2) P-core affinity fiber! */
  allowed_steal = 1;
#elif MUTANT == 7
  /* Bug: E-core blocked even when P-core is saturated (vcnt >= 2) -> hurts Q_SLO 50k/100k! */
  allowed_steal = !(wid >= pcores && victim < pcores);
#else
  allowed_steal = !(wid >= pcores && victim < pcores && vcnt < 2);
#endif
  if (wid >= pcores && victim < pcores && vcnt < 2) assert(allowed_steal == 0);
  if (wid >= pcores && victim < pcores && vcnt >= 2) assert(allowed_steal == 1);
  if (wid < pcores) assert(allowed_steal == 1);
}

/* ---------- Harness 4: Per-Worker Own-Inbox Park Check vs Deep-Idle Global Check ---------- */
static void verify_own_inbox_park_vs_deep_idle(void) {
  int own_inbox = nondet_int(); __CPROVER_assume(own_inbox == 0 || own_inbox == 1);
  int peer_inbox = nondet_int(); __CPROVER_assume(peer_inbox == 0 || peer_inbox == 1);
  int any_inbox = (own_inbox || peer_inbox);

  int worker_abort;
#if MUTANT == 8
  /* Bug: worker park checks any_inbox instead of own_inbox -> 10-worker spin storm! */
  worker_abort = any_inbox;
#else
  worker_abort = own_inbox;
#endif
  int deep_idle_abort = any_inbox;

  if (own_inbox == 0 && peer_inbox == 1) {
    assert(worker_abort == 0);
    assert(deep_idle_abort == 1);
  }
  if (own_inbox == 1) {
    assert(worker_abort == 1);
    assert(deep_idle_abort == 1);
  }
}

int main(void) {
  verify_pso_own_inbox_dekker();
  verify_single_lease_io_driver();
  verify_saturation_aware_inbox_sovereignty();
  verify_own_inbox_park_vs_deep_idle();
  return 0;
}
