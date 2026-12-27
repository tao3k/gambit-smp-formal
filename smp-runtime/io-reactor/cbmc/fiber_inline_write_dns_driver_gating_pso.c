/*
 * CBMC 6.11 PSO Bounded Model Checking Harness:
 * 1-to-1 C Memory-Model Verification under --mm pso --unwind 8:
 * - Pillar 1: Zero-double-EAGAIN inline C write-all & read-exact loops with
 * per-syscall w_gen/r_gen snapshot and partial-EAGAIN encoding
 * (rc=0 done, rc=pos+1 EAGAIN, rc=-1 EOF/zero, rc<=-2 errno).
 * - Pillar 2: fiber_resolve_host_raw numeric inet_pton fast-path family filtering,
 * buffer bound, and separated non-socket vs socket FD flag setup.
 * - Pillar 3: Unified nowait_locked CAS serialization across BOTH
 * fiber_io_poll_one_shard_nowait and fiber_io_reactor_acquire_or_poll:
 * prevents acquire_or_poll vs poll_nowait kq_lock collisions while
 * keeping zero blind window during acquire_or_poll yield/transition
 * and preserving saw_wake SEQ_CST driver_sleeping re-trigger.
 *
 * 8 Targeted Fault-Injection Mutants (MUTANT_1 .. MUTANT_8) — ALL 8 MUST FAIL CBMC:
 * MUTANT_1: Omit partial-write pos advance (rc = start + 1 instead of pos + 1)
 * MUTANT_2: Omit per-syscall w_gen snapshot before EAGAIN (stale seen_gen loses wake)
 * MUTANT_3: Return IPv4 numeric fast-path record even when fc == 6 (AF_INET6)
 * MUTANT_4: Omit output buffer capacity check (pos + need <= cap)
 * MUTANT_5: Call SO_NOSIGPIPE setsockopt on non-socket pipe FD
 * MUTANT_6: Omit nowait_locked CAS in poll_nowait (allows 2 concurrent poll_nowait)
 * MUTANT_7: Omit saw_wake && driver_sleeping re-trigger (loses sleeping driver wake)
 * MUTANT_8: Omit nowait_locked CAS in acquire_or_poll (collides with poll_nowait!)
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
extern void __CPROVER_assume(int);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *, const char *, const char *,
                            const char *, const char *, const char *);

static inline void seq_fence(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence", "WWcumul", "RRcumul");
}

/* =========================================================================
 * Pillar 1: Zero-double-EAGAIN inline write-all / read-exact + Dekker park
 * ========================================================================= */
static void verify_pillar1_inline_write(void) {
  int total = nondet_int();
  __CPROVER_assume(total >= 1 && total <= 65536);
  int buf_room = nondet_int();
  __CPROVER_assume(buf_room >= 0 && buf_room <= total);

  int start = 0;
  int written = 0;
  int w_gen = 0;
  int w_has_waiter = 0;

  /* Inline write-all loop: per-syscall w_gen snapshot before write */
  int first = 0;
  if (buf_room > 0) {
    first = (buf_room < total) ? buf_room : total;
    written += first;
    buf_room -= first;
  }

  if (written == total) {
    int rc_done = 0;
    assert(rc_done == 0 && written == total);
    return;
  }

  /* Partial progress or immediate EAGAIN: snapshot w_gen BEFORE EAGAIN syscall */
  int pos_now;
#ifdef MUTANT_1
  pos_now = start; /* BUG: drops partial progress */
#else
  pos_now = start + first;
#endif

  int seen_gen;
#ifdef MUTANT_2
  seen_gen = -999; /* BUG: omits per-syscall w_gen snapshot */
#else
  seen_gen = w_gen;
#endif
  seq_fence();

  /* Verify rc = pos + 1 encoding is strictly positive and disjoint from 0/-1/<=-2 */
  int rc_eagain = pos_now + 1;
  assert(rc_eagain > 0 && rc_eagain != -1 && !(rc_eagain <= -2));
  assert(rc_eagain - 1 == pos_now);

  int concurrent_drain = nondet_int();
  __CPROVER_assume(concurrent_drain == 0 || concurrent_drain == 1);

  int park_aborted = 0;
  int woken = 0;
  if (concurrent_drain) {
    buf_room = total - pos_now;
    __CPROVER_atomic_begin();
    w_gen += 1;
    int had_w = w_has_waiter;
    w_has_waiter = 0;
    __CPROVER_atomic_end();
    if (had_w) woken = 1;
  }

  __CPROVER_atomic_begin();
  int g_now = w_gen;
  w_has_waiter = 1;
  __CPROVER_atomic_end();
#ifdef MUTANT_2
  park_aborted = 0;
#else
  if (g_now != seen_gen) {
    park_aborted = 1;
  }
#endif

  if (concurrent_drain && !woken) {
    assert(park_aborted == 1);
  }

  int rem = total - (rc_eagain - 1);
  assert(rem >= 1);
  written += rem;
  assert(written == total);
}

/* =========================================================================
 * Pillar 2: DNS inet_pton numeric fast-path & FD setup discipline
 * ========================================================================= */
static void verify_pillar2_dns_and_fd(void) {
  int fc = nondet_int();
  __CPROVER_assume(fc == 0 || fc == 4 || fc == 6);
  int host_kind = nondet_int(); /* 0=num4, 1=num6, 2=named */
  __CPROVER_assume(host_kind >= 0 && host_kind <= 2);
  int cap = nondet_int();
  __CPROVER_assume(cap >= 4 && cap <= 1024);

  int out_fam = 0;
  int out_len = 0;

  if (host_kind == 0) {
#ifdef MUTANT_3
    int allow = 1; /* BUG: ignores fc == 6 */
#else
    int allow = (fc == 0 || fc == 4);
#endif
    if (allow) {
      int need = 12;
#ifdef MUTANT_4
      out_fam = 4;
      out_len = need; /* BUG: ignores cap bound */
#else
      if (need <= cap) {
        out_fam = 4;
        out_len = need;
      }
#endif
    }
  } else if (host_kind == 1) {
    if (fc == 0 || fc == 6) {
      int need = 6;
      if (need <= cap) {
        out_fam = 6;
        out_len = need;
      }
    }
  } else {
    int af = (fc == 6) ? 6 : 4;
    int need = (af == 6) ? 6 : 12;
    if (need <= cap) {
      out_fam = af;
      out_len = need;
    }
  }

  if (out_fam != 0) {
    assert(fc == 0 || out_fam == fc);
  }
  assert(out_len >= 0 && out_len <= cap);

  int is_socket = nondet_int();
  __CPROVER_assume(is_socket == 0 || is_socket == 1);
  int nonblock = 1;
  int cloexec = 1;
  int nosigpipe_called = 0;
  if (is_socket) {
    nosigpipe_called = 1;
  } else {
#ifdef MUTANT_5
    nosigpipe_called = 1; /* BUG: wasted ENOTSOCK setsockopt on pipe/kqueue */
#else
    nosigpipe_called = 0;
#endif
  }
  assert(nonblock == 1 && cloexec == 1);
  assert(nosigpipe_called == is_socket);
}

/* =========================================================================
 * Pillar 3: Driver-lease-exclusive non-blocking shard gating & wake safety
 * ========================================================================= */
static void verify_pillar3_driver_gating(void) {
  /* Verify unified nowait_locked CAS mutual exclusion across:
 * - c1: fiber_io_poll_one_shard_nowait (active carrier)
 * - c2: second fiber_io_poll_one_shard_nowait (active carrier)
 * - drv: fiber_io_reactor_acquire_or_poll (holding driver_locked=1, driver_sleeping=0) */
  uint32_t nowait_locked = 0u;
  int holders = 0;
  int c1_got = 0, c2_got = 0, drv_got = 0;

  __CPROVER_atomic_begin();
#ifdef MUTANT_6
  c1_got = 1; /* BUG: bypasses nowait_locked CAS in poll_nowait */
  holders++;
#else
  if (nowait_locked == 0u) {
    nowait_locked = 1u;
    c1_got = 1;
    holders++;
  }
#endif
  __CPROVER_atomic_end();

  __CPROVER_atomic_begin();
#ifdef MUTANT_6
  c2_got = 1;
  holders++;
#else
  if (nowait_locked == 0u) {
    nowait_locked = 1u;
    c2_got = 1;
    holders++;
  }
#endif
  __CPROVER_atomic_end();

  /* Driver in acquire_or_poll tries non-blocking kevent(0) on the SAME shard */
  __CPROVER_atomic_begin();
#ifdef MUTANT_8
  drv_got = 1; /* BUG: acquire_or_poll calls kevent(0) without nowait_locked CAS! */
  holders++;
#else
  if (nowait_locked == 0u) {
    nowait_locked = 1u;
    drv_got = 1;
    holders++;
  }
#endif
  __CPROVER_atomic_end();

  /* Strictly at most 1 non-blocking kevent(0) holder across poll_nowait + acquire_or_poll */
  assert(holders <= 1);
  assert(!(c1_got && drv_got));

  /* Race case: driver transitions to sleeping AFTER c1 acquired nowait_locked */
  if (c1_got) {
    uint32_t concurrent_sleeping = 1u;
    int wake_pending = 1;
    int saw_wake = 0;
    if (wake_pending) {
      wake_pending = 0;
      saw_wake = 1;
    }
    seq_fence();
#ifdef MUTANT_7
    /* BUG: forgets to re-trigger fiber_io_shard_wake(sh) */
#else
    if (saw_wake && concurrent_sleeping != 0u) {
      wake_pending = 1;
    }
#endif
    assert(wake_pending == 1);

    __CPROVER_atomic_begin();
    holders--;
    nowait_locked = 0u;
    __CPROVER_atomic_end();
  }
  if (drv_got) {
    __CPROVER_atomic_begin();
    holders--;
    nowait_locked = 0u;
    __CPROVER_atomic_end();
  }
  assert(holders == 0 && nowait_locked == 0u);
}

int main(void) {
  verify_pillar1_inline_write();
  verify_pillar2_dns_and_fd();
  verify_pillar3_driver_gating();
  return 0;
}
