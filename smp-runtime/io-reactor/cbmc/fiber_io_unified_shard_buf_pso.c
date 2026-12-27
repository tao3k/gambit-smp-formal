/*
 * CBMC PSO Bounded Model Check for protocol:
 * 1. Decoupled nowait_locked exclusion + driver_sleeping guard + saw_wake re-trigger
 * 2. Dekker driver_sleeping = 1 (SEQ_CST) vs peer wake (SEQ_CST) under PSO
 * 3. Fused fiber-buf-reader compaction + read + memchr + CRLF strip + max_bytes guard
 * 4. Fused fiber-buf-writer partial-write + memmove compaction byte conservation
 * 5. Exact per-shard armed_count + per-FD in_kqueue idempotency & zero-underflow
 * 6. Optimistic zero-touch write partial-write & EAGAIN Dekker fallback conservation
 *
 * Negative Mutants (-DMUTANT=1..10):
 * MUTANT=1: nowait skips nowait_locked CAS -> concurrent nowait pollers on same shard
 * MUTANT=2: nowait consumes wake (saw_wake=1) without re-triggering when driver_sleeping!=0 -> lost wakeup
 * MUTANT=3: omit SEQ_CST on driver_sleeping store -> PSO Dekker lost wakeup
 * MUTANT=4: fbr omits pos > 0 compaction offset -> corrupts buffered prefix bytes
 * MUTANT=5: fbr ignores max_bytes guard -> delivers oversized line instead of -4
 * MUTANT=6: fbw resets len = 0 after partial write + EAGAIN -> loses unwritten tail bytes
 * MUTANT=7: fbr packs strip_end without checking hit > pos for '\r' -> underflow/oob
 * MUTANT=8: arm increments armed_count without checking in_kqueue idempotency -> count leak
 * MUTANT=9: optimistic partial write forgets to advance start by first -> duplicates bytes
 * MUTANT=10: E-core permanently skips driver even when io_status == 2 -> driver starvation deadlock
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

#ifndef MUTANT
#define MUTANT 0
#endif

static inline void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence",
                  "WWcumul", "RRcumul", "RWcumul", "WRcumul");
}

/* ============================================================================
 * Test 1: Decoupled nowait_locked Exclusion & saw_wake Re-Trigger Preservation
 * ============================================================================ */
static volatile int g_nowait_locked = 0;
static volatile int g_active_nowait = 0;
static volatile int g_max_nowait = 0;
static volatile int g_driver_sleeping = 0;
static volatile int g_wake_pending = 0;

static void *th_nowait_peer(void *arg) {
  (void)arg;
#if MUTANT == 1
  __CPROVER_atomic_begin();
  g_active_nowait++;
  if (g_active_nowait > g_max_nowait) g_max_nowait = g_active_nowait;
  __CPROVER_atomic_end();
  __CPROVER_atomic_begin();
  g_active_nowait--;
  __CPROVER_atomic_end();
#else
  int got = 0;
  __CPROVER_atomic_begin();
  if (g_driver_sleeping == 0 && g_nowait_locked == 0) {
    g_nowait_locked = 1;
    got = 1;
  }
  __CPROVER_atomic_end();
  if (got) {
    __CPROVER_atomic_begin();
    g_active_nowait++;
    if (g_active_nowait > g_max_nowait) g_max_nowait = g_active_nowait;
    __CPROVER_atomic_end();
    int saw_wake = 0;
    __CPROVER_atomic_begin();
    if (g_wake_pending) {
      g_wake_pending = 0;
      saw_wake = 1;
    }
    __CPROVER_atomic_end();
#if MUTANT != 2
    fence_seq_cst();
    if (saw_wake && g_driver_sleeping != 0) {
      __CPROVER_atomic_begin();
      g_wake_pending = 1;
      __CPROVER_atomic_end();
    }
#endif
    __CPROVER_atomic_begin();
    g_active_nowait--;
    __CPROVER_atomic_end();
    fence_seq_cst();
    g_nowait_locked = 0;
  }
#endif
  return 0;
}

static void test_decoupled_nowait_and_wake_retrigger(void) {
  g_nowait_locked = 0;
  g_active_nowait = 0;
  g_max_nowait = 0;
  g_driver_sleeping = 0;
  g_wake_pending = 0;
  __CPROVER_ASYNC_1: th_nowait_peer(0);
  th_nowait_peer(0);
  assert(g_max_nowait <= 1);

  volatile int sb_driver_sleeping = 1;
  volatile int sb_wake_pending = 1;
  int saw_wake = 0;
  if (sb_wake_pending) {
    sb_wake_pending = 0;
    saw_wake = 1;
  }
#if MUTANT != 2
  fence_seq_cst();
  if (saw_wake && sb_driver_sleeping != 0) {
    sb_wake_pending = 1;
  }
#endif
  assert(sb_wake_pending == 1);
}

/* ============================================================================
 * Test 2: PSO Dekker between driver_sleeping=1 and work_ready=1
 * ============================================================================ */
static volatile int g_sleep = 0;
static volatile int g_work = 0;
static volatile int g_driver_saw_work = 0;
static volatile int g_peer_saw_sleep = 0;
static volatile int g_peer_done = 0;
static volatile int g_driver_done = 0;

static void *th_dekker_peer(void *arg) {
  (void)arg;
  g_work = 1;
  fence_seq_cst();
  if (g_sleep == 1) {
    g_peer_saw_sleep = 1;
  }
  fence_seq_cst();
  g_peer_done = 1;
  if (g_driver_done) {
    assert(g_driver_saw_work == 1 || g_peer_saw_sleep == 1);
  }
  return 0;
}

static void test_driver_dekker_pso(void) {
  g_sleep = 0;
  g_work = 0;
  g_driver_saw_work = 0;
  g_peer_saw_sleep = 0;
  g_peer_done = 0;
  g_driver_done = 0;
  __CPROVER_ASYNC_2: th_dekker_peer(0);
  g_sleep = 1;
#if MUTANT != 3
  fence_seq_cst();
#endif
  if (g_work == 1) {
    g_driver_saw_work = 1;
  }
  fence_seq_cst();
  g_driver_done = 1;
  if (g_peer_done) {
    assert(g_driver_saw_work == 1 || g_peer_saw_sleep == 1);
  }
}

/* ============================================================================
 * Test 3: Fused fiber-buf-reader Compaction, CRLF Strip, & max_bytes Guard
 * ============================================================================ */
static void test_fbr_fused_line_semantics(void) {
  uint8_t buf[8] = {99, 99, 'a', 'b', 0, 0, 0, 0};
  int pos = 2, end = 4;
  int avail = end - pos;

#if MUTANT != 4
  for (int i = 0; i < avail; i++) buf[i] = buf[pos + i];
  pos = 0;
  end = avail;
#else
  pos = 0;
  end = avail;
#endif
  buf[end] = 'c';
  buf[end + 1] = '\r';
  buf[end + 2] = '\n';
  end += 3;

  int hit = -1;
  for (int i = pos; i < end; i++) {
    if (buf[i] == '\n') { hit = i; break; }
  }
  assert(hit == 4);
  int out_len = (hit + 1) - pos;
  int max_bytes = 4;
  int rc = 0;
#if MUTANT != 5
  if (max_bytes > 0 && out_len > max_bytes) {
    rc = -4;
  }
#endif
  assert(rc == -4);

  int strip_end = (hit > pos && buf[hit - 1] == '\r') ? (hit - 1) : hit;
  assert(strip_end == 3);
  assert(buf[0] == 'a' && buf[1] == 'b' && buf[2] == 'c');

  uint8_t buf2[4] = {'\n', 'x', 0, 0};
  int pos2 = 0, hit2 = 0;
#if MUTANT == 7
  int strip_end2 = hit2 - 1;
#else
  int strip_end2 = (hit2 > pos2 && buf2[hit2 - 1] == '\r') ? (hit2 - 1) : hit2;
#endif
  assert(strip_end2 >= pos2 && strip_end2 <= hit2);
}

/* ============================================================================
 * Test 4: Fused fiber-buf-writer Partial Flush + Compaction Conservation
 * ============================================================================ */
static void test_fbw_partial_flush_conservation(void) {
  uint8_t buf[6] = {10, 20, 30, 40, 50, 60};
  uint8_t wire[6] = {0};
  int len = 6;
  int w1 = nondet_int();
  __CPROVER_assume(w1 >= 1 && w1 < len);

  int wire_pos = 0;
  for (int i = 0; i < w1; i++) wire[wire_pos++] = buf[i];

#if MUTANT == 6
  len = 0;
#else
  int rem = len - w1;
  for (int i = 0; i < rem; i++) buf[i] = buf[w1 + i];
  len = rem;
#endif

  for (int i = 0; i < len; i++) wire[wire_pos++] = buf[i];
  len = 0;

  assert(wire_pos == 6);
  assert(wire[0] == 10 && wire[1] == 20 && wire[2] == 30 &&
         wire[3] == 40 && wire[4] == 50 && wire[5] == 60);
}

/* ============================================================================
 * Test 5: Exact Per-Shard armed_count + in_kqueue Idempotency & Zero-Underflow
 * ============================================================================ */
static void test_shard_armed_count_exact(void) {
  int in_kq[2] = {0, 0};
  int armed_count = 0;

  /* Arm fd 0 twice (re-arm idempotency), arm fd 1 once, disarm both twice */
  for (int step = 0; step < 6; step++) {
    int fd = (step == 2 || step == 4) ? 1 : 0;
    int is_arm = (step < 3);
    if (is_arm) {
#if MUTANT == 8
      /* BUG: increment armed_count unconditionally on re-arm -> count leak! */
      in_kq[fd] = 1;
      armed_count++;
#else
      if (in_kq[fd] == 0) {
        in_kq[fd] = 1;
        armed_count++;
      }
#endif
    } else {
      if (in_kq[fd] == 1) {
        in_kq[fd] = 0;
        armed_count--;
      }
    }
    assert(armed_count == in_kq[0] + in_kq[1]);
    assert(armed_count >= 0);
  }
  assert(armed_count == 0);
}

/* ============================================================================
 * Test 6: Optimistic Zero-Touch Write -> Partial/EAGAIN Dekker Fallback
 * ============================================================================ */
static void test_optimistic_write_conservation(void) {
  uint8_t src[6] = {1, 2, 3, 4, 5, 6};
  uint8_t wire[12] = {0};
  int start = 0, end = 6;
  int first = nondet_int();
  /* first == -1 (EAGAIN), or 1..6 (partial/full) */
  __CPROVER_assume((first == -1) || (first >= 1 && first <= end));

  int wpos = 0;
  if (first == end) {
    for (int i = 0; i < end; i++) wire[wpos++] = src[i];
  } else {
    if (first > 0) {
      for (int i = 0; i < first; i++) wire[wpos++] = src[i];
    }
#if MUTANT == 9
    /* BUG: forget to advance start2 by first -> duplicates prefix! */
    int start2 = start;
#else
    int start2 = (first > 0) ? (start + first) : start;
#endif
    /* Fallback Dekker loop finishes [start2..end) */
    for (int i = start2; i < end; i++) wire[wpos++] = src[i];
  }
  assert(wpos == 6);
  assert(wire[0] == 1 && wire[1] == 2 && wire[2] == 3 &&
         wire[3] == 4 && wire[4] == 5 && wire[5] == 6);
}

/* ============================================================================
 * Test 7: P-Core-Preferred I/O Driver & E-Core Fallback Liveness (io_status)
 * ============================================================================ */
static void test_ecore_driver_liveness(void) {
  int any_armed = 1;
  int any_driver = nondet_int();
  __CPROVER_assume(any_driver == 0 || any_driver == 1);
  int io_st = any_armed ? (any_driver ? 1 : 2) : 0;
  int is_ecore = 1;
#if MUTANT == 10
  /* BUG: forbid E-core from taking driver even when io_st == 2 -> no driver! */
  int ecore_enters_driver = (!is_ecore);
#else
  int ecore_enters_driver = (!is_ecore || io_st == 2);
#endif
  /* Liveness: either a driver is already active OR the idle E-core steps in. */
  assert(any_driver == 1 || ecore_enters_driver == 1);
}

int main(void) {
  test_decoupled_nowait_and_wake_retrigger();
  test_driver_dekker_pso();
  test_fbr_fused_line_semantics();
  test_fbw_partial_flush_conservation();
  test_shard_armed_count_exact();
  test_optimistic_write_conservation();
  test_ecore_driver_liveness();
  return 0;
}
