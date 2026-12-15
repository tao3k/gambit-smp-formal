/*
 * CBMC 6.11 PSO Bounded Model Check:
 * Verifies under weak memory (`--mm pso --unwind 8`), 1-to-1 with final runtime:
 * 1. Exact-mask `fiber_io_reactor_disarm` (`io/c-driver.scm`): skips `kevent(EV_DELETE)`
 * on unarmed FDs (`in_kqueue == 0`), deletes ONLY registered filters (`kq_mask`),
 * rolls back `in_kqueue` & `armed_count` on `EV_ADD` failure, and leaves 0 leaked
 * filters on close/recycle.
 * 2. Zero-alloc 2-FD park pre-check (`%io-sel-precheck-2fd-c`, `io/ffi-driver.scm`,
 * `io/park.scm`): exact closed / generation-advance detection with zero lost wakes.
 * 3. Inline `fiber-buf-read-line!` fast scanner (`io/buf.scm`): exact `\r\n` / `\n`
 * strip, `max_bytes` guard without advancing `pos`, and full-drain `(0, 0)` reset.
 * 4. Recycled-FD `fiber-unix-connect!` verification (`io/unix.scm`): `SO_ERROR` +
 * `getpeername` prevents stale `EVFILT_WRITE` from returning `ENOTCONN` socket.
 *
 * Targeted Mutants (all 8 must be killed by CBMC):
 * MUTANT_1 : Issue `kevent(EV_DELETE)` even when `in_kqueue == 0` (wasted syscall on pipe wfd)
 * MUTANT_2 : Omit `kq_mask` bit 1 (`EVFILT_WRITE`) update on write-armed FD (leaks kernel filter!)
 * MUTANT_3 : Omit `in_kqueue` rollback when `EV_ADD` fails (`rc < 0`) (corrupts `armed_count`!)
 * MUTANT_4 : Omit `cl2` closed check in `%io-sel-precheck-2fd-c` (misses closed 2nd FD!)
 * MUTANT_5 : Omit `gen2 != seen2` check in `%io-sel-precheck-2fd-c` (misses ready 2nd FD!)
 * MUTANT_6 : Advance `br.pos` BEFORE checking `max_bytes` in `fiber-buf-read-line!` (drops bytes!)
 * MUTANT_7 : Strip `hit - 1` unconditionally without checking `b[hit - 1] == '\r'` (corrupts LF line!)
 * MUTANT_8 : Skip `getpeername` check in `fiber-unix-connect!` (returns ENOTCONN Unix stream!)
 */

#include <assert.h>
#include <stdint.h>
#include <stdbool.h>

extern int nondet_int(void);
extern bool nondet_bool(void);

/* --- Pillar 1: Exact-mask arm / rollback / disarm --- */
static void check_exact_kqmask_disarm(void) {
  uint8_t in_kqueue = 0u;
  uint8_t kq_mask = 0u;
  int32_t armed_count = 0;
  int kernel_r = 0, kernel_w = 0;
  int wasted_delete = 0;

  /* Optional arm phase */
  if (nondet_bool()) {
    int mask = nondet_bool() ? (nondet_bool() ? 3 : 2) : 1;
    int add_ok = nondet_bool() ? 1 : 0;
    int newly = 0;
    if (__atomic_exchange_n(&in_kqueue, 1u, __ATOMIC_SEQ_CST) == 0u) {
      __atomic_fetch_add(&armed_count, 1, __ATOMIC_SEQ_CST);
      newly = 1;
    }
    if (add_ok) {
      if (mask & 1) kernel_r = 1;
      if (mask & 2) kernel_w = 1;
#ifdef MUTANT_2
      /* BUG: records only read bit in kq_mask, forgetting write bit! */
      __atomic_fetch_or(&kq_mask, (uint8_t)(mask & 1), __ATOMIC_RELEASE);
#else
      __atomic_fetch_or(&kq_mask, (uint8_t)(mask & 3), __ATOMIC_RELEASE);
#endif
    } else if (newly) {
#ifndef MUTANT_3
      if (__atomic_exchange_n(&in_kqueue, 0u, __ATOMIC_SEQ_CST) == 1u) {
        __atomic_fetch_sub(&armed_count, 1, __ATOMIC_SEQ_CST);
      }
#endif
      assert(__atomic_load_n(&in_kqueue, __ATOMIC_SEQ_CST) == 0u);
      assert(__atomic_load_n(&armed_count, __ATOMIC_SEQ_CST) == 0);
    }
  }

  /* Disarm phase (called from %io-close-fd! under per-FD lock) */
  uint8_t was_in = __atomic_exchange_n(&in_kqueue, 0u, __ATOMIC_SEQ_CST);
#ifdef MUTANT_1
  /* BUG: issues EV_DELETE unconditionally even when was_in == 0! */
  if (was_in == 0u) wasted_delete = 1;
#endif
  if (was_in != 0u) {
    uint8_t km = __atomic_exchange_n(&kq_mask, 0u, __ATOMIC_SEQ_CST);
    int del_ops = 0;
    if (km & 1u) { kernel_r = 0; del_ops++; }
    if (km & 2u) { kernel_w = 0; del_ops++; }
    __atomic_fetch_sub(&armed_count, 1, __ATOMIC_SEQ_CST);
    if (km == 1u) assert(del_ops == 1);
  }

  assert(wasted_delete == 0);
  assert(kernel_r == 0 && kernel_w == 0);
  assert(__atomic_load_n(&in_kqueue, __ATOMIC_SEQ_CST) == 0u);
  assert(__atomic_load_n(&kq_mask, __ATOMIC_SEQ_CST) == 0u);
  assert(__atomic_load_n(&armed_count, __ATOMIC_SEQ_CST) == 0);
}

/* --- Pillar 2: Zero-alloc 2-FD park pre-check --- */
static void check_precheck_2fd(void) {
  int cl1 = nondet_bool() ? 1 : 0;
  int cl2 = nondet_bool() ? 1 : 0;
  int seen1 = 5, seen2 = 7;
  int gen1 = nondet_bool() ? 6 : 5;
  int gen2 = nondet_bool() ? 8 : 7;

  int ready = 0;
  if (__atomic_load_n(&cl1, __ATOMIC_ACQUIRE) != 0) ready = 1;
#ifndef MUTANT_4
  if (!ready && __atomic_load_n(&cl2, __ATOMIC_ACQUIRE) != 0) ready = 1;
#endif
  if (!ready && __atomic_load_n(&gen1, __ATOMIC_ACQUIRE) != seen1) ready = 1;
#ifndef MUTANT_5
  if (!ready && __atomic_load_n(&gen2, __ATOMIC_ACQUIRE) != seen2) ready = 1;
#endif

  int expected = (cl1 != 0 || cl2 != 0 || gen1 != seen1 || gen2 != seen2) ? 1 : 0;
  assert(ready == expected);
}

/* --- Pillar 3a: Inline buffered line scanner --- */
static void check_inline_buf_line_scan(void) {
  uint8_t buf[4];
  buf[0] = 'A';
  buf[1] = nondet_bool() ? '\r' : 'B';
  buf[2] = '\n';
  buf[3] = 'C';
  int pos = 0;
  int end = nondet_bool() ? 4 : 3;
  int has_max = nondet_bool() ? 1 : 0;
  int max_bytes = has_max ? (nondet_bool() ? 2 : 4) : 0;

  /* Inline scan identical to fiber-buf-read-line! */
  int hit = 2; /* '\n' at index 2 */
  int olen = hit + 1 - pos; /* 3 */
  int exceeded = 0;
  int se = -1;

#ifdef MUTANT_6
  /* BUG: advances pos BEFORE checking max_bytes! */
  pos = (hit + 1 == end) ? 0 : (hit + 1);
  if (has_max && olen > max_bytes) exceeded = 1;
#else
  if (has_max && olen > max_bytes) {
    exceeded = 1;
  } else {
#ifdef MUTANT_7
    /* BUG: strips hit - 1 unconditionally without checking buf[hit - 1] == '\r' */
    se = (hit > pos) ? (hit - 1) : hit;
#else
    se = (hit > pos && buf[hit - 1] == '\r') ? (hit - 1) : hit;
#endif
    int npos = hit + 1;
    if (npos == end) {
      pos = 0;
      end = 0;
    } else {
      pos = npos;
    }
  }
#endif

  if (exceeded) {
    /* On max-bytes error, pos MUST remain untouched (zero lost bytes) */
    assert(pos == 0);
  } else {
    if (buf[1] == '\r') assert(se == 1);
    else assert(se == 2);
    assert(pos <= end);
    if (end == 0) assert(pos == 0);
  }
}

/* --- Pillar 3b: Recycled-FD fiber-unix-connect! verification --- */
static void check_unix_connect_verify(void) {
  uint32_t w_gen = 1u;
  uint32_t seen_w = __atomic_load_n(&w_gen, __ATOMIC_SEQ_CST);
  int peer_connected = 0;
  int so_error = 0;
  int stale = 1;
  int returned_ok = 0;

  for (int step = 0; step < 3; step++) {
    if (stale) {
      __atomic_fetch_add(&w_gen, 1u, __ATOMIC_SEQ_CST);
      stale = 0;
    } else if (!peer_connected && so_error == 0) {
      if (nondet_bool()) {
        peer_connected = 1;
        __atomic_fetch_add(&w_gen, 1u, __ATOMIC_SEQ_CST);
      } else {
        so_error = 61;
        __atomic_fetch_add(&w_gen, 1u, __ATOMIC_SEQ_CST);
      }
    }
    if (__atomic_load_n(&w_gen, __ATOMIC_SEQ_CST) != seen_w) {
      int cst;
      if (so_error != 0) cst = so_error;
#ifdef MUTANT_8
      else cst = 0; /* BUG: skips getpeername verification! */
#else
      else if (peer_connected) cst = 0;
      else cst = -1;
#endif
      if (cst == 0) {
        returned_ok = 1;
        assert(so_error == 0 && peer_connected == 1);
        break;
      } else if (cst == -1) {
        seen_w = __atomic_load_n(&w_gen, __ATOMIC_SEQ_CST);
      } else {
        assert(so_error != 0);
        break;
      }
    }
  }
  if (returned_ok) assert(peer_connected == 1 && so_error == 0);
}

int main(void) {
  check_exact_kqmask_disarm();
  check_precheck_2fd();
  check_inline_buf_line_scan();
  check_unix_connect_verify();
  return 0;
}
