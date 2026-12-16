/*
 * CBMC Symbolic Verification Harness:
 *   I/O Reactor Allocation Failure Propagation (`add_fd_err`) &
 *   Readiness Dirty-Bitmap Overflow Fallback (`dirty_overflow`):
 *   Symbolically injects nondeterministic OOM (`nondet_int()`) on every
 *   reactor growth operation (`fd_slots`, `want_fds`, `dirty_fds`) across
 *   multiple FDs and verifies:
 *   1. If any FD registration fails due to OOM, `add_fd_err` is set to
 *      `HEAP_OVERFLOW_ERR` so `device_select_impl` aborts BEFORE entering
 *      the kernel wait (never silently sleeps without monitoring a caller FD).
 *   2. Error-exit cleanup clears every `want_mask` back to 0.
 *   3. Even if `dirty_fds` growth fails inside `reactor_mark_ready`, setting
 *      `dirty_overflow = 1` guarantees `reactor_clear_dirty` clears EVERY
 *      readiness bit in `read_bits`/`write_bits` (zero stale readiness bits).
 *
 * Safe verification:
 *   cbmc --mm pso --bounds-check --signed-overflow-check --unwind 8 \
 *     modern-design/io-reactor/cbmc/reactor_oom_dirty_overflow_pso.c
 *
 * Mutation-killing checks (each MUST fail with exit code 10):
 *   -DMUTANT_IGNORE_ADD_FD_OOM
 *   -DMUTANT_DROP_DIRTY_OVERFLOW_FALLBACK
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

#define MAX_FDS 4
#define INIT_DIRTY_CAP 2
#define NO_ERR 0
#define HEAP_OVERFLOW_ERR -12

typedef struct {
  int fd_slots_cap;
  int want_mask[MAX_FDS];
  int want_fds[MAX_FDS];
  int want_count;
  int want_cap;
  int dirty_fds[MAX_FDS];
  int dirty_count;
  int dirty_cap;
  int dirty_overflow;
  int read_bits[MAX_FDS];
  int write_bits[MAX_FDS];
} sym_reactor;

static int sym_grow(int *cap, int need) {
  if (need <= *cap)
    return 1;
  if (nondet_int()) {
    *cap = MAX_FDS;
    return 1;
  }
  return 0; /* Symbolic OOM */
}

static void sym_add_fd(sym_reactor *r, int fd, int *add_fd_err, int *any_oom) {
  if (fd >= r->fd_slots_cap) {
    if (!sym_grow(&r->fd_slots_cap, fd + 1)) {
      *any_oom = 1;
#ifndef MUTANT_IGNORE_ADD_FD_OOM
      *add_fd_err = HEAP_OVERFLOW_ERR;
#endif
      return;
    }
  }
  if (r->want_mask[fd] == 0) {
    if (!sym_grow(&r->want_cap, r->want_count + 1) ||
        !sym_grow(&r->dirty_cap, r->want_count + 1)) {
      *any_oom = 1;
#ifndef MUTANT_IGNORE_ADD_FD_OOM
      *add_fd_err = HEAP_OVERFLOW_ERR;
#endif
      return;
    }
    r->want_fds[r->want_count++] = fd;
  }
  r->want_mask[fd] |= 1;
}

static void sym_mark_ready(sym_reactor *r, int fd) {
  if (!r->read_bits[fd] && !r->write_bits[fd]) {
    if (sym_grow(&r->dirty_cap, r->dirty_count + 1)) {
      r->dirty_fds[r->dirty_count++] = fd;
    } else {
#ifndef MUTANT_DROP_DIRTY_OVERFLOW_FALLBACK
      r->dirty_overflow = 1;
#endif
    }
  }
  r->read_bits[fd] = 1;
}

static void sym_clear_dirty(sym_reactor *r) {
  int k;
  if (r->dirty_overflow) {
    for (k = 0; k < MAX_FDS; k++) {
      r->read_bits[k] = 0;
      r->write_bits[k] = 0;
    }
    r->dirty_overflow = 0;
    r->dirty_count = 0;
    return;
  }
  for (k = 0; k < r->dirty_count; k++) {
    int fd = r->dirty_fds[k];
    r->read_bits[fd] = 0;
    r->write_bits[fd] = 0;
  }
  r->dirty_count = 0;
}

int main(void) {
  /* Scenario 1: Symbolic OOM during add_fd must propagate error before kernel wait. */
  {
    sym_reactor r = {0};
    int add_fd_err = NO_ERR;
    int any_oom = 0;
    int entered_kernel_wait = 0;
    int fd;

    r.fd_slots_cap = 2;
    r.want_cap = 2;
    r.dirty_cap = INIT_DIRTY_CAP;

    for (fd = 0; fd < MAX_FDS; fd++) {
      sym_add_fd(&r, fd, &add_fd_err, &any_oom);
    }

    if (add_fd_err == NO_ERR) {
      entered_kernel_wait = 1;
      /* Every requested FD must actually be registered if we enter kernel wait! */
      for (fd = 0; fd < MAX_FDS; fd++)
        assert(r.want_mask[fd] == 1);
    } else {
      /* Error-exit cleanup clears all want_mask entries. */
      int i;
      for (i = 0; i < r.want_count; i++)
        r.want_mask[r.want_fds[i]] = 0;
      r.want_count = 0;
      for (fd = 0; fd < MAX_FDS; fd++)
        assert(r.want_mask[fd] == 0);
    }
    assert(!(any_oom && entered_kernel_wait));
  }

  /* Scenario 2: Symbolic OOM inside mark_ready must still clear 100% of bits. */
  {
    sym_reactor r = {0};
    int fd;
    r.fd_slots_cap = MAX_FDS;
    r.dirty_cap = INIT_DIRTY_CAP;

    for (fd = 0; fd < MAX_FDS; fd++)
      sym_mark_ready(&r, fd);

    sym_clear_dirty(&r);

    for (fd = 0; fd < MAX_FDS; fd++) {
      assert(r.read_bits[fd] == 0);
      assert(r.write_bits[fd] == 0);
    }
  }

  return 0;
}
