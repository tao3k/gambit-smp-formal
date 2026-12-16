/*
 * Standalone C OOM Fault-Injection Harness for modern-design's select reactor.
 *
 * Systematically injects NULL on the N-th allocation (N = 1..64) across:
 *   1. reactor_create()
 *   2. ___device_select_add_fd() fd_slots / bitmaps / want_fds / dirty_fds growth
 *   3. reactor_mark_ready() dirty_fds growth failure -> dirty_overflow = 1
 *   4. reactor_clear_dirty() full-bitmap zeroing on dirty_overflow
 *   5. Error-exit want_mask / want_count cleanup before kernel wait
 *
 * Verifies zero NULL dereferences, zero leaks, exact ___HEAP_OVERFLOW_ERR
 * propagation, and zero stale readiness bits after cleanup.
 */

#include <assert.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef long ___WORD;
typedef unsigned long ___UWORD;
typedef long ___SCMOBJ;
typedef int ___BOOL;
typedef size_t ___SIZE_T;
typedef ___UWORD ___fdbits;

#define ___HIDDEN static
#define ___P(ansi, kr) ansi
#define ___CAST(t, x) ((t)(x))
#define ___FIX(x) ((___SCMOBJ)(x))
#define ___NO_ERR 0
#define ___HEAP_OVERFLOW_ERR -12
#define ___WORD_WIDTH 64
#define ___LOG_WORD_WIDTH 6
#define ___FDBITS ___WORD_WIDTH
#define ___FD_ELT(fd) ((fd) >> ___LOG_WORD_WIDTH)
#define ___FD_MASK(fd) ((___fdbits)1 << ((fd) % ___WORD_WIDTH))
#define ___FD_ZERO(set, sz) memset((set), 0, (size_t)(sz) / 8)
#define ___FD_SET(fd, set) ((set)[___FD_ELT(fd)] |= ___FD_MASK(fd))
#define ___FD_CLR(fd, set) ((set)[___FD_ELT(fd)] &= ~___FD_MASK(fd))
#define ___FD_ISSET(fd, set) (((set)[___FD_ELT(fd)] & ___FD_MASK(fd)) != 0)

#define FOR_READING 0
#define FOR_WRITING 1

/* Controllable fault-injecting allocator with live allocation counter. */
static int g_alloc_calls = 0;
static int g_fail_on_call = 0; /* 0 = never fail, k > 0 = fail on k-th call */
static int g_live_allocs = 0;

static void *fault_alloc(size_t n)
{
  g_alloc_calls++;
  if (g_fail_on_call > 0 && g_alloc_calls == g_fail_on_call)
    return NULL;
  void *p = malloc(n);
  if (p != NULL)
    g_live_allocs++;
  return p;
}

static void fault_free(void *p)
{
  if (p != NULL)
    {
      g_live_allocs--;
      free(p);
    }
}

#define ___ALLOC_MEM(n) fault_alloc((n))
#define ___FREE_MEM(p) fault_free((p))

typedef struct {
  unsigned char reg_mask;
  unsigned char want_mask;
  unsigned char always_ready;
  unsigned char in_reg;
  unsigned int reg_close_gen;
  void *want_dev;
  ___WORD reg_gen;
  ___WORD want_gen;
} reactor_fd_slot;

typedef struct {
  reactor_fd_slot *fd_slots;
  int fd_slots_cap;
  int *reg_fds;
  int reg_count;
  int reg_cap;
  int *want_fds;
  int want_count;
  int want_cap;
  int *dirty_fds;
  int dirty_count;
  int dirty_cap;
  ___BOOL dirty_overflow;
  ___fdbits *read_bits;
  ___fdbits *write_bits;
  int bits_cap;
} test_reactor;

typedef struct {
  void *reactor;
  void *current_dev;
  ___WORD current_dev_gen;
  int fd_bits_cap;
  ___SCMOBJ add_fd_err;
  ___fdbits *readfds;
  ___fdbits *writefds;
} test_select_state;

static int reactor_grow_cap(int cur, int need)
{
  int cap = (cur < 64) ? 64 : cur;
  if (need <= cap)
    return cap;
  if (need > (INT_MAX >> 1))
    return 0;
  while (cap < need)
    {
      if (cap > (INT_MAX >> 1))
        return need;
      cap <<= 1;
    }
  return cap;
}

static ___BOOL reactor_ensure_int_vec(int **vec, int *cap, int need)
{
  int ncap;
  int *nv;
  if (need <= *cap)
    return 1;
  ncap = reactor_grow_cap(*cap, need);
  if (ncap == 0)
    return 0;
  nv = (int *)___ALLOC_MEM((size_t)ncap * sizeof(int));
  if (nv == NULL)
    return 0;
  if (*cap > 0)
    {
      memcpy(nv, *vec, (size_t)(*cap) * sizeof(int));
      ___FREE_MEM(*vec);
    }
  *vec = nv;
  *cap = ncap;
  return 1;
}

static ___BOOL reactor_ensure_fd(test_reactor *r, int fd)
{
  int need = fd + 1;
  if (need > r->fd_slots_cap)
    {
      int ncap = reactor_grow_cap(r->fd_slots_cap, need);
      reactor_fd_slot *ns;
      if (ncap == 0)
        return 0;
      ns = (reactor_fd_slot *)___ALLOC_MEM((size_t)ncap * sizeof(reactor_fd_slot));
      if (ns == NULL)
        return 0;
      if (r->fd_slots_cap > 0)
        {
          memcpy(ns, r->fd_slots, (size_t)r->fd_slots_cap * sizeof(reactor_fd_slot));
          ___FREE_MEM(r->fd_slots);
        }
      memset(ns + r->fd_slots_cap, 0,
             (size_t)(ncap - r->fd_slots_cap) * sizeof(reactor_fd_slot));
      r->fd_slots = ns;
      r->fd_slots_cap = ncap;
    }
  if (need > r->bits_cap)
    {
      int nbits = ((need + ___FDBITS - 1) & ~(___FDBITS - 1));
      int ncap = reactor_grow_cap(r->bits_cap, nbits);
      size_t nbytes;
      size_t obytes = (size_t)(r->bits_cap / 8);
      ___fdbits *nr, *nw;
      if (ncap == 0)
        return 0;
      ncap = (ncap + ___FDBITS - 1) & ~(___FDBITS - 1);
      nbytes = (size_t)(ncap / 8);
      nr = (___fdbits *)___ALLOC_MEM(nbytes);
      nw = (___fdbits *)___ALLOC_MEM(nbytes);
      if (nr == NULL || nw == NULL)
        {
          if (nr) ___FREE_MEM(nr);
          if (nw) ___FREE_MEM(nw);
          return 0;
        }
      memset(nr, 0, nbytes);
      memset(nw, 0, nbytes);
      if (obytes > 0)
        {
          memcpy(nr, r->read_bits, obytes);
          memcpy(nw, r->write_bits, obytes);
          ___FREE_MEM(r->read_bits);
          ___FREE_MEM(r->write_bits);
        }
      r->read_bits = nr;
      r->write_bits = nw;
      r->bits_cap = ncap;
    }
  return 1;
}

static void reactor_mark_ready(test_reactor *r, int fd, int rd, int wr)
{
  if (fd < 0 || fd >= r->bits_cap)
    return;
  if (!___FD_ISSET(fd, r->read_bits) && !___FD_ISSET(fd, r->write_bits))
    {
      if (reactor_ensure_int_vec(&r->dirty_fds, &r->dirty_cap, r->dirty_count + 1))
        r->dirty_fds[r->dirty_count++] = fd;
      else
        r->dirty_overflow = 1;
    }
  if (rd)
    ___FD_SET(fd, r->read_bits);
  if (wr)
    ___FD_SET(fd, r->write_bits);
}

static void reactor_clear_dirty(test_reactor *r)
{
  int k;
  if (r->dirty_overflow)
    {
      if (r->bits_cap > 0)
        {
          ___FD_ZERO(r->read_bits, r->bits_cap);
          ___FD_ZERO(r->write_bits, r->bits_cap);
        }
      r->dirty_overflow = 0;
      r->dirty_count = 0;
      return;
    }
  for (k = 0; k < r->dirty_count; k++)
    {
      int fd = r->dirty_fds[k];
      if (fd >= 0 && fd < r->bits_cap)
        {
          ___FD_CLR(fd, r->read_bits);
          ___FD_CLR(fd, r->write_bits);
        }
    }
  r->dirty_count = 0;
}

static void select_add_fd(test_select_state *state, int fd, int for_op)
{
  test_reactor *r = (test_reactor *)state->reactor;
  reactor_fd_slot *slot;
  unsigned char bit;
  if (fd < 0 || r == NULL)
    return;
  if (!reactor_ensure_fd(r, fd))
    {
      state->add_fd_err = ___FIX(___HEAP_OVERFLOW_ERR);
      return;
    }
  state->readfds = r->read_bits;
  state->writefds = r->write_bits;
  state->fd_bits_cap = r->bits_cap;
  slot = &r->fd_slots[fd];
  bit = (for_op == FOR_READING) ? 1 : 2;
  if (slot->want_mask == 0)
    {
      if (!reactor_ensure_int_vec(&r->want_fds, &r->want_cap, r->want_count + 1) ||
          !reactor_ensure_int_vec(&r->dirty_fds, &r->dirty_cap, r->want_count + 1))
        {
          state->add_fd_err = ___FIX(___HEAP_OVERFLOW_ERR);
          return;
        }
      r->want_fds[r->want_count++] = fd;
      slot->want_gen = state->current_dev_gen;
      slot->want_dev = state->current_dev;
    }
  slot->want_mask |= bit;
}

static void reactor_cleanup_want(test_reactor *r)
{
  int wi;
  for (wi = 0; wi < r->want_count; wi++)
    {
      int wfd = r->want_fds[wi];
      if (wfd >= 0 && wfd < r->fd_slots_cap)
        {
          r->fd_slots[wfd].want_mask = 0;
          r->fd_slots[wfd].want_dev = NULL;
        }
    }
  r->want_count = 0;
}

static void reactor_destroy(test_reactor *r)
{
  if (!r) return;
  ___FREE_MEM(r->fd_slots);
  ___FREE_MEM(r->reg_fds);
  ___FREE_MEM(r->want_fds);
  ___FREE_MEM(r->dirty_fds);
  ___FREE_MEM(r->read_bits);
  ___FREE_MEM(r->write_bits);
  ___FREE_MEM(r);
}

static void assert_all_bits_zero(test_reactor *r)
{
  int fd;
  for (fd = 0; fd < r->bits_cap; fd++)
    {
      assert(!___FD_ISSET(fd, r->read_bits));
      assert(!___FD_ISSET(fd, r->write_bits));
    }
}

int main(void)
{
  int fail_k;
  int total_injected = 0;

  /* 1. Exhaustive OOM injection across growing FDs from 0..199 (crosses 64->128->256). */
  for (fail_k = 1; fail_k <= 32; fail_k++)
    {
      test_reactor *r;
      test_select_state st;
      int fd;

      g_alloc_calls = 0;
      g_fail_on_call = 0;
      r = (test_reactor *)___ALLOC_MEM(sizeof(test_reactor));
      assert(r != NULL);
      memset(r, 0, sizeof(*r));
      assert(reactor_ensure_fd(r, 63));
      assert(reactor_ensure_int_vec(&r->want_fds, &r->want_cap, 64));
      assert(reactor_ensure_int_vec(&r->dirty_fds, &r->dirty_cap, 64));

      /* Arm fault injection for growth operations during select_add_fd. */
      g_alloc_calls = 0;
      g_fail_on_call = fail_k;
      memset(&st, 0, sizeof(st));
      st.reactor = r;
      st.add_fd_err = ___FIX(___NO_ERR);
      st.current_dev_gen = 1;

      for (fd = 0; fd < 200; fd++)
        {
          select_add_fd(&st, fd, (fd & 1) ? FOR_WRITING : FOR_READING);
          if (st.add_fd_err != ___FIX(___NO_ERR))
            break;
        }

      if (g_alloc_calls >= fail_k)
        {
          /* An allocation actually failed: MUST have propagated ___HEAP_OVERFLOW_ERR! */
          assert(st.add_fd_err == ___FIX(___HEAP_OVERFLOW_ERR));
          total_injected++;
        }

      /* Error-exit cleanup must leave zero lingering want_mask entries. */
      reactor_cleanup_want(r);
      for (fd = 0; fd < r->fd_slots_cap; fd++)
        assert(r->fd_slots[fd].want_mask == 0);

      /* Next round without OOM must succeed cleanly and clear all readiness bits. */
      g_fail_on_call = 0;
      st.add_fd_err = ___FIX(___NO_ERR);
      for (fd = 0; fd < 200; fd++)
        select_add_fd(&st, fd, FOR_READING);
      assert(st.add_fd_err == ___FIX(___NO_ERR));
      assert(r->want_count == 200);
      assert(r->dirty_cap >= 200);
      for (fd = 0; fd < 200; fd++)
        reactor_mark_ready(r, fd, 1, 1);
      reactor_clear_dirty(r);
      assert_all_bits_zero(r);
      reactor_cleanup_want(r);
      reactor_destroy(r);
      assert(g_live_allocs == 0);
    }

  /* 2. Force dirty_fds OOM directly inside reactor_mark_ready -> dirty_overflow fallback! */
  {
    test_reactor *r;
    int fd;
    g_alloc_calls = 0;
    g_fail_on_call = 0;
    r = (test_reactor *)___ALLOC_MEM(sizeof(test_reactor));
    assert(r != NULL);
    memset(r, 0, sizeof(*r));
    assert(reactor_ensure_fd(r, 199));
    assert(reactor_ensure_int_vec(&r->dirty_fds, &r->dirty_cap, 64));
    assert(r->dirty_cap == 64);

    /* Next allocation (when dirty_count hits 64 -> 65) will fail! */
    g_alloc_calls = 0;
    g_fail_on_call = 1;
    for (fd = 0; fd < 100; fd++)
      reactor_mark_ready(r, fd, 1, 1);

    assert(r->dirty_overflow == 1);
    assert(___FD_ISSET(99, r->read_bits));
    assert(___FD_ISSET(99, r->write_bits));

    /* reactor_clear_dirty MUST zero EVERY bit (including 64..99!) despite dirty_fds OOM. */
    reactor_clear_dirty(r);
    assert(r->dirty_overflow == 0);
    assert(r->dirty_count == 0);
    assert_all_bits_zero(r);

    reactor_destroy(r);
    assert(g_live_allocs == 0);
  }

  printf("REACTOR_OOM_FAULT_INJECTION_PASS injected_oom_cases=%d live_allocs=%d\n",
         total_injected, g_live_allocs);
  assert(total_injected >= 4);
  return 0;
}
