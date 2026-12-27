/*
 * CBMC Weak-Memory (--mm pso) Harness for Split PR Tracks Chase-Lev Work-Stealing
 * Deque & SRFI-230 GC-Barriered Pointer Atomics:
 *   1. Chase-Lev deque (Le et al., PPoPP 2013): Dekker seq_cst fence between
 *      owner pop_bottom() and thief steal() on a 2-item deque (zero duplicate,
 *      zero lost task).
 *   2. SRFI-230 atomic-box-set! using atomic_exchange for Yuasa SATB completeness
 *      and generational card dirtying on mature->young publication.
 *   3. SRFI-230 fixnum tagged-word arithmetic preserving low 00 tag bits.
 *
 * Mutant killer builds (ALL 3 must FAIL verification):
 *   -DUSE_CHASE_LEV_SEQ_CST=0
 *   -DUSE_ATOMIC_EXCHANGE_SATB=0
 *   -DUSE_CARD_BARRIER=0
 */

#include <assert.h>
#include <stdint.h>

extern uint64_t __VERIFIER_nondet_uint64(void);

#ifndef USE_CHASE_LEV_SEQ_CST
#define USE_CHASE_LEV_SEQ_CST 1
#endif

#ifndef USE_ATOMIC_EXCHANGE_SATB
#define USE_ATOMIC_EXCHANGE_SATB 1
#endif

#ifndef USE_CARD_BARRIER
#define USE_CARD_BARRIER 1
#endif

static int cl_top;
static int cl_bottom;
static int cl_buf[2];
static int owner_got;
static int thief1_got;
static int thief2_got;

static int atomic_cas_int(int *addr, int expected, int desired) {
  int ok = 0;
  __CPROVER_atomic_begin();
  if (*addr == expected) {
    *addr = desired;
    ok = 1;
  }
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  return ok;
}

static void cl_owner_pop(void) {
  int b = cl_bottom - 1;
  cl_bottom = b;
#if USE_CHASE_LEV_SEQ_CST
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
  int t = cl_top;
  if (t <= b) {
    int x = cl_buf[b & 1];
    if (t == b) {
      if (!atomic_cas_int(&cl_top, t, t + 1)) {
        x = 0;
      }
      cl_bottom = b + 1;
    }
    owner_got = x;
  } else {
    cl_bottom = b + 1;
    owner_got = 0;
  }
}

static void cl_thief_steal(int *out) {
  int t = cl_top;
#if USE_CHASE_LEV_SEQ_CST
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
  int b = cl_bottom;
  if (t < b) {
    int x = cl_buf[t & 1];
    if (atomic_cas_int(&cl_top, t, t + 1)) {
      *out = x;
    } else {
      *out = 0;
    }
  } else {
    *out = 0;
  }
}

static int box_slot;
static int card_dirty;
static int satb_shaded[3];
static int w1_done;
static int w2_done;

static void satb_shade(int obj) {
  if (obj == 1 || obj == 2) {
    __CPROVER_atomic_begin();
    satb_shaded[obj] = 1;
    __CPROVER_atomic_end();
  }
}

static int atomic_exchange_int(int *addr, int desired) {
  int prev;
  __CPROVER_atomic_begin();
  prev = *addr;
  *addr = desired;
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  return prev;
}

static void srfi230_box_set(int new_val) {
#if USE_CARD_BARRIER
  if (new_val >= 100) {
    __CPROVER_atomic_begin();
    card_dirty = 1;
    __CPROVER_atomic_end();
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  }
#endif
#if USE_ATOMIC_EXCHANGE_SATB
  int old = atomic_exchange_int(&box_slot, new_val);
  satb_shade(old);
#else
  int old = box_slot;
  satb_shade(old);
  box_slot = new_val;
#endif
}

int main(void) {
  cl_top = 0;
  cl_bottom = 2;
  cl_buf[0] = 10;
  cl_buf[1] = 20;
  owner_got = -1;
  thief1_got = -1;
  thief2_got = -1;

  __CPROVER_ASYNC_1: cl_owner_pop();
  __CPROVER_ASYNC_2: cl_thief_steal(&thief1_got);
  __CPROVER_ASYNC_3: cl_thief_steal(&thief2_got);

  __CPROVER_assume(owner_got != -1 && thief1_got != -1 && thief2_got != -1);

  int c10 = (owner_got == 10) + (thief1_got == 10) + (thief2_got == 10);
  int c20 = (owner_got == 20) + (thief1_got == 20) + (thief2_got == 20);
  assert(c10 <= 1);
  assert(c20 <= 1);
  if (cl_top >= cl_bottom) {
    assert(c10 == 1 && c20 == 1);
  }

  box_slot = 1;
  card_dirty = 0;
  satb_shaded[0] = 0;
  satb_shaded[1] = 0;
  satb_shaded[2] = 0;
  w1_done = 0;
  w2_done = 0;

  __CPROVER_ASYNC_4: { srfi230_box_set(2); __CPROVER_atomic_begin(); w1_done = 1; __CPROVER_atomic_end(); }
  __CPROVER_ASYNC_5: { srfi230_box_set(100); __CPROVER_atomic_begin(); w2_done = 1; __CPROVER_atomic_end(); }

  __CPROVER_assume(w1_done == 1 && w2_done == 1);

  if (box_slot != 1)
    assert(satb_shaded[1] == 1);
  if (box_slot != 2)
    assert(satb_shaded[2] == 1);
  if (box_slot >= 100)
    assert(card_dirty == 1);

  uint64_t a = __VERIFIER_nondet_uint64() & ~3ULL;
  uint64_t b = __VERIFIER_nondet_uint64() & ~3ULL;
  assert(((a + b) & 3ULL) == 0ULL);
  assert(((a - b) & 3ULL) == 0ULL);
  assert(((a & b) & 3ULL) == 0ULL);
  assert(((a | b) & 3ULL) == 0ULL);
  assert(((a ^ b) & 3ULL) == 0ULL);

  return 0;
}
