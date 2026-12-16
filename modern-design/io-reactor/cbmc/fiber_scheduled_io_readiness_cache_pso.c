/*
 * protocol (runtime / runtime)
 * CBMC 6.11 PSO Verification Harness (`--mm pso --unwind 8`)
 *
 * 1-to-1 C11 atomic model of the Tokio-style single-word `ScheduledIo`
 * readiness-bit cache packed into `fiber_io_fd_state_t.{r_state, w_state}`:
 * state = (gen << 2) | (ready << 1) | has_waiter
 *
 * Targeted Mutants (8/8 must fail verification):
 * MUTANT=1: bump_and_clear omits `| 2ULL` (ready stays 0 after kqueue edge)
 * MUTANT=2: clear_ready_at uses unconditional fetch_and(~2ULL) without seen_gen guard
 * MUTANT=3: peek_ready_acq skips syscall even when armed == 0
 * MUTANT=4: clear_ready_at clears both bit 0 and bit 1 (`~3ULL`), clobbering waiter
 * MUTANT=5: bump_and_clear adds `+2ULL` instead of `+4ULL`, corrupting gen/ready
 * MUTANT=6: disarm omits setting ready = 1 on recycled FD
 * MUTANT=7: tcp4-poll skips updating g[idx] when ready == 0
 * MUTANT=8: arm_edge omits setting ready = 1 on newly armed FD
 */
#include <assert.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

int nondet_int(void);

typedef struct {
  uint64_t r_state;
  uint8_t  armed;
} fd_state_t;

static inline int st_gen_acq(const fd_state_t *st) {
  uint64_t s = __atomic_load_n(&st->r_state, __ATOMIC_ACQUIRE);
  return (int)((s >> 2) & 0x3fffffffULL);
}

static inline int st_publish_waiter_and_gen(fd_state_t *st) {
  uint64_t old = __atomic_fetch_or(&st->r_state, 1ULL, __ATOMIC_SEQ_CST);
  return (int)((old >> 2) & 0x3fffffffULL);
}

static inline int st_peek_ready_acq(const fd_state_t *st, int *seen_out) {
  uint64_t s = __atomic_load_n(&st->r_state, __ATOMIC_ACQUIRE);
  *seen_out = (int)((s >> 2) & 0x3fffffffULL);
#if MUTANT != 3
  if ((__atomic_load_n(&st->armed, __ATOMIC_ACQUIRE) & 1u) == 0u) return 1;
#endif
  return (int)((s >> 1) & 1ULL);
}

static inline void st_clear_ready_at(fd_state_t *st, int seen_gen) {
#if MUTANT == 2
  (void)seen_gen;
  __atomic_fetch_and(&st->r_state, ~2ULL, __ATOMIC_RELEASE);
#elif MUTANT == 4
  uint64_t cur = __atomic_load_n(&st->r_state, __ATOMIC_RELAXED);
  if (((int)((cur >> 2) & 0x3fffffffULL)) == seen_gen && (cur & 2ULL) != 0ULL) {
    __atomic_compare_exchange_n(&st->r_state, &cur, cur & ~3ULL, 0, __ATOMIC_RELEASE, __ATOMIC_RELAXED);
  }
#else
  uint64_t cur = __atomic_load_n(&st->r_state, __ATOMIC_RELAXED);
  if (((int)((cur >> 2) & 0x3fffffffULL)) == seen_gen && (cur & 2ULL) != 0ULL) {
    __atomic_compare_exchange_n(&st->r_state, &cur, cur & ~2ULL, 0, __ATOMIC_RELEASE, __ATOMIC_RELAXED);
  }
#endif
}

static inline int st_bump_and_clear(fd_state_t *st) {
  uint64_t cur = __atomic_load_n(&st->r_state, __ATOMIC_RELAXED);
#if MUTANT == 1
  uint64_t next = (cur + 4ULL) & ~1ULL;
#elif MUTANT == 5
  uint64_t next = ((cur + 2ULL) & ~1ULL) | 2ULL;
#else
  uint64_t next = ((cur + 4ULL) & ~1ULL) | 2ULL;
#endif
  if (__atomic_compare_exchange_n(&st->r_state, &cur, next, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
    return (int)(cur & 1ULL);
  }
  /* Retry once under contention */
#if MUTANT == 1
  next = (cur + 4ULL) & ~1ULL;
#elif MUTANT == 5
  next = ((cur + 2ULL) & ~1ULL) | 2ULL;
#else
  next = ((cur + 4ULL) & ~1ULL) | 2ULL;
#endif
  if (__atomic_compare_exchange_n(&st->r_state, &cur, next, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)) {
    return (int)(cur & 1ULL);
  }
  return 0;
}

static inline void st_arm_edge(fd_state_t *st) {
  uint8_t old_arm = __atomic_load_n(&st->armed, __ATOMIC_ACQUIRE);
#if MUTANT != 8
  if (!(old_arm & 1u)) __atomic_fetch_or(&st->r_state, 2ULL, __ATOMIC_RELEASE);
#endif
  __atomic_store_n(&st->armed, (uint8_t)(old_arm | 1u), __ATOMIC_RELEASE);
}

static inline void st_disarm(fd_state_t *st) {
  __atomic_store_n(&st->armed, 0u, __ATOMIC_SEQ_CST);
#if MUTANT != 6
  __atomic_fetch_or(&st->r_state, 2ULL, __ATOMIC_RELEASE);
#endif
}

int main(void) {
  /* 1. Fresh unarmed FD: peek_ready_acq MUST force syscall even when ready==0 */
  {
    fd_state_t st = { 0ULL, 0u };
    int seen = -1;
    int rdy = st_peek_ready_acq(&st, &seen);
    assert(rdy == 1);
    assert(seen == 0);
  }

  /* 2. Newly armed FD starts optimistically ready==1 */
  {
    fd_state_t st = { 0ULL, 0u };
    st_arm_edge(&st);
    int seen = -1;
    int rdy = st_peek_ready_acq(&st, &seen);
    assert(rdy == 1);
    assert(seen == 0);
  }

  /* 3. EAGAIN clear_ready_at(seen) clears bit 1 and preserves gen & waiter bit 0 */
  {
    fd_state_t st = { (5ULL << 2) | 2ULL | 1ULL, 1u };
    st_clear_ready_at(&st, 5);
    assert(st_gen_acq(&st) == 5);
    assert((st.r_state & 2ULL) == 0ULL);
    assert((st.r_state & 1ULL) == 1ULL);
  }

  /* 4. Concurrent bump_and_clear vs EAGAIN clear_ready_at(old_seen) race */
  {
    fd_state_t st = { (3ULL << 2) | 2ULL, 1u };
    int seen = -1;
    int rdy = st_peek_ready_acq(&st, &seen);
    assert(rdy == 1 && seen == 3);
    /* Kqueue delivers new edge before clear_ready_at executes */
    (void)st_bump_and_clear(&st);
    assert(st_gen_acq(&st) == 4);
    assert((st.r_state & 2ULL) == 2ULL);
    /* Stale clear_ready_at(3) must NOT clobber ready=1 */
    st_clear_ready_at(&st, seen);
    assert(st_gen_acq(&st) == 4);
    assert((st.r_state & 2ULL) == 2ULL);
  }

  /* 5. Dekker skip-syscall vs concurrent kqueue bump_and_clear (zero lost wakeup) */
  {
    fd_state_t st = { (7ULL << 2), 1u }; /* armed=1, ready=0, waiter=0 */
    int seen = -1;
    int rdy = st_peek_ready_acq(&st, &seen);
    assert(rdy == 0 && seen == 7);
    int order = nondet_int();
    if (order) {
      /* Bump before publish */
      (void)st_bump_and_clear(&st);
      int g = st_publish_waiter_and_gen(&st);
      assert(g != seen); /* immediate retry */
      assert((st.r_state & 2ULL) == 2ULL);
    } else {
      /* Publish before bump */
      int g = st_publish_waiter_and_gen(&st);
      assert(g == seen);
      int woke = st_bump_and_clear(&st);
      assert(woke == 1); /* immediate wakeup */
      assert((st.r_state & 2ULL) == 2ULL);
      assert(st_gen_acq(&st) == 8);
    }
  }

  /* 6. Disarm + FD recycle starts optimistically ready==1 */
  {
    fd_state_t st = { (9ULL << 2), 1u }; /* armed=1, ready=0 */
    st_disarm(&st);
    assert((st.r_state & 2ULL) == 2ULL);
    st_arm_edge(&st);
    int seen = -1;
    int rdy = st_peek_ready_acq(&st, &seen);
    assert(rdy == 1);
  }

  /* 7. 4-socket tcp4-poll zero-syscall skip populates g[idx] for Dekker registration */
  {
    fd_state_t s[2] = { { (2ULL << 2), 1u }, { (4ULL << 2) | 2ULL, 1u } };
    int g[2] = { -1, -1 };
    int syscalls = 0;
    for (int i = 0; i < 2; i++) {
      int seen = -1;
      int rdy = st_peek_ready_acq(&s[i], &seen);
#if MUTANT != 7
      g[i] = seen;
#else
      if (rdy) g[i] = seen;
#endif
      if (!rdy) continue;
      syscalls++;
      /* Simulate EAGAIN on s[1] */
      st_clear_ready_at(&s[i], seen);
    }
    assert(syscalls == 1);      /* s[0] skipped with 0 syscalls! */
    assert(g[0] == 2);          /* s[0] recorded exact seen_gen for Dekker */
    assert(g[1] == 4);
    /* Concurrent edge on s[0] breaks Dekker check */
    (void)st_bump_and_clear(&s[0]);
    assert(st_gen_acq(&s[0]) != g[0]);
    assert((s[0].r_state & 2ULL) == 2ULL);
  }

  return 0;
}
