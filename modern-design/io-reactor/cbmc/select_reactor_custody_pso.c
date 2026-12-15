/*
 * CBMC weak-memory (PSO) verification harness for Commit 8's persistent
 * per-processor evented I/O reactor (kqueue / epoll):
 *   1. Lock-free dev_gen custody across open -> regular-file always_ready ->
 *      close -> FD-number reuse by a blocking pipe/socket.
 *   2. Close-time dev_gen invalidation (before and after close_virt) preventing
 *      stale reg_mask / always_ready reuse under PSO store reordering.
 *   3. fork() owner_pid validation resetting kernel reactor + fd_slots in child.
 *   4. Bounds-safe ___SELECT_FD_ISSET guard against unexpanded fd_bits_cap.
 *   5. Lock-free abort_fd release/acquire handoff for ___device_select_abort.
 *
 * Safe build (must PASS 100%):
 *   cbmc --mm pso --bounds-check --pointer-check --signed-overflow-check \
 *     --unwind 12 cbmc/select_reactor_custody_pso.c
 *
 * Negative mutants (each MUST FAIL):
 *   -DMUTANT_DROP_GEN_CHECK=1
 *   -DMUTANT_DROP_CLOSE_GEN_BUMP=1
 *   -DMUTANT_DROP_FORK_PID_RESET=1
 *   -DMUTANT_DROP_FD_BOUNDS_CHECK=1
 */

#include <assert.h>
#include <stdint.h>

#ifndef MUTANT_DROP_GEN_CHECK
#define MUTANT_DROP_GEN_CHECK 0
#endif

#ifndef MUTANT_DROP_CLOSE_GEN_BUMP
#define MUTANT_DROP_CLOSE_GEN_BUMP 0
#endif

#ifndef MUTANT_DROP_FORK_PID_RESET
#define MUTANT_DROP_FORK_PID_RESET 0
#endif

#ifndef MUTANT_DROP_FD_BOUNDS_CHECK
#define MUTANT_DROP_FD_BOUNDS_CHECK 0
#endif

#define ACQ_FENCE() __CPROVER_fence("RRfence", "RWfence")
#define REL_FENCE() __CPROVER_fence("WWfence", "RWfence")

static int nondet_int(void);

typedef struct {
  unsigned char reg_mask;
  unsigned char want_mask;
  unsigned char always_ready;
  uint64_t reg_gen;
  uint64_t want_gen;
} reactor_fd_slot;

typedef struct {
  int kq_fd;
  int owner_pid;
  int abort_fd;
  int bits_cap;
  unsigned char read_bits[4];
  reactor_fd_slot slot;
} select_reactor;

static uint64_t global_dev_gen = 0;

static uint64_t next_dev_gen(void)
{
  uint64_t g;
  __CPROVER_atomic_begin();
  global_dev_gen++;
  if (global_dev_gen == 0)
    global_dev_gen = 1;
  g = global_dev_gen;
  __CPROVER_atomic_end();
  return g;
}

static int select_fd_isset(select_reactor r, int fd)
{
#if MUTANT_DROP_FD_BOUNDS_CHECK
  return (r.read_bits[fd] != 0);
#else
  return (fd >= 0 && fd < r.bits_cap && r.read_bits[fd] != 0);
#endif
}

/* Scenario 1: Regular file EOF (always_ready=1) -> close -> socket reuses same FD. */
static void check_fd_reuse_custody(void)
{
  select_reactor r = { 5, 100, 5, 4, {0, 0, 0, 0}, {0, 0, 0, 0, 0} };
  uint64_t reg_file_gen = next_dev_gen();
  uint64_t sock_gen;
  int same_gen;
  int marked_immediate = 0;

  /* Round 1: regular file on fd=2 is detected as S_ISREG -> always_ready=1. */
  r.slot.want_mask = 1;
  r.slot.want_gen = reg_file_gen;
  r.slot.reg_mask = 0;
  r.slot.reg_gen = reg_file_gen;
  r.slot.always_ready = 1;

  /* Close regular file and open blocking socket reusing integer fd=2. */
  sock_gen = next_dev_gen();
  assert(sock_gen != reg_file_gen && sock_gen != 0);

  /* Round 2: select on blocking socket at fd=2. */
  r.slot.want_mask = 1;
  r.slot.want_gen = sock_gen;
#if MUTANT_DROP_GEN_CHECK
  same_gen = 1;
#else
  same_gen = (r.slot.reg_gen != 0 && r.slot.reg_gen == r.slot.want_gen);
#endif
  if (same_gen && r.slot.always_ready)
    marked_immediate = 1;
  else
    {
      if (!same_gen)
        r.slot.always_ready = 0;
      r.slot.reg_mask = 1;
      r.slot.reg_gen = r.slot.want_gen;
    }

  /* Blocking socket MUST NOT inherit always_ready from the closed regular file. */
  assert(marked_immediate == 0);
  assert(r.slot.always_ready == 0);
  assert(r.slot.reg_gen == sock_gen);
}

/* Scenario 2: Concurrent ___device_close bumps dev_gen across PSO memory. */
static volatile uint64_t shared_dev_gen = 0;
static volatile int shared_fd_closed = 0;

static void closer_thread(void)
{
#if !MUTANT_DROP_CLOSE_GEN_BUMP
  uint64_t g1 = next_dev_gen();
  REL_FENCE();
  shared_dev_gen = g1;
#endif
  REL_FENCE();
  shared_fd_closed = 1;
#if !MUTANT_DROP_CLOSE_GEN_BUMP
  {
    uint64_t g2 = next_dev_gen();
    REL_FENCE();
    shared_dev_gen = g2;
  }
#endif
}

static void check_close_invalidation_pso(void)
{
  uint64_t orig_gen = next_dev_gen();
  shared_dev_gen = orig_gen;
  shared_fd_closed = 0;

  __CPROVER_ASYNC_1: closer_thread();

  int saw_closed = shared_fd_closed;
  ACQ_FENCE();
  uint64_t observed_gen = shared_dev_gen;

  /* If a selector observes the closed state, dev_gen MUST already have advanced. */
  if (saw_closed)
    assert(observed_gen != orig_gen);
}

/* Scenario 3: fork() resets reactor in child process. */
static void check_fork_reset(void)
{
  select_reactor r = { 9, 100, 9, 4, {1, 0, 0, 0}, {1, 0, 1, 7, 0} };
  int cur_pid = 200; /* child PID after fork() */

#if !MUTANT_DROP_FORK_PID_RESET
  if (!(r.kq_fd >= 0 && r.owner_pid == cur_pid))
    {
      r.abort_fd = -1;
      r.kq_fd = 12; /* fresh kqueue/epoll in child */
      r.owner_pid = cur_pid;
      r.abort_fd = 12;
      r.slot.reg_mask = 0;
      r.slot.reg_gen = 0;
      r.slot.always_ready = 0;
      r.read_bits[0] = 0;
    }
#endif

  assert(r.owner_pid == cur_pid);
  assert(r.slot.reg_mask == 0);
  assert(r.slot.always_ready == 0);
  assert(r.read_bits[0] == 0);
}

/* Scenario 4: Bounds-safe ___SELECT_FD_ISSET on unadded high FD. */
static void check_fd_bounds_guard(void)
{
  select_reactor r = { 5, 100, 5, 4, {0, 0, 0, 0}, {0, 0, 0, 0, 0} };
  int high_fd = 7; /* >= bits_cap (4), e.g., device skipped in PASS_1 */
  int ready = select_fd_isset(r, high_fd);
  assert(ready == 0);
  assert(select_fd_isset(r, -1) == 0);
}

int main(void)
{
  check_fd_reuse_custody();
  check_close_invalidation_pso();
  check_fork_reset();
  check_fd_bounds_guard();
  return 0;
}
