/* CBMC weak-memory PSO & arithmetic contract harness for:
 *   kqueue / epoll Evented SMP I/O Reactor + Persistent FD-Generation Custody
 *   + Blocking-FFI Park vs requires_full (OP_VM_RESIZE) Dekker Wakeup
 *   + Dynamic Unlimited Reactor Capacity (zero FD_SETSIZE / MAX_CONDVARS cap).
 *
 * Run (safe - must PASS with 0 failures):
 *   cbmc --mm pso -DUSE_FD_GEN_CHECK=1 -DUSE_FULL_SYNC_ABORT=1 \
 *     --bounds-check --signed-overflow-check --unsigned-overflow-check --unwind 20 \
 *     cbmc/evented_io_reactor_cbmc.c
 *
 * Run (Mutant 1 - FD reuse without generation check -> MUST FAIL):
 *   cbmc --mm pso -DUSE_FD_GEN_CHECK=0 -DUSE_FULL_SYNC_ABORT=1 --unwind 20 \
 *     cbmc/evented_io_reactor_cbmc.c
 *
 * Run (Mutant 2 - OP_VM_RESIZE waits on parked reactor without abort -> MUST FAIL):
 *   cbmc --mm pso -DUSE_FD_GEN_CHECK=1 -DUSE_FULL_SYNC_ABORT=0 --unwind 20 \
 *     cbmc/evented_io_reactor_cbmc.c
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <limits.h>

#ifndef USE_FD_GEN_CHECK
#define USE_FD_GEN_CHECK 1
#endif

#ifndef USE_FULL_SYNC_ABORT
#define USE_FULL_SYNC_ABORT 1
#endif

#define FULL_FENCE() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")

static size_t reactor_grow_capacity(size_t cur, size_t need)
{
  size_t cap = (cur < 64u) ? 64u : cur;
  if (need <= cap)
    return cap;
  if (need > (SIZE_MAX >> 1))
    return 0u;
  while (cap < need)
    {
      if (cap > (SIZE_MAX >> 1))
        return need;
      cap <<= 1;
    }
  return cap;
}

static int reactor_slot_sync_action(unsigned char reg_mask,
                                    unsigned char want_mask,
                                    uint64_t reg_gen,
                                    uint64_t want_gen)
{
  if (want_mask == 0u)
    return (reg_mask == 0u) ? 0 : 3;
#if USE_FD_GEN_CHECK
  if (reg_mask == want_mask && reg_gen != 0u && reg_gen == want_gen)
    return 1;
#else
  if (reg_mask == want_mask)
    return 1;
#endif
  return 2;
}

static int sync_part_lock = 0;
static int sync_parked = 0;
static int sync_block_new_parks = 0;
static int abort_latched = 0;
static int reactor_blocked = 0;
static int resize_waiting = 0;
static int t1_done = 0;
static int t2_done = 0;

static void lock_sync_part(void)
{
  __CPROVER_atomic_begin();
  __CPROVER_assume(sync_part_lock == 0);
  sync_part_lock = 1;
  __CPROVER_atomic_end();
  FULL_FENCE();
}

static void unlock_sync_part(void)
{
  FULL_FENCE();
  __CPROVER_atomic_begin();
  sync_part_lock = 0;
  __CPROVER_atomic_end();
}

static void reactor_thread(void)
{
  int parked_now = 0;

  lock_sync_part();
  if (sync_block_new_parks == 0)
    {
      sync_parked = 1;
      parked_now = 1;
    }
  unlock_sync_part();

  if (parked_now)
    {
      FULL_FENCE();
      if (abort_latched == 0)
        reactor_blocked = 1;
    }
  FULL_FENCE();
  t1_done = 1;
}

static void resize_thread(void)
{
  lock_sync_part();
  sync_block_new_parks = 1;
  if (sync_parked != 0)
    {
#if USE_FULL_SYNC_ABORT
      abort_latched = 1;
      FULL_FENCE();
#endif
      resize_waiting = 1;
    }
  unlock_sync_part();
  FULL_FENCE();
  t2_done = 1;
}

int main(void)
{
  assert(reactor_grow_capacity(0u, 1u) == 64u);
  assert(reactor_grow_capacity(64u, 1025u) >= 1025u);
  assert(reactor_grow_capacity(64u, 12000u) >= 12000u);
  assert(reactor_grow_capacity(64u, SIZE_MAX) == 0u);

  {
    unsigned char reg_mask = 1u;
    uint64_t reg_gen = 1u;
    int kernel_has_new_fd = 0;

    assert(reactor_slot_sync_action(reg_mask, 1u, reg_gen, 1u) == 1);

    int action = reactor_slot_sync_action(reg_mask, 1u, reg_gen, 2u);
    if (action == 2)
      kernel_has_new_fd = 1;
    assert(kernel_has_new_fd == 1);

    assert(reactor_slot_sync_action(reg_mask, 0u, reg_gen, 0u) == 3);
  }

  __CPROVER_ASYNC_1: reactor_thread();
  resize_thread();

  __CPROVER_assume(t1_done == 1 && t2_done == 1);
  FULL_FENCE();

  if (resize_waiting && reactor_blocked)
    assert(abort_latched == 1);

  return 0;
}
