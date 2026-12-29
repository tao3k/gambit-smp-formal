/*
 * CBMC Weak-Memory PSO Model:
 *   1. Lock-Free Dekker Futex Tree Sync Barrier (lib/_setup/interrupts-and-sync.inc)
 *   2. GCHT Inline RW-Lock & Cursor Pin CAS (lib/_mem/hash-tables.inc.c & wills-and-weak-tables.inc)
 *
 * Negative Mutants (must FAIL CBMC --mm pso):
 *   -DMUTANT_DROP_DEKKER_FENCE : Omit SeqCst fence between sync_id store and
 *                                waiter check (allows PSO lost wakeup).
 *   -DMUTANT_SKIP_WAITER_COUNT : Omit waiter counter increment before recheck
 *                                (allows lost wakeup).
 *   -DMUTANT_PLAIN_GCHT_CLEAR  : Clear KEY_MOVED|REHASHING with plain write
 *                                instead of CAS (loses concurrent cursor unpin).
 */

#include <assert.h>
#include <stdint.h>

#ifdef __CPROVER__
extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_assume(int);
#define FENCE_FULL() __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence")
#define FENCE_REL()  __CPROVER_fence("WWfence", "RWfence")
#define FENCE_ACQ()  __CPROVER_fence("RRfence", "RWfence")
#else
#define FENCE_FULL() ((void)0)
#define FENCE_REL()  ((void)0)
#define FENCE_ACQ()  ((void)0)
#define __CPROVER_assume(x) ((void)(x))
#endif

#define SYNC_WAITING (-1)

/* =========================================================================
 * Protocol 1: Lock-Free Dekker Futex Tree Messaging (SYNC_SEND_MSG / SYNC_GET_MSG)
 * ========================================================================= */
static volatile int g_sync_op = 0;
static volatile int g_sync_id = SYNC_WAITING;
static volatile uint32_t g_sync_futex_seq = 0u;
static volatile uint32_t g_sync_futex_waiters = 0u;

static volatile int g_sender_done = 0;
static volatile int g_sender_woke = 0;
static volatile int g_recv_slept = 0;
static volatile int g_recv_saw_msg = 0;
static volatile int g_recv_saw_op = 0;

static void sender_thread(void)
{
  /* 1. Publish payload then message slot */
  g_sync_op = 42;
  FENCE_REL();
  g_sync_id = 7;

#ifndef MUTANT_DROP_DEKKER_FENCE
  FENCE_FULL();
#endif

  /* 2. Check waiters and wake if non-zero */
  uint32_t waiters = g_sync_futex_waiters;
  FENCE_ACQ();
  if (waiters != 0u)
    {
#ifdef __CPROVER__
      __CPROVER_atomic_begin();
      g_sync_futex_seq = g_sync_futex_seq + 1u;
      g_sender_woke = 1;
      __CPROVER_atomic_end();
#else
      g_sync_futex_seq++;
      g_sender_woke = 1;
#endif
    }

  FENCE_REL();
  g_sender_done = 1;
}

static void receiver_thread(void)
{
  /* Enter slow futex sleep path after spin timeout */
  uint32_t seq = g_sync_futex_seq;
  FENCE_ACQ();

#ifndef MUTANT_SKIP_WAITER_COUNT
#ifdef __CPROVER__
  __CPROVER_atomic_begin();
  g_sync_futex_waiters = g_sync_futex_waiters + 1u;
  __CPROVER_atomic_end();
#else
  g_sync_futex_waiters++;
#endif
  FENCE_FULL();
#endif

  int id = g_sync_id;
  FENCE_ACQ();

  if (id == SYNC_WAITING)
    {
      /* Kernel futex_wait(seq_p, seq): blocks iff *seq_p == seq */
      int entered_sleep = 0;
#ifdef __CPROVER__
      __CPROVER_atomic_begin();
      if (g_sync_futex_seq == seq)
        entered_sleep = 1;
      __CPROVER_atomic_end();
#else
      if (g_sync_futex_seq == seq)
        entered_sleep = 1;
#endif
      if (entered_sleep)
        g_recv_slept = 1;
    }
  else
    {
      g_recv_saw_msg = id;
      g_recv_saw_op = g_sync_op;
    }

#ifndef MUTANT_SKIP_WAITER_COUNT
  /* Only decrement waiters if receiver did not block, or after wakeup */
  if (!g_recv_slept)
    {
#ifdef __CPROVER__
      __CPROVER_atomic_begin();
      g_sync_futex_waiters = g_sync_futex_waiters - 1u;
      __CPROVER_atomic_end();
#else
      g_sync_futex_waiters--;
#endif
    }
#endif
}

/* =========================================================================
 * Protocol 2: GCHT Inline Flags CAS Preservation (KEY_MOVED|REHASHING vs Cursor)
 * ========================================================================= */
#define FLAG_KEY_MOVED 4u
#define FLAG_REHASHING 256u
#define CURSOR_UNIT    512u

static volatile uint32_t g_gcht_flags = FLAG_KEY_MOVED | FLAG_REHASHING | CURSOR_UNIT;
static volatile int g_rehash_done = 0;

static void rehash_clear_thread(void)
{
#ifndef MUTANT_PLAIN_GCHT_CLEAR
  uint32_t old_f = g_gcht_flags;
  uint32_t new_f = old_f & ~(FLAG_KEY_MOVED | FLAG_REHASHING);
  int ok = 0;
  for (int tries = 0; tries < 3 && !ok; tries++)
    {
#ifdef __CPROVER__
      __CPROVER_atomic_begin();
      if (g_gcht_flags == old_f)
        {
          g_gcht_flags = new_f;
          ok = 1;
        }
      else
        {
          old_f = g_gcht_flags;
          new_f = old_f & ~(FLAG_KEY_MOVED | FLAG_REHASHING);
        }
      __CPROVER_atomic_end();
#else
      g_gcht_flags = new_f;
      ok = 1;
#endif
    }
  __CPROVER_assume(ok == 1);
#else
  /* Mutant: plain read-modify-write loses concurrent cursor unpin */
  uint32_t old_f = g_gcht_flags;
  g_gcht_flags = old_f & ~(FLAG_KEY_MOVED | FLAG_REHASHING);
#endif
  FENCE_REL();
  g_rehash_done = 1;
}

static void cursor_unpin_thread(void)
{
#ifdef __CPROVER__
  __CPROVER_atomic_begin();
  g_gcht_flags = g_gcht_flags - CURSOR_UNIT;
  __CPROVER_atomic_end();
#else
  g_gcht_flags -= CURSOR_UNIT;
#endif
}

int main(void)
{
__CPROVER_ASYNC_1:
  sender_thread();
  receiver_thread();

  __CPROVER_assume(g_sender_done == 1);
  FENCE_ACQ();

  /* Safety 1: If receiver observed message, payload must be fully visible. */
  if (g_recv_saw_msg != 0)
    {
      assert(g_recv_saw_msg == 7);
      assert(g_recv_saw_op == 42);
    }

  /* Safety 2: Dekker lost-wakeup impossibility — if receiver entered futex sleep
   * before seq advanced, sender MUST have observed waiters != 0 and woken it. */
  assert(!(g_recv_slept == 1 && g_sender_woke == 0));

__CPROVER_ASYNC_2:
  rehash_clear_thread();
  cursor_unpin_thread();

  __CPROVER_assume(g_rehash_done == 1);
  FENCE_ACQ();

  /* Safety 3: After rehash clears KEY_MOVED|REHASHING and cursor unpins,
   * neither stale flag bits nor leaked cursor count may remain. */
  assert(g_gcht_flags == 0u);

  return 0;
}
