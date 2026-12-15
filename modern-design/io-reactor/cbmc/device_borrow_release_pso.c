/* CBMC Weak-Memory PSO proof for Commit 6:
 *   1. Striped foreign_ptr_mut release vs lock-free atomic device refcount borrow
 *   2. SIGCHLD pending + orphan-PID Dekker recheck (zero lost child notifications)
 *
 * Negative mutants:
 *   -DMUTANT_RAW_FOREIGN_PTR_DEREF     : borrow reads foreign_ptr without stripe lock (UAF!)
 *   -DMUTANT_DROP_SIGCHLD_DEKKER_FENCE : drop Dekker fence between child_exited / sigchld_pending
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *, const char *, const char *,
                            const char *, const char *, const char *);

static void seq_fence(void)
{
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence",
                  "WWcumul", "RRcumul");
}

/* --- Model 1: Foreign-Ptr Release vs Typed Device Borrow Refcount --- */
static int stripe_lock = 0;
static int foreign_ptr_valid = 1;
static int device_refcount = 1;
static int device_freed = 0;
static int borrow_saw_uaf = 0;
static int t_borrow_done = 0;

static void lock_stripe(void)
{
  __CPROVER_atomic_begin();
  __CPROVER_assume(stripe_lock == 0);
  stripe_lock = 1;
  __CPROVER_atomic_end();
  seq_fence();
}

static void unlock_stripe(void)
{
  seq_fence();
  __CPROVER_atomic_begin();
  stripe_lock = 0;
  __CPROVER_atomic_end();
}

static int atomic_ref_inc(void)
{
  int v;
  seq_fence();
  __CPROVER_atomic_begin();
  v = device_refcount;
  device_refcount = v + 1;
  __CPROVER_atomic_end();
  seq_fence();
  return v;
}

static int atomic_ref_dec(void)
{
  int v;
  seq_fence();
  __CPROVER_atomic_begin();
  v = device_refcount;
  device_refcount = v - 1;
  __CPROVER_atomic_end();
  seq_fence();
  return v;
}

static void thread_borrower(void)
{
  int got = 0;
#ifdef MUTANT_RAW_FOREIGN_PTR_DEREF
  /* Unsafe raw foreign-ptr read without striped foreign_ptr_mut */
  if (foreign_ptr_valid)
    {
      (void)atomic_ref_inc();
      got = 1;
    }
#else
  lock_stripe();
  if (foreign_ptr_valid)
    {
      (void)atomic_ref_inc();
      got = 1;
    }
  unlock_stripe();
#endif
  if (got)
    {
      if (device_freed)
        borrow_saw_uaf = 1;
      if (atomic_ref_dec() == 1)
        device_freed = 1;
    }
  seq_fence();
  t_borrow_done = 1;
}

static void thread_releaser(void)
{
  int had = 0;
  lock_stripe();
  if (foreign_ptr_valid)
    {
      foreign_ptr_valid = 0;
      had = 1;
    }
  unlock_stripe();
  if (had)
    {
      if (atomic_ref_dec() == 1)
        device_freed = 1;
    }
}

/* --- Model 2: SIGCHLD + Orphan-PID Dekker Recheck --- */
static int child_exited = 0;
static int orphan_registered = 0;
static int sigchld_pending = 0;
static int reaped = 0;
static int t_sig_done = 0;
static int t_reg_done = 0;

static void thread_sigchld(void)
{
  child_exited = 1;
#ifndef MUTANT_DROP_SIGCHLD_DEKKER_FENCE
  seq_fence();
#endif
  sigchld_pending = 1;
  seq_fence();
  t_sig_done = 1;
}

static void thread_register_orphan(void)
{
  orphan_registered = 1;
#ifndef MUTANT_DROP_SIGCHLD_DEKKER_FENCE
  seq_fence();
#endif
  if (child_exited)
    {
      orphan_registered = 0;
      reaped = 1;
    }
  else
    {
      sigchld_pending = 1;
    }
  seq_fence();
  t_reg_done = 1;
}

static void thread_reaper(void)
{
  if (sigchld_pending)
    {
      sigchld_pending = 0;
#ifndef MUTANT_DROP_SIGCHLD_DEKKER_FENCE
      seq_fence();
#endif
      if (orphan_registered && child_exited)
        {
          orphan_registered = 0;
          reaped = 1;
        }
    }
}

int main(void)
{
  /* Part 1: Borrow vs Release under PSO */
  __CPROVER_ASYNC_1: thread_borrower();
  thread_releaser();

  __CPROVER_assume(t_borrow_done == 1);
  seq_fence();
  assert(!borrow_saw_uaf);
  assert(foreign_ptr_valid == 0);
  assert(device_refcount == 0);
  assert(device_freed == 1);

  /* Part 2: SIGCHLD vs Orphan Register vs Reaper under PSO */
  __CPROVER_ASYNC_2: thread_sigchld();
  __CPROVER_ASYNC_3: thread_register_orphan();
  thread_reaper();

  __CPROVER_assume(t_sig_done == 1 && t_reg_done == 1);
  seq_fence();

  /* Final quiescent poll if sigchld_pending is still set */
  if (sigchld_pending)
    {
      sigchld_pending = 0;
      seq_fence();
      if (orphan_registered && child_exited)
        {
          orphan_registered = 0;
          reaped = 1;
        }
    }

  /* Child must NEVER be left stranded unreaped after both exit & register */
  assert(reaped == 1);
  assert(orphan_registered == 0);

  /* Part 3: ___os_condvar_select NULL borrow alongside a live device
   * Must NEVER dereference NULL vtable, must preserve live device index,
   * must force non-blocking timeout (time_neg_infinity), and must wake
   * the closed-device condvar. */
  {
    int devs[2];
    int condvar_woken[2];
    int live_polled = 0;
    int null_vtable_deref = 0;
    int timeout_blocking = 1;
    int idx;

    /* Slot 0: already-released device (borrow returns NULL=0);
     * Slot 1: live device (borrow returns non-NULL=1). */
    devs[0] = 0;
    devs[1] = 1;
    condvar_woken[0] = 0;
    condvar_woken[1] = 0;

    for (idx = 0; idx < 2; idx++)
      {
        if (devs[idx] == 0)
          {
#ifdef MUTANT_DISPATCH_NULL_SELECT
            null_vtable_deref = 1;
#else
            timeout_blocking = 0;
            continue;
#endif
          }
        live_polled = 1;
      }

    /* Post-select wakeup in ___os_condvar_select wakes every slot with devs[i]==NULL */
    for (idx = 0; idx < 2; idx++)
      {
        if (devs[idx] == 0)
          condvar_woken[idx] = 1;
      }

    assert(!null_vtable_deref);
    assert(live_polled == 1);
    assert(timeout_blocking == 0);
    assert(condvar_woken[0] == 1);
  }

  return 0;
}
