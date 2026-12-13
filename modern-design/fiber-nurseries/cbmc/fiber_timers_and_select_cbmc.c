/*
 * CBMC PSO Weak-Memory Verification Model:
 *   1. In-Band Carrier Trylock + Background Shard Timer Single-Fire CAS (0->1)
 *   2. Direct Multi-Channel Select 4-State Entry CAS (0->1->2/3) + Prefix Unregister
 *   3. Adaptive Blocking Pool Burst-Broadcast Dekker Wakeup (seq_cst fence)
 *   4. Two-Level VM-Processor Resource Pool (blocking FFI eviction -> green park)
 *
 * Negative Mutants (all 7 must be caught by CBMC with exit code 10):
 *   MUTANT_TIMER_NONATOMIC_FIRE      (non-atomic fire/cancel race)
 *   MUTANT_TIMER_SKIP_TRYLOCK        (carrier mutates heap without trylock)
 *   MUTANT_SELECT_EARLY_WAKE         (waker wakes during REGISTERING state)
 *   MUTANT_SELECT_SKIP_UNREGISTER    (select abort leaks waiter link)
 *   MUTANT_BLOCKPOOL_DROP_FENCE      (blocking pool Dekker lost wakeup)
 *   MUTANT_VMPROC_SKIP_EVICT         (blocking submit skips FFI eviction)
 *   MUTANT_VMPROC_PARK_WITHOUT_CHECK (carrier parks in FFI ignoring pending work)
 */

#include <assert.h>
#include <stdbool.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_assume(bool);

static void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

static int g_timer_state = 0;
static int g_timer_fires = 0;
static int g_timer_cancels = 0;
static int g_heap_lock = 0;
static int g_heap_in_cs = 0;
static int g_t1_done = 0;
static int g_t2_done = 0;
static int g_t3_done = 0;

static void timer_try_fire(void) {
#ifdef MUTANT_TIMER_NONATOMIC_FIRE
  if (g_timer_state == 0) {
    g_timer_state = 1;
    __CPROVER_atomic_begin();
    g_timer_fires = g_timer_fires + 1;
    __CPROVER_atomic_end();
  }
#else
  bool won = false;
  __CPROVER_atomic_begin();
  if (g_timer_state == 0) {
    g_timer_state = 1;
    won = true;
  }
  __CPROVER_atomic_end();
  fence_seq_cst();
  if (won) {
    __CPROVER_atomic_begin();
    g_timer_fires = g_timer_fires + 1;
    __CPROVER_atomic_end();
  }
#endif
}

static void timer_try_cancel(void) {
#ifdef MUTANT_TIMER_NONATOMIC_FIRE
  if (g_timer_state == 0) {
    g_timer_state = 1;
    __CPROVER_atomic_begin();
    g_timer_cancels = g_timer_cancels + 1;
    __CPROVER_atomic_end();
  }
#else
  bool won = false;
  __CPROVER_atomic_begin();
  if (g_timer_state == 0) {
    g_timer_state = 1;
    won = true;
  }
  __CPROVER_atomic_end();
  fence_seq_cst();
  if (won) {
    __CPROVER_atomic_begin();
    g_timer_cancels = g_timer_cancels + 1;
    __CPROVER_atomic_end();
  }
#endif
  fence_seq_cst();
  g_t3_done = 1;
}

static bool try_lock_heap(void) {
  bool ok = false;
  __CPROVER_atomic_begin();
  if (g_heap_lock == 0) {
    g_heap_lock = 1;
    ok = true;
  }
  __CPROVER_atomic_end();
  fence_seq_cst();
  return ok;
}

static void unlock_heap(void) {
  fence_seq_cst();
  __CPROVER_atomic_begin();
  g_heap_lock = 0;
  __CPROVER_atomic_end();
}

static void carrier_inband_poll(void) {
#ifdef MUTANT_TIMER_SKIP_TRYLOCK
  int c;
  __CPROVER_atomic_begin();
  c = g_heap_in_cs;
  g_heap_in_cs = c + 1;
  __CPROVER_atomic_end();
  assert(c == 0);
  timer_try_fire();
  __CPROVER_atomic_begin();
  g_heap_in_cs = g_heap_in_cs - 1;
  __CPROVER_atomic_end();
#else
  if (try_lock_heap()) {
    int c;
    __CPROVER_atomic_begin();
    c = g_heap_in_cs;
    g_heap_in_cs = c + 1;
    __CPROVER_atomic_end();
    assert(c == 0);
    timer_try_fire();
    __CPROVER_atomic_begin();
    g_heap_in_cs = g_heap_in_cs - 1;
    __CPROVER_atomic_end();
    unlock_heap();
  }
#endif
  g_t1_done = 1;
}

static void shard_timer_poll(void) {
  if (try_lock_heap()) {
    int c;
    __CPROVER_atomic_begin();
    c = g_heap_in_cs;
    g_heap_in_cs = c + 1;
    __CPROVER_atomic_end();
    assert(c == 0);
    timer_try_fire();
    __CPROVER_atomic_begin();
    g_heap_in_cs = g_heap_in_cs - 1;
    __CPROVER_atomic_end();
    unlock_heap();
  }
  g_t2_done = 1;
}

static int g_sel_state = 0;
static int g_sel_wakes = 0;
static int g_sel_links = 0;
static int g_sp_done = 0;

static void sel_producer(void) {
  int st = g_sel_state;
  if (st == 0) {
#ifdef MUTANT_SELECT_EARLY_WAKE
    __CPROVER_atomic_begin();
    g_sel_wakes = g_sel_wakes + 1;
    __CPROVER_atomic_end();
#else
    bool woke = false;
    __CPROVER_atomic_begin();
    if (g_sel_state == 0) {
      g_sel_state = 3;
    } else if (g_sel_state == 1) {
      g_sel_state = 2;
      woke = true;
    }
    __CPROVER_atomic_end();
    fence_seq_cst();
    if (woke) {
      __CPROVER_atomic_begin();
      g_sel_wakes = g_sel_wakes + 1;
      __CPROVER_atomic_end();
    }
#endif
  } else if (st == 1) {
    bool woke = false;
    __CPROVER_atomic_begin();
    if (g_sel_state == 1) {
      g_sel_state = 2;
      woke = true;
    }
    __CPROVER_atomic_end();
    fence_seq_cst();
    if (woke) {
      __CPROVER_atomic_begin();
      g_sel_wakes = g_sel_wakes + 1;
      __CPROVER_atomic_end();
    }
  }
  g_sp_done = 1;
}

static int g_bp_q = 0;
static int g_bp_idle = 0;
static int g_bp_submit_saw_idle = 0;
static int g_bp_worker_saw_q = 0;
static int g_bp_done = 0;

static void bp_worker(void) {
  g_bp_idle = 1;
#ifndef MUTANT_BLOCKPOOL_DROP_FENCE
  fence_seq_cst();
#endif
  g_bp_worker_saw_q = g_bp_q;
  fence_seq_cst();
  g_bp_done = 1;
}

static int g_vm_bp_pending = 0;
static int g_vm_ffi_waiters = 0;
static int g_vm_evict_seq = 0;
static int g_vm_carrier_in_ffi = 0;
static int g_vm_carrier_in_green = 0;
static int g_vm_car_done = 0;

static void vm_idle_carrier(void) {
#ifdef MUTANT_VMPROC_PARK_WITHOUT_CHECK
  g_vm_ffi_waiters = 1;
  fence_seq_cst();
  g_vm_carrier_in_ffi = 1;
#else
  if (g_vm_bp_pending > 0) {
    g_vm_carrier_in_green = 1;
  } else {
    g_vm_ffi_waiters = 1;
    fence_seq_cst();
    if (g_vm_bp_pending > 0) {
      g_vm_ffi_waiters = 0;
      g_vm_carrier_in_green = 1;
    } else {
      g_vm_carrier_in_ffi = 1;
    }
  }
#endif
  fence_seq_cst();
  g_vm_car_done = 1;
}

int main(void) {
__CPROVER_ASYNC_1:
  carrier_inband_poll();
__CPROVER_ASYNC_1B:
  timer_try_cancel();
  shard_timer_poll();
  __CPROVER_assume(g_t1_done == 1 && g_t2_done == 1 && g_t3_done == 1);
  assert(g_timer_fires + g_timer_cancels <= 1);
  assert(g_heap_in_cs == 0);

  g_sel_links = 2;
__CPROVER_ASYNC_2:
  sel_producer();
  bool parked = false;
  __CPROVER_atomic_begin();
  if (g_sel_state == 0) {
    g_sel_state = 1;
    parked = true;
  }
  __CPROVER_atomic_end();
  fence_seq_cst();
  __CPROVER_assume(g_sp_done == 1);
  if (!parked) {
    assert(g_sel_wakes == 0);
#ifndef MUTANT_SELECT_SKIP_UNREGISTER
    g_sel_links = 0;
#endif
  } else {
    assert(g_sel_wakes <= 1);
    assert(g_sel_wakes == 0 || g_sel_state == 2);
    g_sel_links = 0;
  }
  assert(g_sel_links == 0);

__CPROVER_ASYNC_3:
  bp_worker();
  g_bp_q = 1;
#ifndef MUTANT_BLOCKPOOL_DROP_FENCE
  fence_seq_cst();
#endif
  g_bp_submit_saw_idle = g_bp_idle;
  __CPROVER_assume(g_bp_done == 1);
  assert(g_bp_submit_saw_idle == 1 || g_bp_worker_saw_q == 1);

__CPROVER_ASYNC_4:
  vm_idle_carrier();
  g_vm_bp_pending = 1;
  fence_seq_cst();
#ifndef MUTANT_VMPROC_SKIP_EVICT
  if (g_vm_ffi_waiters > 0) {
    g_vm_evict_seq = 1;
  }
#endif
  __CPROVER_assume(g_vm_car_done == 1);
  assert(g_vm_carrier_in_green == 1 || g_vm_evict_seq == 1);
  return 0;
}
