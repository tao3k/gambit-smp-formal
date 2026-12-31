/*
 * CBMC PSO Weak-Memory Verification Harness for Gambit SMP Solo-Lease
 * Blocking-FFI Dekker Revoke Gating & Post-FFI Re-Acquisition
 * (lib/_setup/global-state-and-vm.inc: ___vm_revoke_solo_lease_self,
 *  ___vm_try_acquire_solo_lease, ___vm_work_park_wait_if_unchanged;
 *  lib/_setup/ffi-park.inc: ___enter_blocking_ffi, ___leave_blocking_ffi).
 *
 * Positive contracts verified under PSO store buffers:
 *   1. Dekker-gated wakeup in ___vm_revoke_solo_lease_self:
 *      - P0 sets `solo_lease_owner = -1`, executes a full SeqCst barrier, and
 *        only bumps `solo_lease_seq` / wakes sleepers when `solo_lease_revoke_req`
 *        is observed non-zero (eliminating unconditional futex_wake syscalls on
 *        every uncontended read()/write() FFI boundary).
 *      - Waking peer P1 snapshots `seq`, sets `solo_lease_revoke_req = 1`,
 *        executes a full SeqCst barrier, and re-checks `solo_lease_owner >= 0`
 *        before waiting on `solo_lease_seq`.
 *      - Guarantees ZERO lost wakeups: whenever P1 decides to sleep on `seq`,
 *        P0 is guaranteed to observe `solo_lease_revoke_req != 0` and advance
 *        `solo_lease_seq`.
 *   2. Immediate re-acquisition in ___leave_blocking_ffi:
 *      - After leaving blocking FFI (`ffi_park_depth = 0`), P0 attempts
 *        `___vm_try_acquire_solo_lease` (CAS `solo_lease_owner = 0`, full
 *        SeqCst barrier, re-verify `untimed_idle == 1 && revoke_req == 0`).
 *      - Guarantees strict mutual exclusion: P0 NEVER holds `wb_solo_lease == 1`
 *        concurrently with P1 executing post-unpark Scheme code.
 *
 * Negative mutants (all MUST fail under CBMC --mm pso):
 *   - MUTANT_DROP_REVOKE_DEKKER_FENCE   : P0 skips full barrier between
 *                                         `solo_lease_owner = -1` and checking
 *                                         `solo_lease_revoke_req` -> lost wakeup!
 *   - MUTANT_REACQUIRE_WITHOUT_BARRIER  : P0 skips full barrier / re-check in
 *                                         post-FFI solo-lease re-acquire ->
 *                                         concurrent solo-lease + active P1!
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_atomic_begin(void);
extern void __CPROVER_atomic_end(void);
extern void __CPROVER_fence(const char *kind, ...);
extern int nondet_int(void);

static volatile int untimed_idle = 1;
static volatile int solo_lease_owner = 0;      /* P0 starts holding solo lease */
static volatile int solo_lease_revoke_req = 0;
static volatile uint32_t solo_lease_seq = 0;
static volatile int wb_solo_lease_p0 = 1;

static volatile int p0_in_solo_cs = 0;
static volatile int p1_in_scheme = 0;
static volatile int saw_concurrent_scheme = 0;
static volatile int p1_stranded = 0;
static volatile int p0_done = 0;
static volatile int p1_done = 0;

static void *thread_p0_ffi_roundtrip(void *arg) {
    (void)arg;

    /* ___enter_blocking_ffi -> ___vm_revoke_solo_lease_self */
    wb_solo_lease_p0 = 0;
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    if (solo_lease_owner == 0) {
        solo_lease_owner = -1;
#ifndef MUTANT_DROP_REVOKE_DEKKER_FENCE
        __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
        if (solo_lease_revoke_req != 0) {
            solo_lease_revoke_req = 0;
            __CPROVER_atomic_begin();
            solo_lease_seq = solo_lease_seq + 1u;
            __CPROVER_atomic_end();
        }
    }

    /* ___leave_blocking_ffi -> immediate ___vm_try_acquire_solo_lease */
    if (untimed_idle == 1 && solo_lease_revoke_req == 0) {
        int acquired = 0;
        __CPROVER_atomic_begin();
        if (solo_lease_owner == -1) {
            solo_lease_owner = 0;
            acquired = 1;
        }
        __CPROVER_atomic_end();

        if (acquired) {
#ifdef MUTANT_REACQUIRE_WITHOUT_BARRIER
            wb_solo_lease_p0 = 1;
#else
            __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
            if (untimed_idle == 1 && solo_lease_revoke_req == 0) {
                wb_solo_lease_p0 = 1;
            } else {
                solo_lease_owner = -1;
                __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
                if (solo_lease_revoke_req != 0) {
                    solo_lease_revoke_req = 0;
                    __CPROVER_atomic_begin();
                    solo_lease_seq = solo_lease_seq + 1u;
                    __CPROVER_atomic_end();
                }
            }
#endif
        }
    }

    /* If P0 re-acquired wb_solo_lease, enter lockless Scheme section */
    if (wb_solo_lease_p0) {
        p0_in_solo_cs = 1;
        if (p1_in_scheme) {
            saw_concurrent_scheme = 1;
        }
        p0_in_solo_cs = 0;

        /* Final revoke at next poll point so any later waking P1 can exit */
        wb_solo_lease_p0 = 0;
        __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
        if (solo_lease_owner == 0) {
            solo_lease_owner = -1;
#ifndef MUTANT_DROP_REVOKE_DEKKER_FENCE
            __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
            if (solo_lease_revoke_req != 0) {
                solo_lease_revoke_req = 0;
                __CPROVER_atomic_begin();
                solo_lease_seq = solo_lease_seq + 1u;
                __CPROVER_atomic_end();
            }
        }
    }

    __CPROVER_fence("WWfence", "RWfence");
    p0_done = 1;
    return 0;
}

static void *thread_p1_unpark(void *arg) {
    (void)arg;
    /* ___vm_work_park_wait_if_unchanged unpark path */
    __CPROVER_atomic_begin();
    untimed_idle = untimed_idle - 1;
    __CPROVER_atomic_end();
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");

    /* Dekker exit gate check (1 round + futex sleep condition check) */
    if (solo_lease_owner >= 0) {
        uint32_t snap_seq = solo_lease_seq;
        __CPROVER_fence("RRfence", "RWfence");
        solo_lease_revoke_req = 1;
        __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
        if (solo_lease_owner >= 0) {
            /* P1 commits to futex_wait(solo_lease_seq, snap_seq).
             * Wait until P0 finishes; if solo_lease_seq never advanced past
             * snap_seq, P1 suffered a permanent lost wakeup! */
            __CPROVER_assume(p0_done == 1);
            if (solo_lease_seq == snap_seq) {
                p1_stranded = 1;
            }
        }
    }

    /* Post-unpark Scheme execution (only after owner < 0 when not stranded) */
    if (!p1_stranded) {
        __CPROVER_assume(solo_lease_owner < 0);
        __CPROVER_fence("RRfence", "RWfence");
        p1_in_scheme = 1;
        if (p0_in_solo_cs) {
            saw_concurrent_scheme = 1;
        }
        p1_in_scheme = 0;
    }

    __CPROVER_fence("WWfence", "RWfence");
    p1_done = 1;
    return 0;
}

int main(void) {
__CPROVER_ASYNC_1:
    thread_p0_ffi_roundtrip(0);
__CPROVER_ASYNC_2:
    thread_p1_unpark(0);

    __CPROVER_assume(p0_done == 1 && p1_done == 1);

    /* 1. Dekker-gated revoke never loses a futex wakeup for waking P1 */
    assert(p1_stranded == 0);
    /* 2. P0 never executes under wb_solo_lease concurrently with unparked P1 */
    assert(saw_concurrent_scheme == 0);
    return 0;
}
