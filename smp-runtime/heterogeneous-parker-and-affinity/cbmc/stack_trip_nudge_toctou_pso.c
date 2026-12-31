/*
 * CBMC PSO Weak-Memory Verification Harness for Gambit SMP Remote `stack_trip`
 * Nudge vs `stack_msection` Relocation TOCTOU
 * (include/_gambit/module_generation.h.in, include/_gambit/activity_log.h.in,
 *  lib/_setup/global-state-and-vm.inc, lib/_mem/concurrent-satb-handshake.inc.c).
 *
 * Root-Cause Bug Modeled:
 *   Remote threads (solo-lease parker nudge, solo-lease revoke nudge, SATB
 *   major-GC handshake sibling trip, and async interrupt delivery) previously
 *   armed a target processor's poll trap with:
 *     ss = load_acquire(&target->stack_start);
 *     store_release(&target->stack_trip, ss);
 *   If the target processor concurrently overflowed its current stack msection
 *   S_old (`[0x1000, 0x1400)`) and relocated to a higher-address stack msection
 *   S_new (`[0x2000, 0x2400)`), a delayed remote store of `S_old.stack_start`
 *   (`0x1400`) overwrote `target->stack_trip` AFTER `target` installed
 *   `S_new.stack_limit` (`0x2100`). Because `0x1400 < 0x2100`, the downward
 *   stack-limit check `fp < stack_trip` silently became FALSE across the entire
 *   S_new stack msection, allowing `fp` to underflow past `S_new.base` and
 *   corrupt `struct ___msect` metadata and adjacent heap msections.
 *
 * Positive contract (Hardened Fix):
 *   - Every `stack_trip`-ON site writes the address-independent sentinel
 *     `STACK_TRIP_MAX = ~0ULL` (`___STACK_TRIP_MAX`) with release semantics
 *     after publishing its request flag (`nudge_req = 1`).
 *   - `stack_trip` is NEVER dereferenced, only compared (`fp < stack_trip`).
 *   - Therefore, regardless of when a remote nudge interleaves with target
 *     stack relocation from S_old to S_new:
 *     1. `stack_trip >= active_stack_limit` ALWAYS holds after relocation, so
 *        stack underflow below `S_new.limit` is impossible.
 *     2. Whenever the target's poll check observes `STACK_TRIP_MAX` and takes
 *        the cold acquire load (`___PTR_LOAD_ACQUIRE(&ps->stack_trip)`), it is
 *        guaranteed under PSO to observe `nudge_req == 1`.
 *
 * Negative mutants (all MUST fail under CBMC --mm pso):
 *   - MUTANT_STALE_STACK_START_TRIP : remote nudge loads `stack_start` and
 *                                     writes it into `stack_trip` -> stale
 *                                     `S_old.stack_start < S_new.stack_limit`
 *                                     disarms stack-overflow guard!
 *   - MUTANT_DROP_NUDGE_RELEASE_FENCE: remote nudge stores `STACK_TRIP_MAX`
 *                                     without release fence after `nudge_req=1`
 *                                     -> under PSO, target trips on sentinel
 *                                     while observing stale `nudge_req == 0`!
 */

#include <assert.h>
#include <stdint.h>

extern void __CPROVER_fence(const char *kind, ...);

#define S_OLD_BASE   ((uint64_t)0x1000ULL)
#define S_OLD_LIMIT  ((uint64_t)0x1100ULL)
#define S_OLD_START  ((uint64_t)0x1400ULL)

#define S_NEW_BASE   ((uint64_t)0x2000ULL)
#define S_NEW_LIMIT  ((uint64_t)0x2100ULL)
#define S_NEW_START  ((uint64_t)0x2400ULL)

#define STACK_TRIP_MAX (~((uint64_t)0ULL))

static volatile uint64_t ps_stack_start = S_OLD_START;
static volatile uint64_t ps_stack_limit = S_OLD_LIMIT;
static volatile uint64_t ps_stack_trip  = S_OLD_LIMIT;
static volatile int nudge_req = 0;

static volatile int target_done = 0;
static volatile int remote_done = 0;
static volatile int missed_nudge_req = 0;
static volatile int stack_guard_disarmed = 0;

/* Target processor P0: relocates from S_old to higher-address S_new in
 * ___stack_limit(), installs S_new.stack_start/stack_limit/stack_trip, then
 * executes frames down toward S_new.limit and checks `fp < stack_trip`. */
static void *thread_target_p0(void *arg) {
    (void)arg;

    /* Relocate stack msection from S_old to S_new */
    ps_stack_start = S_NEW_START;
    ps_stack_limit = S_NEW_LIMIT;
    __CPROVER_fence("WWfence", "RWfence");
    /* ___STACK_TRIP_OFF(): release store of S_NEW_LIMIT */
    ps_stack_trip = S_NEW_LIMIT;
    __CPROVER_fence("WWfence", "RWfence");

    /* Hot poll check at S_new.limit - 8 (must trip if at/below stack_limit!) */
    {
        uint64_t fp = S_NEW_LIMIT - 8ULL;
        uint64_t trip = ps_stack_trip;
        if (!(fp < trip)) {
            /* Stack overflow guard was silently disarmed by stale stack_trip! */
            stack_guard_disarmed = 1;
        }
        /* Cold poll handler: acquire fence on stack_trip before reading nudge_req */
        if (trip == STACK_TRIP_MAX) {
            __CPROVER_fence("RRfence", "RWfence");
            if (nudge_req == 0) {
                missed_nudge_req = 1;
            }
        }
    }

    __CPROVER_fence("WWfence", "RWfence");
    target_done = 1;
    return 0;
}

/* Remote processor P1: publishes nudge_req and trips P0->stack_trip. */
static void *thread_remote_nudge_p1(void *arg) {
    (void)arg;
#ifdef MUTANT_STALE_STACK_START_TRIP
    uint64_t ss = ps_stack_start;
    nudge_req = 1;
    __CPROVER_fence("WWfence", "RWfence");
    if (ss != 0ULL) {
        ps_stack_trip = ss;
    }
#else
    nudge_req = 1;
#ifndef MUTANT_DROP_NUDGE_RELEASE_FENCE
    __CPROVER_fence("WWfence", "RWfence");
#endif
    ps_stack_trip = STACK_TRIP_MAX;
#endif
    __CPROVER_fence("WWfence", "RWfence");
    remote_done = 1;
    return 0;
}

int main(void) {
__CPROVER_ASYNC_1:
    thread_target_p0(0);
__CPROVER_ASYNC_2:
    thread_remote_nudge_p1(0);

    __CPROVER_assume(target_done == 1 && remote_done == 1);

    /* 1. Stack-limit guard on S_new is NEVER disarmed by a remote nudge */
    assert(stack_guard_disarmed == 0);
    assert(ps_stack_trip >= ps_stack_limit);
    /* 2. Observing STACK_TRIP_MAX in the poll handler guarantees nudge_req == 1 */
    assert(missed_nudge_req == 0);
    return 0;
}
