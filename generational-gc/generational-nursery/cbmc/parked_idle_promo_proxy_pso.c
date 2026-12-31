/*
 * CBMC PSO Weak-Memory Verification Harness for Gambit SMP Coordinator-Proxied
 * Parked Idle Processor Root Marking & Zero-Waste Lazy Idle Promo Sections
 * (lib/_mem/collection-round.inc.c, lib/_mem/generational-minor.inc.c,
 *  lib/_mem/heap-sections.inc.c, lib/_mem/generational-minor-finalize.inc.c).
 *
 * Root-Cause Bug Modeled:
 *   When an SMP VM runs with `np > 1` processors (e.g. `p6`) under bounded
 *   `max_heap` (e.g. `h20M`) and `np - 1` cores are parked idle, `lazy_idle_promo`
 *   leaves parked idle processors with `alloc_heap_ptr_ == 0` so they do not
 *   reserve empty 1 MiB promotion msections. However, coordinator root-proxying
 *   (`garbage_collect_mark_strong_phase` / `garbage_collect_mark_weak_phase`)
 *   previously invoked `mark_processor_scmobj(pps)` / `mark_rc(pps)` / etc. with
 *   the parked processor `pps` as the allocating/marking processor. Whenever any
 *   parked processor root referenced a movable nursery object, `mark_array` hit
 *   `pps->alloc_heap_ptr == 0` and forced `next_promo_heap_msection(pps)` to
 *   allocate a 1 MiB promotion msection for EVERY parked idle core, triggering
 *   `fatal_heap_overflow` under tight `max_heap` and wasting `(np - 1)` MiB RSS.
 *
 * Positive contract (Hardened Fix):
 *   - Every parked processor (`!active[k]`) skips initial promotion msection
 *     assignment in both Minor GC and Full Generational GC, explicitly clearing
 *     `heap_msection = NULL` and `alloc_heap_ptr = 0`.
 *   - Coordinator `P0` marks all roots of every parked processor `pps` using
 *     `P0` as the promotion/marking processor (`mark_*_from(coord, pps)`).
 *   - All live nursery objects reachable from parked processors are forwarded
 *     into `P0`'s promotion msection and pushed onto `P0`'s scan queues.
 *   - Parked processors allocate ZERO promotion msections (`promo_secs_used <= active_procs`),
 *     preserving bounded-heap capacity (`total_secs <= max_heap_secs`) with zero
 *     dangling root pointers and zero stale `heap_msection` pointers at seal time.
 *
 * Negative mutants (all MUST fail under CBMC --mm pso):
 *   - MUTANT_MARK_WITH_IDLE_PSTATE   : coordinator marks `pps` roots using `pps`
 *                                      as the allocating processor -> allocates
 *                                      extra promo msections per idle core and
 *                                      exceeds `max_heap_secs`!
 *   - MUTANT_SKIP_PARKED_ROOT_MARK   : coordinator skips parked processor roots ->
 *                                      dangling unforwarded nursery root!
 *   - MUTANT_STALE_IDLE_HEAP_MSECTION: lazy_idle_promo clears `alloc_heap_ptr`
 *                                      but leaves stale `heap_msection != NULL` ->
 *                                      corrupts old nursery msection at seal!
 */

#include <assert.h>
#include <stdint.h>

#define NP 4
#define MAX_HEAP_SECS 6   /* 4 stacks + 1 active promo + 1 reserve (tight cap!) */

typedef struct {
    int id;
    int active;
    int heap_msection_id;    /* 0 == NULL, >0 == valid msection id */
    int alloc_heap_ptr;      /* 0 == no promo section, >0 == words used */
    int root_obj_gen;        /* 0 == young fromspace (needs forward), 1 == promoted */
    int root_forwarded;      /* 1 == root updated to mature copy */
} ProcState;

static ProcState procs[NP];
static int total_secs_allocated = 0;
static int promo_secs_allocated = 0;
static int stale_seal_corruption = 0;
static int heap_overflow = 0;

static int alloc_promo_section_for(ProcState *alloc_ps) {
    if (total_secs_allocated >= MAX_HEAP_SECS) {
        heap_overflow = 1;
        return 0;
    }
    total_secs_allocated++;
    promo_secs_allocated++;
    alloc_ps->heap_msection_id = total_secs_allocated;
    alloc_ps->alloc_heap_ptr = 1;
    return 1;
}

static void mark_root_from(ProcState *alloc_ps, ProcState *src_ps) {
    if (src_ps->root_obj_gen == 0 && !src_ps->root_forwarded) {
        if (alloc_ps->alloc_heap_ptr == 0) {
            if (!alloc_promo_section_for(alloc_ps)) {
                return;
            }
        }
        alloc_ps->alloc_heap_ptr += 4;
        src_ps->root_obj_gen = 1;
        src_ps->root_forwarded = 1;
    }
}

int main(void) {
    int i;

    /* Initial state: P0 active coordinator; P1..P3 parked idle cores with
     * pre-GC nursery heap_msection_id = 100 + i and live young roots. */
    total_secs_allocated = NP; /* 1 stack msection per processor */
    promo_secs_allocated = 0;

    for (i = 0; i < NP; i++) {
        procs[i].id = i;
        procs[i].active = (i == 0) ? 1 : 0;
        procs[i].heap_msection_id = 100 + i; /* pre-GC old nursery msection */
        procs[i].alloc_heap_ptr = 0;
        procs[i].root_obj_gen = 0;           /* live movable nursery root */
        procs[i].root_forwarded = 0;
    }

    /* Phase 1: Assign initial promotion msections (lazy_idle_promo for !active) */
    for (i = 0; i < NP; i++) {
        if (!procs[i].active) {
#ifndef MUTANT_STALE_IDLE_HEAP_MSECTION
            procs[i].heap_msection_id = 0;
#endif
            procs[i].alloc_heap_ptr = 0;
        } else {
            alloc_promo_section_for(&procs[i]);
        }
    }

    /* Phase 2: Coordinator P0 marks own roots + proxies parked P1..P3 roots */
    mark_root_from(&procs[0], &procs[0]);

#ifndef MUTANT_SKIP_PARKED_ROOT_MARK
    for (i = 1; i < NP; i++) {
        if (!procs[i].active) {
#ifdef MUTANT_MARK_WITH_IDLE_PSTATE
            mark_root_from(&procs[i], &procs[i]);
#else
            mark_root_from(&procs[0], &procs[i]);
#endif
        }
    }
#endif

    /* Phase 3: Seal promotion sections (gc_seal_and_promote_sections_vmstate) */
    for (i = 0; i < NP; i++) {
        if (procs[i].heap_msection_id >= 100) {
            /* Stale pre-GC nursery msection would be treated as a promo section! */
            stale_seal_corruption = 1;
        }
    }

    /* 1. Zero heap overflow under tight max_heap with parked idle cores */
    assert(heap_overflow == 0);
    /* 2. Zero extra promo msections allocated for parked idle cores */
    assert(promo_secs_allocated == 1);
    assert(total_secs_allocated <= MAX_HEAP_SECS);
    /* 3. Zero stale pre-GC heap_msection pointers survive into seal phase */
    assert(stale_seal_corruption == 0);
    /* 4. Every processor root (active and parked) is properly forwarded */
    for (i = 0; i < NP; i++) {
        assert(procs[i].root_forwarded == 1);
        assert(procs[i].root_obj_gen == 1);
    }
    return 0;
}
