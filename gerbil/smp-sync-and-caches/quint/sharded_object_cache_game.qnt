// -*- mode: quint; -*-
// Adversarial Red-Team Game for Gerbil v0.19.1 Per-Processor Sharded ObjectCache / BufferCache.
// Models 2 VPs (2 shards, cap=2 each, max_size=4), 4 unique object IDs, cross-VP thread
// migration, local fast path, neighbor steal-on-miss, neighbor spill-on-full, flush, and
// 2 red-team attacks (unsynchronized double-handout and un-cleared slot GC retention).

module sharded_object_cache_game {
  pure val CAP: int = 2
  pure val OBJS: Set[int] = Set(1, 2, 3, 4)

  var s0: Set[int]         // pooled objects in shard 0
  var s1: Set[int]         // pooled objects in shard 1
  var in_use: Set[int]     // checked-out objects currently owned by threads
  var stale_roots: Set[int]// GC retention fault register (non-empty => leak)
  var fault_double_handout: bool
  var fault_over_cap: bool

  action init = all {
    s0' = Set(),
    s1' = Set(),
    in_use' = OBJS,
    stale_roots' = Set(),
    fault_double_handout' = false,
    fault_over_cap' = false,
  }

  // Put from VP 0: local shard 0 if spare, else spill to shard 1, else drop (stays outside pool)
  action putFromVp0 = {
    nondet o = oneOf(in_use)
    if (size(s0) < CAP) all {
      s0' = s0.union(Set(o)),
      s1' = s1,
      in_use' = in_use.exclude(Set(o)),
      stale_roots' = stale_roots,
      fault_double_handout' = fault_double_handout,
      fault_over_cap' = fault_over_cap,
    } else if (size(s1) < CAP) all {
      s0' = s0,
      s1' = s1.union(Set(o)),
      in_use' = in_use.exclude(Set(o)),
      stale_roots' = stale_roots,
      fault_double_handout' = fault_double_handout,
      fault_over_cap' = fault_over_cap,
    } else all {
      s0' = s0,
      s1' = s1,
      in_use' = in_use,
      stale_roots' = stale_roots,
      fault_double_handout' = fault_double_handout,
      fault_over_cap' = fault_over_cap,
    }
  }

  // Get from VP 1: local shard 1 if non-empty, else steal from shard 0 (asymmetric P/C!)
  action getFromVp1 = {
    if (size(s1) > 0) {
      nondet o = oneOf(s1)
      all {
        s0' = s0,
        s1' = s1.exclude(Set(o)),
        in_use' = in_use.union(Set(o)),
        stale_roots' = stale_roots,
        fault_double_handout' = fault_double_handout,
        fault_over_cap' = fault_over_cap,
      }
    } else if (size(s0) > 0) {
      nondet o = oneOf(s0)
      all {
        s0' = s0.exclude(Set(o)),
        s1' = s1,
        in_use' = in_use.union(Set(o)),
        stale_roots' = stale_roots,
        fault_double_handout' = fault_double_handout,
        fault_over_cap' = fault_over_cap,
      }
    } else all {
      s0' = s0,
      s1' = s1,
      in_use' = in_use,
      stale_roots' = stale_roots,
      fault_double_handout' = fault_double_handout,
      fault_over_cap' = fault_over_cap,
    }
  }

  // Get from VP 0 (local or steal from shard 1)
  action getFromVp0 = {
    if (size(s0) > 0) {
      nondet o = oneOf(s0)
      all {
        s0' = s0.exclude(Set(o)),
        s1' = s1,
        in_use' = in_use.union(Set(o)),
        stale_roots' = stale_roots,
        fault_double_handout' = fault_double_handout,
        fault_over_cap' = fault_over_cap,
      }
    } else if (size(s1) > 0) {
      nondet o = oneOf(s1)
      all {
        s0' = s0,
        s1' = s1.exclude(Set(o)),
        in_use' = in_use.union(Set(o)),
        stale_roots' = stale_roots,
        fault_double_handout' = fault_double_handout,
        fault_over_cap' = fault_over_cap,
      }
    } else all {
      s0' = s0,
      s1' = s1,
      in_use' = in_use,
      stale_roots' = stale_roots,
      fault_double_handout' = fault_double_handout,
      fault_over_cap' = fault_over_cap,
    }
  }

  // Flush clears both shards cleanly (returning objects to fresh allocator pool)
  action flushAll = all {
    s0' = Set(),
    s1' = Set(),
    in_use' = OBJS,
    stale_roots' = Set(),
    fault_double_handout' = fault_double_handout,
    fault_over_cap' = fault_over_cap,
  }

  // --- Red-Team Mutants ---

  action badUnsyncDoubleHandout = all {
    size(s0) > 0,
    fault_double_handout' = true,
    s0' = s0,
    s1' = s1,
    in_use' = in_use,
    stale_roots' = stale_roots,
    fault_over_cap' = fault_over_cap,
  }

  action badPopWithoutSlotClear = all {
    size(s0) > 0,
    nondet o = oneOf(s0)
    all {
      s0' = s0.exclude(Set(o)),
      s1' = s1,
      in_use' = in_use.union(Set(o)),
      stale_roots' = stale_roots.union(Set(o)),
      fault_double_handout' = fault_double_handout,
      fault_over_cap' = fault_over_cap,
    }
  }

  action step = any {
    if (size(in_use) > 0) putFromVp0 else flushAll,
    getFromVp0,
    getFromVp1,
    flushAll,
  }

  action stepNegDoubleHandout = any { step, badUnsyncDoubleHandout }
  action stepNegStaleGcRoot = any { step, badPopWithoutSlotClear }

  val inv_disjoint_ownership = all {
    s0.intersect(s1) == Set(),
    s0.intersect(in_use) == Set(),
    s1.intersect(in_use) == Set(),
    not(fault_double_handout),
  }
  val inv_capacity_bound = size(s0) <= CAP and size(s1) <= CAP and size(s0) + size(s1) <= 2 * CAP and not(fault_over_cap)
  val inv_zero_gc_retention = stale_roots == Set()

  val inv_all_safe = all {
    inv_disjoint_ownership,
    inv_capacity_bound,
    inv_zero_gc_retention,
  }

  run asymmetricProducerConsumerStealTest = {
    init
      .then(putFromVp0)
      .then(putFromVp0)
      .then(putFromVp0) // spills into s1
      .then(getFromVp1) // pops from s1
      .then(getFromVp1) // steals from s0
      .then(flushAll)
      .expect(inv_all_safe)
  }

  run attack1DoubleHandoutWitnessTest = {
    init
      .then(putFromVp0)
      .then(badUnsyncDoubleHandout)
      .expect(not(inv_disjoint_ownership))
  }

  run attack2StaleGcRootWitnessTest = {
    init
      .then(putFromVp0)
      .then(badPopWithoutSlotClear)
      .expect(not(inv_zero_gc_retention))
  }
}
