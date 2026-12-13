// Quint Multi-Actor Interleaving Model:
// Lazy Split Copy Publication / GC Root Retirement & Node Pool Custody.

module lazy_split_node_pool_interleaving {
  val require_copy_ready_before_commit = true
  val require_roots_and_no_scan_before_retire = true
  val forbid_pool_teardown_with_active_nodes = true

  var split_claimed: bool
  var copy_allocated: bool
  var copy_inited: bool
  var copy_ready: bool
  var split_committed: bool
  var aborted: bool
  var retired_roots: int      // 0..2
  var gc_scanning: bool
  var desc_retired: bool
  var active_nodes: int       // 0..2
  var pool_torn_down: bool

  action init = all {
    split_claimed' = false,
    copy_allocated' = false,
    copy_inited' = false,
    copy_ready' = false,
    split_committed' = false,
    aborted' = false,
    retired_roots' = 0,
    gc_scanning' = false,
    desc_retired' = false,
    active_nodes' = 0,
    pool_torn_down' = false,
  }

  action claim_split = all {
    not(split_claimed),
    split_claimed' = true,
    copy_allocated' = copy_allocated, copy_inited' = copy_inited, copy_ready' = copy_ready,
    split_committed' = split_committed, aborted' = aborted, retired_roots' = retired_roots,
    gc_scanning' = gc_scanning, desc_retired' = desc_retired, active_nodes' = active_nodes,
    pool_torn_down' = pool_torn_down,
  }

  action alloc_and_init_copy = all {
    split_claimed, not(aborted), not(copy_inited), not(pool_torn_down), active_nodes < 2,
    copy_allocated' = true,
    copy_inited' = true,
    active_nodes' = active_nodes + 1,
    split_claimed' = split_claimed, copy_ready' = copy_ready, split_committed' = split_committed,
    aborted' = aborted, retired_roots' = retired_roots, gc_scanning' = gc_scanning,
    desc_retired' = desc_retired, pool_torn_down' = pool_torn_down,
  }

  action publish_ready = all {
    copy_inited, not(aborted), not(copy_ready),
    copy_ready' = true,
    split_claimed' = split_claimed, copy_allocated' = copy_allocated, copy_inited' = copy_inited,
    split_committed' = split_committed, aborted' = aborted, retired_roots' = retired_roots,
    gc_scanning' = gc_scanning, desc_retired' = desc_retired, active_nodes' = active_nodes,
    pool_torn_down' = pool_torn_down,
  }

  action commit_split = all {
    split_claimed,
    if (require_copy_ready_before_commit) (copy_ready and not(aborted)) else true,
    split_committed' = true,
    split_claimed' = split_claimed, copy_allocated' = copy_allocated, copy_inited' = copy_inited,
    copy_ready' = copy_ready, aborted' = aborted, retired_roots' = retired_roots,
    gc_scanning' = gc_scanning, desc_retired' = desc_retired, active_nodes' = active_nodes,
    pool_torn_down' = pool_torn_down,
  }

  action abort_private = all {
    split_claimed, not(copy_ready), not(split_committed), not(aborted),
    aborted' = true,
    split_claimed' = split_claimed, copy_allocated' = copy_allocated, copy_inited' = copy_inited,
    copy_ready' = copy_ready, split_committed' = split_committed, retired_roots' = retired_roots,
    gc_scanning' = gc_scanning, desc_retired' = desc_retired, active_nodes' = active_nodes,
    pool_torn_down' = pool_torn_down,
  }

  action gc_toggle_scan = all {
    not(desc_retired),
    gc_scanning' = not(gc_scanning),
    split_claimed' = split_claimed, copy_allocated' = copy_allocated, copy_inited' = copy_inited,
    copy_ready' = copy_ready, split_committed' = split_committed, aborted' = aborted,
    retired_roots' = retired_roots, desc_retired' = desc_retired, active_nodes' = active_nodes,
    pool_torn_down' = pool_torn_down,
  }

  action retire_root = all {
    retired_roots < 2,
    retired_roots' = retired_roots + 1,
    split_claimed' = split_claimed, copy_allocated' = copy_allocated, copy_inited' = copy_inited,
    copy_ready' = copy_ready, split_committed' = split_committed, aborted' = aborted,
    gc_scanning' = gc_scanning, desc_retired' = desc_retired, active_nodes' = active_nodes,
    pool_torn_down' = pool_torn_down,
  }

  action retire_descriptor = all {
    not(desc_retired),
    if (require_roots_and_no_scan_before_retire) (retired_roots == 2 and not(gc_scanning)) else true,
    desc_retired' = true,
    split_claimed' = split_claimed, copy_allocated' = copy_allocated, copy_inited' = copy_inited,
    copy_ready' = copy_ready, split_committed' = split_committed, aborted' = aborted,
    retired_roots' = retired_roots, gc_scanning' = gc_scanning, active_nodes' = active_nodes,
    pool_torn_down' = pool_torn_down,
  }

  action release_node = all {
    active_nodes > 0,
    active_nodes' = active_nodes - 1,
    split_claimed' = split_claimed, copy_allocated' = copy_allocated, copy_inited' = copy_inited,
    copy_ready' = copy_ready, split_committed' = split_committed, aborted' = aborted,
    retired_roots' = retired_roots, gc_scanning' = gc_scanning, desc_retired' = desc_retired,
    pool_torn_down' = pool_torn_down,
  }

  action teardown_pool = all {
    not(pool_torn_down),
    if (forbid_pool_teardown_with_active_nodes) (active_nodes == 0) else true,
    pool_torn_down' = true,
    split_claimed' = split_claimed, copy_allocated' = copy_allocated, copy_inited' = copy_inited,
    copy_ready' = copy_ready, split_committed' = split_committed, aborted' = aborted,
    retired_roots' = retired_roots, gc_scanning' = gc_scanning, desc_retired' = desc_retired,
    active_nodes' = active_nodes,
  }

  action stutter = all {
    split_claimed' = split_claimed, copy_allocated' = copy_allocated, copy_inited' = copy_inited,
    copy_ready' = copy_ready, split_committed' = split_committed, aborted' = aborted,
    retired_roots' = retired_roots, gc_scanning' = gc_scanning, desc_retired' = desc_retired,
    active_nodes' = active_nodes, pool_torn_down' = pool_torn_down,
  }

  action step = any {
    claim_split, alloc_and_init_copy, publish_ready, commit_split, abort_private,
    gc_toggle_scan, retire_root, retire_descriptor, release_node, teardown_pool, stutter,
  }

  val inv_commit_requires_ready = split_committed implies (copy_ready and not(aborted))
  val inv_retire_requires_drained_roots = desc_retired implies (retired_roots == 2 and not(gc_scanning))
  val inv_pool_teardown_clean = pool_torn_down implies (active_nodes == 0)
  val inv_all = inv_commit_requires_ready and inv_retire_requires_drained_roots and inv_pool_teardown_clean
}
