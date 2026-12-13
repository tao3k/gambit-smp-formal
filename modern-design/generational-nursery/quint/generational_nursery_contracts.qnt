// Bounded formal model for Gambit modern-design generational write barrier,
// remembered-set card dirtying, and zero-STW processor-local young nursery
// reclamation (covering multi-hop young graphs, conservative tracer abort,
// cross-core escape observer, and concurrent major GC mutual exclusion).
module generational_nursery_contracts {
  // --- 1. Generational Write Barrier & Minor GC (mature m -> young y1 -> young y2) ---
  var m_edge_y1: bool           // mature container holds reference to young object y1
  var m_dirty: bool             // ___STILL_FLAG_DIRTY / card-dirty bit on m
  var y1_live_minor: bool       // y1 remains allocated / promoted after minor GC
  var y2_live_minor: bool       // transitive child y2 remains live via y1
  var minor_gc_done: bool

  // --- 2. Processor-Local Young Nursery Reclamation (zero-STW) ---
  // Graph: local_root -> ly1 -> ly2 (2-hop transitive young still graph)
  var local_young_escaped: bool // ___ps->mem.local_young_escaped_
  var sibling_sees_ly1: bool    // sibling core holds reference via global/atomic box
  var major_gc_active: bool     // concurrent major cycle in progress
  var tracer_aborted: bool      // worklist/visited capacity overflow triggered abort
  var ly1_marked: bool
  var ly2_marked: bool
  var ly1_reclaimed: bool
  var ly2_reclaimed: bool
  var local_gc_stage: int       // 0=idle, 1=traced_hop1, 2=traced_all_or_aborted, 3=swept
  var local_gc_during_major: bool

  action init = all {
    m_edge_y1' = false,
    m_dirty' = false,
    y1_live_minor' = true,
    y2_live_minor' = true,
    minor_gc_done' = false,

    local_young_escaped' = false,
    sibling_sees_ly1' = false,
    major_gc_active' = false,
    tracer_aborted' = false,
    ly1_marked' = false,
    ly2_marked' = false,
    ly1_reclaimed' = false,
    ly2_reclaimed' = false,
    local_gc_stage' = 0,
    local_gc_during_major' = false,
  }

  // Mutator writes young pointer y1 into mature container m
  action mature_store_young = {
    val run_write_barrier = true
    all {
      not(minor_gc_done),
      not(m_edge_y1),
      m_edge_y1' = true,
      m_dirty' = if (run_write_barrier) true else m_dirty,
      y1_live_minor' = y1_live_minor,
      y2_live_minor' = y2_live_minor,
      minor_gc_done' = minor_gc_done,
      local_young_escaped' = local_young_escaped,
      sibling_sees_ly1' = sibling_sees_ly1,
      major_gc_active' = major_gc_active,
      tracer_aborted' = tracer_aborted,
      ly1_marked' = ly1_marked, ly2_marked' = ly2_marked,
      ly1_reclaimed' = ly1_reclaimed, ly2_reclaimed' = ly2_reclaimed,
      local_gc_stage' = local_gc_stage,
      local_gc_during_major' = local_gc_during_major,
    }
  }

  // Minor GC scans only dirty mature containers; any unmarked young object is reclaimed
  action run_minor_gc = all {
    not(minor_gc_done),
    minor_gc_done' = true,
    y1_live_minor' = if (m_dirty and m_edge_y1) true else false,
    y2_live_minor' = if (m_dirty and m_edge_y1) true else false,
    m_edge_y1' = m_edge_y1,
    m_dirty' = false,
    local_young_escaped' = local_young_escaped,
    sibling_sees_ly1' = sibling_sees_ly1,
    major_gc_active' = major_gc_active,
    tracer_aborted' = tracer_aborted,
    ly1_marked' = ly1_marked, ly2_marked' = ly2_marked,
    ly1_reclaimed' = ly1_reclaimed, ly2_reclaimed' = ly2_reclaimed,
    local_gc_stage' = local_gc_stage,
    local_gc_during_major' = local_gc_during_major,
  }

  // Local young object ly1 escapes to a sibling processor via global / atomic box
  action escape_ly1_to_sibling = {
    val set_escape_flag = true
    all {
      not(ly1_reclaimed),
      not(sibling_sees_ly1),
      sibling_sees_ly1' = true,
      local_young_escaped' = if (set_escape_flag) true else local_young_escaped,
      m_edge_y1' = m_edge_y1, m_dirty' = m_dirty,
      y1_live_minor' = y1_live_minor, y2_live_minor' = y2_live_minor,
      minor_gc_done' = minor_gc_done,
      major_gc_active' = major_gc_active,
      tracer_aborted' = tracer_aborted,
      ly1_marked' = ly1_marked, ly2_marked' = ly2_marked,
      ly1_reclaimed' = ly1_reclaimed, ly2_reclaimed' = ly2_reclaimed,
      local_gc_stage' = local_gc_stage,
      local_gc_during_major' = local_gc_during_major,
    }
  }

  // Concurrent major GC cycle starts
  action toggle_major_gc = all {
    not(major_gc_active),
    local_gc_stage == 0,
    major_gc_active' = true,
    m_edge_y1' = m_edge_y1, m_dirty' = m_dirty,
    y1_live_minor' = y1_live_minor, y2_live_minor' = y2_live_minor,
    minor_gc_done' = minor_gc_done,
    local_young_escaped' = local_young_escaped,
    sibling_sees_ly1' = sibling_sees_ly1,
    tracer_aborted' = tracer_aborted,
    ly1_marked' = ly1_marked, ly2_marked' = ly2_marked,
    ly1_reclaimed' = ly1_reclaimed, ly2_reclaimed' = ly2_reclaimed,
    local_gc_stage' = local_gc_stage,
    local_gc_during_major' = local_gc_during_major,
  }

  // Processor attempts zero-STW local nursery trace: marks hop 1 (ly1) if local root alive
  action local_gc_begin = {
    val check_major_guard = true
    all {
      local_gc_stage == 0,
      not(local_young_escaped),
      (not(check_major_guard)) or not(major_gc_active),
      local_gc_during_major' = major_gc_active,
      // If ly1 escaped to sibling without flag, local root may already be dropped!
      ly1_marked' = not(sibling_sees_ly1),
      local_gc_stage' = 1,
      m_edge_y1' = m_edge_y1, m_dirty' = m_dirty,
      y1_live_minor' = y1_live_minor, y2_live_minor' = y2_live_minor,
      minor_gc_done' = minor_gc_done,
      local_young_escaped' = local_young_escaped,
      sibling_sees_ly1' = sibling_sees_ly1,
      major_gc_active' = major_gc_active,
      tracer_aborted' = tracer_aborted,
      ly2_marked' = ly2_marked,
      ly1_reclaimed' = ly1_reclaimed, ly2_reclaimed' = ly2_reclaimed,
    }
  }

  // Hop 2 drain succeeds normally: marks transitive child ly2
  action local_gc_drain_ok = all {
    local_gc_stage == 1,
    ly2_marked' = ly1_marked,
    tracer_aborted' = false,
    local_gc_stage' = 2,
    m_edge_y1' = m_edge_y1, m_dirty' = m_dirty,
    y1_live_minor' = y1_live_minor, y2_live_minor' = y2_live_minor,
    minor_gc_done' = minor_gc_done,
    local_young_escaped' = local_young_escaped,
    sibling_sees_ly1' = sibling_sees_ly1,
    major_gc_active' = major_gc_active,
    ly1_marked' = ly1_marked,
    ly1_reclaimed' = ly1_reclaimed, ly2_reclaimed' = ly2_reclaimed,
    local_gc_during_major' = local_gc_during_major,
  }

  // Worklist or visited-set overflow aborts local trace BEFORE ly2 is marked!
  action local_gc_drain_overflow_abort = all {
    local_gc_stage == 1,
    tracer_aborted' = true,
    ly2_marked' = false,
    local_gc_stage' = 2,
    m_edge_y1' = m_edge_y1, m_dirty' = m_dirty,
    y1_live_minor' = y1_live_minor, y2_live_minor' = y2_live_minor,
    minor_gc_done' = minor_gc_done,
    local_young_escaped' = local_young_escaped,
    sibling_sees_ly1' = sibling_sees_ly1,
    major_gc_active' = major_gc_active,
    ly1_marked' = ly1_marked,
    ly1_reclaimed' = ly1_reclaimed, ly2_reclaimed' = ly2_reclaimed,
    local_gc_during_major' = local_gc_during_major,
  }

  // Local sweep reclaims unmarked objects ONLY when tracer did not abort
  action local_gc_sweep = {
    val skip_sweep_on_abort = true
    val do_sweep = (not(skip_sweep_on_abort)) or not(tracer_aborted)
    all {
      local_gc_stage == 2,
      ly1_reclaimed' = if (do_sweep and not(ly1_marked)) true else ly1_reclaimed,
      ly2_reclaimed' = if (do_sweep and not(ly2_marked)) true else ly2_reclaimed,
      local_gc_stage' = 3,
      m_edge_y1' = m_edge_y1, m_dirty' = m_dirty,
      y1_live_minor' = y1_live_minor, y2_live_minor' = y2_live_minor,
      minor_gc_done' = minor_gc_done,
      local_young_escaped' = local_young_escaped,
      sibling_sees_ly1' = sibling_sees_ly1,
      major_gc_active' = major_gc_active,
      tracer_aborted' = tracer_aborted,
      ly1_marked' = ly1_marked, ly2_marked' = ly2_marked,
      local_gc_during_major' = local_gc_during_major,
    }
  }

  // Terminal stutter so bounded symbolic traces can remain in completed states
  action stutter = all {
    m_edge_y1' = m_edge_y1, m_dirty' = m_dirty,
    y1_live_minor' = y1_live_minor, y2_live_minor' = y2_live_minor,
    minor_gc_done' = minor_gc_done,
    local_young_escaped' = local_young_escaped,
    sibling_sees_ly1' = sibling_sees_ly1,
    major_gc_active' = major_gc_active,
    tracer_aborted' = tracer_aborted,
    ly1_marked' = ly1_marked, ly2_marked' = ly2_marked,
    ly1_reclaimed' = ly1_reclaimed, ly2_reclaimed' = ly2_reclaimed,
    local_gc_stage' = local_gc_stage,
    local_gc_during_major' = local_gc_during_major,
  }

  action step = any {
    mature_store_young,
    run_minor_gc,
    escape_ly1_to_sibling,
    toggle_major_gc,
    local_gc_begin,
    local_gc_drain_ok,
    local_gc_drain_overflow_abort,
    local_gc_sweep,
    stutter,
  }

  // Safety 1: Minor GC never leaves a dangling mature->young pointer (or drops transitive child y2)
  val inv_no_dangling_mature_to_young =
    m_edge_y1 implies (y1_live_minor and y2_live_minor)

  // Safety 2: Sibling core never observes a reclaimed young object (zero cross-core UAF)
  val inv_no_escaped_uaf =
    sibling_sees_ly1 implies not(ly1_reclaimed)

  // Safety 3: Conservative abort never sweeps transitive child ly2 of live ly1
  val inv_abort_preserves_transitive_live =
    ly1_marked implies not(ly2_reclaimed)

  // Safety 4: Local nursery GC never executes concurrently with an active major GC cycle
  val inv_no_local_gc_during_major =
    not(local_gc_during_major)

  val inv_all = and {
    inv_no_dangling_mature_to_young,
    inv_no_escaped_uaf,
    inv_abort_preserves_transitive_live,
    inv_no_local_gc_during_major,
  }
}
