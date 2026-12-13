// Finite-state interleaving model for Allocation Ticket & Capture lifecycle:
// models concurrent allocator return, interrupt-unrecorded capture, unknown-outcome
// index query resolution, commit publication, and private-free abort.
//
// Red-team mutant toggles:
//   val resolve_before_private_free = true
//   val commit_requires_known_outcome = true
//   val no_double_private_free = true

module allocation_ticket_capture_interleaving {
  val resolve_before_private_free = true
  val commit_requires_known_outcome = true
  val no_double_private_free = true

  // Ticket state: "idle" | "issued" | "captured" | "unknown" | "committed" | "freed"
  var ticket_state: str
  var committed_in_index: bool
  var private_free_count: int
  var commit_count: int

  action init = all {
    ticket_state' = "idle",
    committed_in_index' = false,
    private_free_count' = 0,
    commit_count' = 0,
  }

  action issue_ticket = all {
    ticket_state == "idle",
    ticket_state' = "issued",
    committed_in_index' = committed_in_index,
    private_free_count' = private_free_count,
    commit_count' = commit_count,
  }

  action capture_return = all {
    ticket_state == "issued",
    ticket_state' = "captured",
    committed_in_index' = committed_in_index,
    private_free_count' = private_free_count,
    commit_count' = commit_count,
  }

  // Interrupt or fault leaves index commit outcome unknown (may or may not have landed)
  action outcome_becomes_unknown_committed = all {
    ticket_state == "captured",
    ticket_state' = "unknown",
    committed_in_index' = true,
    private_free_count' = private_free_count,
    commit_count' = commit_count + 1,
  }

  action outcome_becomes_unknown_absent = all {
    ticket_state == "captured",
    ticket_state' = "unknown",
    committed_in_index' = false,
    private_free_count' = private_free_count,
    commit_count' = commit_count,
  }

  // Normal commit from captured state
  action commit_captured = all {
    ticket_state == "captured",
    ticket_state' = "committed",
    committed_in_index' = true,
    private_free_count' = private_free_count,
    commit_count' = commit_count + 1,
  }

  // Index query resolves unknown state
  action resolve_unknown = all {
    ticket_state == "unknown",
    if (committed_in_index) all {
      ticket_state' = "committed",
      committed_in_index' = true,
      private_free_count' = private_free_count,
      commit_count' = commit_count,
    } else all {
      ticket_state' = "freed",
      committed_in_index' = false,
      private_free_count' = private_free_count + 1,
      commit_count' = commit_count,
    }
  }

  // Mutant path 1: private-free directly from unknown without resolving index
  action private_free_attempt = all {
    if (resolve_before_private_free) (ticket_state == "captured")
    else (ticket_state == "captured" or ticket_state == "unknown"),
    ticket_state' = "freed",
    committed_in_index' = committed_in_index,
    private_free_count' = private_free_count + 1,
    commit_count' = commit_count,
  }

  // Mutant path 2: blind commit while outcome is unknown
  action blind_commit_unknown = all {
    not(commit_requires_known_outcome),
    ticket_state == "unknown",
    ticket_state' = "committed",
    committed_in_index' = true,
    private_free_count' = private_free_count,
    commit_count' = commit_count + 1,
  }

  // Mutant path 3: second private-free on already freed ticket
  action duplicate_private_free = all {
    not(no_double_private_free),
    ticket_state == "freed",
    ticket_state' = "freed",
    committed_in_index' = committed_in_index,
    private_free_count' = private_free_count + 1,
    commit_count' = commit_count,
  }

  action stutter = all {
    (ticket_state == "committed" or ticket_state == "freed"),
    ticket_state' = ticket_state,
    committed_in_index' = committed_in_index,
    private_free_count' = private_free_count,
    commit_count' = commit_count,
  }

  action step = any {
    issue_ticket,
    capture_return,
    outcome_becomes_unknown_committed,
    outcome_becomes_unknown_absent,
    commit_captured,
    resolve_unknown,
    private_free_attempt,
    blind_commit_unknown,
    duplicate_private_free,
    stutter,
  }

  // Never both committed in index and private-freed (no UAF on committed object)
  val inv_no_commit_and_private_free =
    not(committed_in_index and private_free_count > 0)

  // At most one commit and at most one private-free per ticket
  val inv_at_most_once_terminal = all {
    commit_count <= 1,
    private_free_count <= 1,
  }

  val inv_all = all {
    inv_no_commit_and_private_free,
    inv_at_most_once_terminal,
  }
}
