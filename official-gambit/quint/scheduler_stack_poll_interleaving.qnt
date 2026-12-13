// -*- mode: Bluespec; -*-
// Multi-actor concurrent interleaving model for Gambit's thread-switch break-frame
// stack consumption (`___THREAD_SAVE` -> `##thread-schedule!` -> `##thread-resume-execution!`).
// Models rapid context switches (e.g. `tfib_stress` join/end chains) where resumed
// threads return or block without executing a user-code `___POLL`:
// - Fixed design (`poll_on_thread_resume = true`): `##thread-resume-execution!`
//   polls `___fp < ___ps->stack_trip` right before calling `(resume-thunk)` (after
//   releasing processor & thread locks), ensuring `___stack_limit` refills the stack
//   msection before `stack_break` can ever cross `alloc_stack_limit`.
// - Red-team mutant (`poll_on_thread_resume = false`): consecutive `___THREAD_SAVE`
//   break-frame pushes march `stack_break` past `alloc_stack_limit`, smashing
//   `stack_msection->next` and adjacent heap msections.

module scheduler_stack_poll_interleaving {
  val poll_on_thread_resume = true

  // Scaled msection geometry: top = 16 words, fudge = 4 words, break frame = 4 words
  val MSECTION_TOP = 16
  val FUDGE = 4
  val BREAK_FRAME = 4

  var stack_ptr: int
  var stack_break: int
  var locks_held: int
  var switches: int
  var msection_header_smashed: bool
  var poll_while_locked: bool

  action init = all {
    stack_ptr' = MSECTION_TOP,
    stack_break' = MSECTION_TOP,
    locks_held' = 0,
    switches' = 0,
    msection_header_smashed' = false,
    poll_while_locked' = false,
  }

  // Thread blocks (thread-join! / mutex-lock! / yield): ___THREAD_SAVE pushes a break frame
  // and acquires processor+thread locks for scheduling.
  action thread_save_and_lock = all {
    locks_held == 0,
    switches < 8,
    val next_brk = stack_break - BREAK_FRAME
    all {
      stack_break' = next_brk,
      stack_ptr' = next_brk,
      locks_held' = 2,
      switches' = switches + 1,
      msection_header_smashed' = (msection_header_smashed or (next_brk < 0)),
      poll_while_locked' = poll_while_locked,
    }
  }

  // ___THREAD_RESTORE + unlock thread & processor + ##thread-resume-execution!
  action thread_restore_unlock_and_resume = all {
    locks_held == 2,
    val after_unlock_locks = 0
    val refilled = poll_on_thread_resume and (stack_ptr < FUDGE)
    all {
      locks_held' = after_unlock_locks,
      poll_while_locked' = (poll_while_locked or (refilled and after_unlock_locks != 0)),
      stack_ptr' = if (refilled) MSECTION_TOP else stack_ptr,
      stack_break' = if (refilled) MSECTION_TOP else stack_break,
      switches' = switches,
      msection_header_smashed' = msection_header_smashed,
    }
  }

  action step = any {
    thread_save_and_lock,
    thread_restore_unlock_and_resume,
  }

  val inv_no_stack_smash = not(msection_header_smashed) and (stack_break >= 0) and (stack_ptr >= 0)
  val inv_poll_lock_free = not(poll_while_locked)
  val inv_all = inv_no_stack_smash and inv_poll_lock_free
}
