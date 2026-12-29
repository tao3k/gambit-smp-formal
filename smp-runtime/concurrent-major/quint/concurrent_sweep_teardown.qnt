// -*- mode: quint -*-
// Concurrent Immix Sweep Dekker Teardown Protocol
// Code-bound to `lib/_mem/concurrent-immix-sweep.inc.c`:
//   - `major_async_try_finalize_sweep` zeroes `major_sweep_limit_` &
//     `major_sweep_still_limit_`, fences, waits for `major_sweep_active_ == 0`,
//     then transitions `major_phase_ = IDLE` and zeroes `major_sweep_cursor_`.
//   - `major_sweep_step` increments `major_sweep_active_`, fences, checks
//     `major_phase_`, reads `major_sweep_limit_`, claims cursor, decrements active.

module concurrent_sweep_teardown {
  var phase: str
  var limitZeroed: bool
  var workerActive: bool
  var workerSawLimit: bool
  var cursorZeroed: bool
  var doubleSweepBug: bool
  var cursorRaceBug: bool

  action init = all {
    phase' = "SWEEPING",
    limitZeroed' = false,
    workerActive' = false,
    workerSawLimit' = false,
    cursorZeroed' = false,
    doubleSweepBug' = false,
    cursorRaceBug' = false,
  }

  action workerEnter = all {
    phase == "SWEEPING",
    not(workerActive),
    workerActive' = true,
    workerSawLimit' = false,
    phase' = phase,
    limitZeroed' = limitZeroed,
    cursorZeroed' = cursorZeroed,
    doubleSweepBug' = doubleSweepBug,
    cursorRaceBug' = cursorRaceBug,
  }

  action workerReadLimit = all {
    workerActive,
    not(workerSawLimit),
    if (not(limitZeroed)) all {
      workerSawLimit' = true,
      workerActive' = true,
    } else all {
      workerSawLimit' = false,
      workerActive' = false,
    },
    phase' = phase,
    limitZeroed' = limitZeroed,
    cursorZeroed' = cursorZeroed,
    doubleSweepBug' = doubleSweepBug,
    cursorRaceBug' = cursorRaceBug,
  }

  action workerClaimSafe = all {
    workerActive,
    workerSawLimit,
    doubleSweepBug' = if (cursorZeroed) true else doubleSweepBug,
    workerActive' = false,
    workerSawLimit' = false,
    phase' = phase,
    limitZeroed' = limitZeroed,
    cursorZeroed' = cursorZeroed,
    cursorRaceBug' = cursorRaceBug,
  }

  action finZeroLimitAndFence = all {
    phase == "SWEEPING",
    not(limitZeroed),
    phase' = "DRAINING",
    limitZeroed' = true,
    workerActive' = workerActive,
    workerSawLimit' = workerSawLimit,
    cursorZeroed' = cursorZeroed,
    doubleSweepBug' = doubleSweepBug,
    cursorRaceBug' = cursorRaceBug,
  }

  action finDrainFinishToIdle = all {
    phase == "DRAINING",
    limitZeroed,
    not(workerActive),
    phase' = "IDLE",
    cursorZeroed' = true,
    limitZeroed' = limitZeroed,
    workerActive' = workerActive,
    workerSawLimit' = workerSawLimit,
    doubleSweepBug' = doubleSweepBug,
    cursorRaceBug' = cursorRaceBug,
  }

  action startNewSweepCycle = all {
    phase == "IDLE",
    not(workerActive),
    phase' = "SWEEPING",
    limitZeroed' = false,
    workerActive' = false,
    workerSawLimit' = false,
    cursorZeroed' = false,
    doubleSweepBug' = doubleSweepBug,
    cursorRaceBug' = cursorRaceBug,
  }

  action step = any {
    workerEnter,
    workerReadLimit,
    workerClaimSafe,
    finZeroLimitAndFence,
    finDrainFinishToIdle,
    startNewSweepCycle,
  }

  val invNoDoubleSweepOrCursorRace = and {
    not(doubleSweepBug),
    not(cursorRaceBug),
    cursorZeroed implies (phase == "IDLE" and not(workerActive) and not(workerSawLimit)),
    workerSawLimit implies (workerActive and not(cursorZeroed)),
  }
}
