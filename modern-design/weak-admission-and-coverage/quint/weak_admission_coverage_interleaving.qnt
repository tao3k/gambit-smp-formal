// Weak-Phase Producer Admission & Coverage Interleaving (Zero-Mirror Quint)
//
// Models strong-phase freeze, concurrent weak-phase producer admissions
// (list/repair/freshWill/graph/continuation/still), child task settlement,
// weak finish, and cleanup with 3 red-team mutants.

module weak_admission_coverage_interleaving {
  val require_strong_freeze_before_weak = true
  val require_zero_pending_before_finish = true
  val require_weak_finished_before_cleanup = true

  var strong_frozen: bool
  var weak_open: bool
  var weak_finished: bool
  var cleaned_up: bool
  var admitted: int
  var pending: int
  var settled: int
  var premature_weak: bool
  var finished_with_pending: bool
  var cleaned_before_finish: bool

  action init = all {
    strong_frozen' = false,
    weak_open' = false,
    weak_finished' = false,
    cleaned_up' = false,
    admitted' = 0,
    pending' = 0,
    settled' = 0,
    premature_weak' = false,
    finished_with_pending' = false,
    cleaned_before_finish' = false,
  }

  action freeze_strong = all {
    not(strong_frozen),
    strong_frozen' = true,
    weak_open' = weak_open,
    weak_finished' = weak_finished,
    cleaned_up' = cleaned_up,
    admitted' = admitted,
    pending' = pending,
    settled' = settled,
    premature_weak' = premature_weak,
    finished_with_pending' = finished_with_pending,
    cleaned_before_finish' = cleaned_before_finish,
  }

  action open_weak = all {
    if (require_strong_freeze_before_weak) strong_frozen else true,
    not(weak_open),
    not(weak_finished),
    weak_open' = true,
    premature_weak' = (premature_weak or not(strong_frozen)),
    strong_frozen' = strong_frozen,
    weak_finished' = weak_finished,
    cleaned_up' = cleaned_up,
    admitted' = admitted,
    pending' = pending,
    settled' = settled,
    finished_with_pending' = finished_with_pending,
    cleaned_before_finish' = cleaned_before_finish,
  }

  action admit_producer = all {
    weak_open,
    not(weak_finished),
    admitted < 3,
    admitted' = admitted + 1,
    pending' = pending + 1,
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    weak_finished' = weak_finished,
    cleaned_up' = cleaned_up,
    settled' = settled,
    premature_weak' = premature_weak,
    finished_with_pending' = finished_with_pending,
    cleaned_before_finish' = cleaned_before_finish,
  }

  action settle_task = all {
    weak_open,
    pending > 0,
    pending' = pending - 1,
    settled' = settled + 1,
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    weak_finished' = weak_finished,
    cleaned_up' = cleaned_up,
    admitted' = admitted,
    premature_weak' = premature_weak,
    finished_with_pending' = finished_with_pending,
    cleaned_before_finish' = cleaned_before_finish,
  }

  action finish_weak = all {
    weak_open,
    not(weak_finished),
    if (require_zero_pending_before_finish) (pending == 0) else true,
    weak_finished' = true,
    finished_with_pending' = (finished_with_pending or (pending > 0)),
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    cleaned_up' = cleaned_up,
    admitted' = admitted,
    pending' = pending,
    settled' = settled,
    premature_weak' = premature_weak,
    cleaned_before_finish' = cleaned_before_finish,
  }

  action cleanup = all {
    weak_open,
    not(cleaned_up),
    if (require_weak_finished_before_cleanup) weak_finished else true,
    cleaned_up' = true,
    cleaned_before_finish' = (cleaned_before_finish or not(weak_finished)),
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    weak_finished' = weak_finished,
    admitted' = admitted,
    pending' = pending,
    settled' = settled,
    premature_weak' = premature_weak,
    finished_with_pending' = finished_with_pending,
  }

  action stutter = all {
    strong_frozen' = strong_frozen,
    weak_open' = weak_open,
    weak_finished' = weak_finished,
    cleaned_up' = cleaned_up,
    admitted' = admitted,
    pending' = pending,
    settled' = settled,
    premature_weak' = premature_weak,
    finished_with_pending' = finished_with_pending,
    cleaned_before_finish' = cleaned_before_finish,
  }

  action step = any {
    freeze_strong,
    open_weak,
    admit_producer,
    settle_task,
    finish_weak,
    cleanup,
    stutter,
  }

  val inv_all = and {
    not(premature_weak),
    not(finished_with_pending),
    not(cleaned_before_finish),
    pending + settled == admitted,
  }
}
