// Multi-actor interleaving model for binding-observer reentry, writer demand,
// epoch publication, and closure gating.

module binding_observer_reentry_interleaving {
  val close_requires_zero_writers = true
  val reentry_requires_matching_epoch = true
  val writer_requires_registered_demand = true

  var writers: int
  var demand: int
  var epoch: int
  var plan_epoch: int
  var closed: bool
  var reentry_stale_bug: bool

  action init: bool = all {
    writers' = 0,
    demand' = 0,
    epoch' = 1,
    plan_epoch' = 1,
    closed' = false,
    reentry_stale_bug' = false,
  }

  action register_demand: bool = all {
    not(closed),
    demand < 2,
    demand' = demand + 1,
    writers' = writers, epoch' = epoch, plan_epoch' = plan_epoch,
    closed' = closed, reentry_stale_bug' = reentry_stale_bug,
  }

  action enter_writer: bool = all {
    not(closed),
    if (writer_requires_registered_demand) { writers < demand } else { writers < 2 },
    writers' = writers + 1,
    demand' = demand, epoch' = epoch, plan_epoch' = plan_epoch,
    closed' = closed, reentry_stale_bug' = reentry_stale_bug,
  }

  action exit_writer: bool = all {
    writers > 0,
    writers' = writers - 1,
    demand' = demand, epoch' = epoch, plan_epoch' = plan_epoch,
    closed' = closed, reentry_stale_bug' = reentry_stale_bug,
  }

  action advance_epoch: bool = all {
    epoch < 3,
    epoch' = epoch + 1,
    writers' = writers, demand' = demand, plan_epoch' = plan_epoch,
    closed' = closed, reentry_stale_bug' = reentry_stale_bug,
  }

  action sync_plan_epoch: bool = all {
    writers == 0,
    plan_epoch < epoch,
    plan_epoch' = epoch,
    writers' = writers, demand' = demand, epoch' = epoch,
    closed' = closed, reentry_stale_bug' = reentry_stale_bug,
  }

  action observer_reenter: bool = all {
    not(closed),
    if (reentry_requires_matching_epoch) {
      all { plan_epoch == epoch, reentry_stale_bug' = reentry_stale_bug }
    } else {
      all { reentry_stale_bug' = (reentry_stale_bug or (plan_epoch != epoch)) }
    },
    writers' = writers, demand' = demand, epoch' = epoch,
    plan_epoch' = plan_epoch, closed' = closed,
  }

  action close_binding: bool = all {
    not(closed),
    if (close_requires_zero_writers) { writers == 0 } else { true },
    closed' = true,
    writers' = writers, demand' = demand, epoch' = epoch,
    plan_epoch' = plan_epoch, reentry_stale_bug' = reentry_stale_bug,
  }

  action step: bool = any {
    register_demand,
    enter_writer,
    exit_writer,
    advance_epoch,
    sync_plan_epoch,
    observer_reenter,
    close_binding,
  }

  val inv_all: bool = and {
    writers >= 0,
    writers <= demand,
    plan_epoch <= epoch,
    closed implies (writers == 0),
    not(reentry_stale_bug),
  }
}
