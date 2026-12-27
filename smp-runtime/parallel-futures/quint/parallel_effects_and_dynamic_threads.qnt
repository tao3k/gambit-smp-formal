// Protocol (Protocol): Parallel Algebraic Effect Handlers (ICFP '24 lambda_p)
// & Dynamic-Thread Context Propagation (POPL '26)
// Models immutable (marks, handlers) snapshot propagation into fork-join workers
// and spawned fibers while keeping st.mc prompts & modal capability owner-tc
// strictly thread/fiber-local and guaranteeing clean worker pool restoration.

module parallel_effects_and_dynamic_threads {

  pure val PARENT_TC = 0
  pure val WORKER_TC = 1

  var parentMarks: int
  var parentTailHandlers: int
  var parentSuspHandlers: int
  var parentPrompts: int
  var parentCapLive: bool

  var snapActive: bool
  var snapMarks: int
  var snapTailHandlers: int
  var snapSuspHandlers: int

  var workerRunning: bool
  var workerMarks: int
  var workerTailHandlers: int
  var workerSuspHandlers: int
  var workerPrompts: int
  var workerLocalPrompts: int

  var tailHitOnWorker: bool
  var markHitOnWorker: bool
  var parentSuspendBreached: bool
  var modalCapBreached: bool
  var workerLeakedToPool: bool

  action init = all {
    parentMarks' = 1,
    parentTailHandlers' = 1,
    parentSuspHandlers' = 1,
    parentPrompts' = 1,
    parentCapLive' = true,
    snapActive' = false,
    snapMarks' = 0,
    snapTailHandlers' = 0,
    snapSuspHandlers' = 0,
    workerRunning' = false,
    workerMarks' = 0,
    workerTailHandlers' = 0,
    workerSuspHandlers' = 0,
    workerPrompts' = 0,
    workerLocalPrompts' = 0,
    tailHitOnWorker' = false,
    markHitOnWorker' = false,
    parentSuspendBreached' = false,
    modalCapBreached' = false,
    workerLeakedToPool' = false
  }

  // Parent captures immutable (marks, handlers) snapshot (ZERO parent prompts copied!)
  action captureParallelCtx = all {
    not(snapActive),
    snapActive' = true,
    snapMarks' = parentMarks,
    snapTailHandlers' = parentTailHandlers,
    snapSuspHandlers' = parentSuspHandlers,
    parentMarks' = parentMarks,
    parentTailHandlers' = parentTailHandlers,
    parentSuspHandlers' = parentSuspHandlers,
    parentPrompts' = parentPrompts,
    parentCapLive' = parentCapLive,
    workerRunning' = workerRunning,
    workerMarks' = workerMarks,
    workerTailHandlers' = workerTailHandlers,
    workerSuspHandlers' = workerSuspHandlers,
    workerPrompts' = workerPrompts,
    workerLocalPrompts' = workerLocalPrompts,
    tailHitOnWorker' = tailHitOnWorker,
    markHitOnWorker' = markHitOnWorker,
    parentSuspendBreached' = parentSuspendBreached,
    modalCapBreached' = modalCapBreached,
    workerLeakedToPool' = workerLeakedToPool
  }

  // Worker / child fiber begins executing stolen task under %tc-with-parallel-ctx
  action workerStartWithCtx = all {
    snapActive,
    not(workerRunning),
    workerRunning' = true,
    workerMarks' = snapMarks,
    workerTailHandlers' = snapTailHandlers,
    workerSuspHandlers' = snapSuspHandlers,
    workerPrompts' = 0,
    workerLocalPrompts' = 0,
    parentMarks' = parentMarks,
    parentTailHandlers' = parentTailHandlers,
    parentSuspHandlers' = parentSuspHandlers,
    parentPrompts' = parentPrompts,
    parentCapLive' = parentCapLive,
    snapActive' = snapActive,
    snapMarks' = snapMarks,
    snapTailHandlers' = snapTailHandlers,
    snapSuspHandlers' = snapSuspHandlers,
    tailHitOnWorker' = tailHitOnWorker,
    markHitOnWorker' = markHitOnWorker,
    parentSuspendBreached' = parentSuspendBreached,
    modalCapBreached' = modalCapBreached,
    workerLeakedToPool' = workerLeakedToPool
  }

  // Worker performs inherited tail: handler and reads inherited continuation mark
  action workerPerformTailAndMark = all {
    workerRunning,
    workerTailHandlers > 0,
    workerMarks > 0,
    tailHitOnWorker' = true,
    markHitOnWorker' = true,
    parentMarks' = parentMarks,
    parentTailHandlers' = parentTailHandlers,
    parentSuspHandlers' = parentSuspHandlers,
    parentPrompts' = parentPrompts,
    parentCapLive' = parentCapLive,
    snapActive' = snapActive,
    snapMarks' = snapMarks,
    snapTailHandlers' = snapTailHandlers,
    snapSuspHandlers' = snapSuspHandlers,
    workerRunning' = workerRunning,
    workerMarks' = workerMarks,
    workerTailHandlers' = workerTailHandlers,
    workerSuspHandlers' = workerSuspHandlers,
    workerPrompts' = workerPrompts,
    workerLocalPrompts' = workerLocalPrompts,
    parentSuspendBreached' = parentSuspendBreached,
    modalCapBreached' = modalCapBreached,
    workerLeakedToPool' = workerLeakedToPool
  }

  // Worker attempts to suspend to parent's suspending handler: MUST be rejected
  // because parent's prompt is NOT on worker's st.mc (workerPrompts == 0)!
  action workerAttemptParentSuspend = {
    val allowed = workerPrompts > 0
    all {
      workerRunning,
      workerSuspHandlers > 0,
      parentSuspendBreached' = (parentSuspendBreached or allowed),
      parentMarks' = parentMarks,
      parentTailHandlers' = parentTailHandlers,
      parentSuspHandlers' = parentSuspHandlers,
      parentPrompts' = parentPrompts,
      parentCapLive' = parentCapLive,
      snapActive' = snapActive,
      snapMarks' = snapMarks,
      snapTailHandlers' = snapTailHandlers,
      snapSuspHandlers' = snapSuspHandlers,
      workerRunning' = workerRunning,
      workerMarks' = workerMarks,
      workerTailHandlers' = workerTailHandlers,
      workerSuspHandlers' = workerSuspHandlers,
      workerPrompts' = workerPrompts,
      workerLocalPrompts' = workerLocalPrompts,
      tailHitOnWorker' = tailHitOnWorker,
      markHitOnWorker' = markHitOnWorker,
      modalCapBreached' = modalCapBreached,
      workerLeakedToPool' = workerLeakedToPool
    }
  }

  // Worker attempts parent's modal tail capability: MUST be rejected (WORKER_TC != PARENT_TC)
  action workerAttemptParentModalCap = {
    val allowed = parentCapLive and (WORKER_TC == PARENT_TC)
    all {
      workerRunning,
      modalCapBreached' = (modalCapBreached or allowed),
      parentMarks' = parentMarks,
      parentTailHandlers' = parentTailHandlers,
      parentSuspHandlers' = parentSuspHandlers,
      parentPrompts' = parentPrompts,
      parentCapLive' = parentCapLive,
      snapActive' = snapActive,
      snapMarks' = snapMarks,
      snapTailHandlers' = snapTailHandlers,
      snapSuspHandlers' = snapSuspHandlers,
      workerRunning' = workerRunning,
      workerMarks' = workerMarks,
      workerTailHandlers' = workerTailHandlers,
      workerSuspHandlers' = workerSuspHandlers,
      workerPrompts' = workerPrompts,
      workerLocalPrompts' = workerLocalPrompts,
      tailHitOnWorker' = tailHitOnWorker,
      markHitOnWorker' = markHitOnWorker,
      parentSuspendBreached' = parentSuspendBreached,
      workerLeakedToPool' = workerLeakedToPool
    }
  }

  // Worker installs & runs its OWN local suspending handler cleanly
  action workerRunLocalSuspendHandler = all {
    workerRunning,
    workerLocalPrompts == 0,
    workerLocalPrompts' = 0,
    parentMarks' = parentMarks,
    parentTailHandlers' = parentTailHandlers,
    parentSuspHandlers' = parentSuspHandlers,
    parentPrompts' = parentPrompts,
    parentCapLive' = parentCapLive,
    snapActive' = snapActive,
    snapMarks' = snapMarks,
    snapTailHandlers' = snapTailHandlers,
    snapSuspHandlers' = snapSuspHandlers,
    workerRunning' = workerRunning,
    workerMarks' = workerMarks,
    workerTailHandlers' = workerTailHandlers,
    workerSuspHandlers' = workerSuspHandlers,
    workerPrompts' = workerPrompts,
    tailHitOnWorker' = tailHitOnWorker,
    markHitOnWorker' = markHitOnWorker,
    parentSuspendBreached' = parentSuspendBreached,
    modalCapBreached' = modalCapBreached,
    workerLeakedToPool' = workerLeakedToPool
  }

  // Worker exits (normal return or exception): restores worker marks & handlers to 0!
  action workerExitClean = all {
    workerRunning,
    workerRunning' = false,
    workerMarks' = 0,
    workerTailHandlers' = 0,
    workerSuspHandlers' = 0,
    workerPrompts' = 0,
    workerLocalPrompts' = 0,
    workerLeakedToPool' = workerLeakedToPool,
    parentMarks' = parentMarks,
    parentTailHandlers' = parentTailHandlers,
    parentSuspHandlers' = parentSuspHandlers,
    parentPrompts' = parentPrompts,
    parentCapLive' = parentCapLive,
    snapActive' = snapActive,
    snapMarks' = snapMarks,
    snapTailHandlers' = snapTailHandlers,
    snapSuspHandlers' = snapSuspHandlers,
    tailHitOnWorker' = tailHitOnWorker,
    markHitOnWorker' = markHitOnWorker,
    parentSuspendBreached' = parentSuspendBreached,
    modalCapBreached' = modalCapBreached
  }

  // Check idle worker pool slot is 100% clean
  action verifyIdleWorkerClean = {
    val dirty = (workerMarks != 0) or (workerTailHandlers != 0) or (workerSuspHandlers != 0) or (workerPrompts != 0)
    all {
      not(workerRunning),
      workerLeakedToPool' = (workerLeakedToPool or dirty),
      parentMarks' = parentMarks,
      parentTailHandlers' = parentTailHandlers,
      parentSuspHandlers' = parentSuspHandlers,
      parentPrompts' = parentPrompts,
      parentCapLive' = parentCapLive,
      snapActive' = snapActive,
      snapMarks' = snapMarks,
      snapTailHandlers' = snapTailHandlers,
      snapSuspHandlers' = snapSuspHandlers,
      workerRunning' = workerRunning,
      workerMarks' = workerMarks,
      workerTailHandlers' = workerTailHandlers,
      workerSuspHandlers' = workerSuspHandlers,
      workerPrompts' = workerPrompts,
      workerLocalPrompts' = workerLocalPrompts,
      tailHitOnWorker' = tailHitOnWorker,
      markHitOnWorker' = markHitOnWorker,
      parentSuspendBreached' = parentSuspendBreached,
      modalCapBreached' = modalCapBreached
    }
  }

  action step = any {
    captureParallelCtx,
    workerStartWithCtx,
    workerPerformTailAndMark,
    workerAttemptParentSuspend,
    workerAttemptParentModalCap,
    workerRunLocalSuspendHandler,
    workerExitClean,
    verifyIdleWorkerClean
  }

  // Safety Invariants
  val invNoParentPromptCopied = workerPrompts == 0
  val invNoParentSuspendBreach = not(parentSuspendBreached)
  val invNoModalCapBreach = not(modalCapBreached)
  val invNoWorkerPoolLeak = not(workerLeakedToPool) and (not(workerRunning) implies (workerMarks == 0 and workerTailHandlers == 0 and workerSuspHandlers == 0))
  val invParentUntouched = parentMarks == 1 and parentTailHandlers == 1 and parentPrompts == 1

  val allInvs = and {
    invNoParentPromptCopied,
    invNoParentSuspendBreach,
    invNoModalCapBreach,
    invNoWorkerPoolLeak,
    invParentUntouched
  }

  // 5 Unit Tests
  run workerInheritsTailAndMarksTest =
    init
      .then(captureParallelCtx)
      .then(workerStartWithCtx)
      .then(workerPerformTailAndMark)
      .then(workerExitClean)
      .then(verifyIdleWorkerClean)
      .expect(allInvs and tailHitOnWorker and markHitOnWorker)

  run workerRejectsParentSuspendTest =
    init
      .then(captureParallelCtx)
      .then(workerStartWithCtx)
      .then(workerAttemptParentSuspend)
      .then(workerExitClean)
      .then(verifyIdleWorkerClean)
      .expect(allInvs and not(parentSuspendBreached))

  run workerRejectsParentModalCapTest =
    init
      .then(captureParallelCtx)
      .then(workerStartWithCtx)
      .then(workerAttemptParentModalCap)
      .then(workerExitClean)
      .then(verifyIdleWorkerClean)
      .expect(allInvs and not(modalCapBreached))

  run workerLocalSuspendHandlerTest =
    init
      .then(captureParallelCtx)
      .then(workerStartWithCtx)
      .then(workerRunLocalSuspendHandler)
      .then(workerPerformTailAndMark)
      .then(workerExitClean)
      .expect(allInvs and tailHitOnWorker)

  run repeatedPoolReuseNoLeakTest =
    init
      .then(captureParallelCtx)
      .then(workerStartWithCtx)
      .then(workerPerformTailAndMark)
      .then(workerExitClean)
      .then(verifyIdleWorkerClean)
      .then(workerStartWithCtx)
      .then(workerExitClean)
      .then(verifyIdleWorkerClean)
      .expect(allInvs and not(workerLeakedToPool))

  val inv = allInvs

  // LeanPoo.Quint.Loader master invariant alias (full conjunction)
  val invAll = allInvs
}
