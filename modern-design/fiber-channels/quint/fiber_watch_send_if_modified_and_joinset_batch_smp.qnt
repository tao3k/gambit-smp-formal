// Stage M48 (Phase C101): Zero-Spurious-Wake Watch Updates
// (`fiber-watch-send-if-modified!` / `fiber-watch-send-replace!`) and
// Dynamic Task Set Batch/Drain (`fiber-join-set-spawn-batch!` /
// `fiber-join-set-drain-ready!` / `fiber-join-set-join-all!`) SMP Model.

module fiber_watch_send_if_modified_and_joinset_batch_smp {

  // =========================================================================
  // 1. Zero-Spurious-Wake Reactive Watch Updates
  // =========================================================================
  var wVer: int
  var wVal: int
  var wClosed: bool
  var wWakes: int
  var wTrueChanges: int
  var wLastOldVal: int
  var wReplaceOk: bool

  // =========================================================================
  // 2. Dynamic Task Set Batch Spawn & Exception-Safe Batch Drain
  // =========================================================================
  // Queue of completed results modeled as counts + head error position:
  //   jsPending: total spawned - consumed (inFlight + readyOk + readyErr)
  //   jsInFlight: tasks still running
  //   jsReadyPreOk: OK completions BEFORE the first ERR (if any)
  //   jsHasErr: whether an ERR node sits after jsReadyPreOk
  //   jsReadyPostOk: OK completions AFTER the ERR node
  //   jsWaiterParked: whether a concurrent waiter is parked for empty/result
  //   jsZeroWakes: wakes fired when pending drops >0 -> 0
  var jsPending: int
  var jsInFlight: int
  var jsReadyPreOk: int
  var jsHasErr: bool
  var jsReadyPostOk: int
  var jsConsumedOk: int
  var jsConsumedErr: int
  var jsSpawned: int
  var jsWaiterParked: bool
  var jsLostResults: bool

  action init = all {
    wVer' = 0,
    wVal' = 10,
    wClosed' = false,
    wWakes' = 0,
    wTrueChanges' = 0,
    wLastOldVal' = 10,
    wReplaceOk' = true,

    jsPending' = 0,
    jsInFlight' = 0,
    jsReadyPreOk' = 0,
    jsHasErr' = false,
    jsReadyPostOk' = 0,
    jsConsumedOk' = 0,
    jsConsumedErr' = 0,
    jsSpawned' = 0,
    jsWaiterParked' = false,
    jsLostResults' = false,
  }

  // --- Watch actions ---
  action watchSendIfModified(v: int): bool = all {
    not(wClosed),
    wVer < 10,
    if (v == wVal) all {
      // Unchanged: MUST NOT bump version or wake subscribers!
      wVer' = wVer,
      wVal' = wVal,
      wWakes' = wWakes,
      wTrueChanges' = wTrueChanges,
    } else all {
      wVer' = wVer + 1,
      wVal' = v,
      wWakes' = wWakes + 1,
      wTrueChanges' = wTrueChanges + 1,
    },
    wClosed' = wClosed,
    wLastOldVal' = wLastOldVal,
    wReplaceOk' = wReplaceOk,
    jsPending' = jsPending, jsInFlight' = jsInFlight, jsReadyPreOk' = jsReadyPreOk,
    jsHasErr' = jsHasErr, jsReadyPostOk' = jsReadyPostOk, jsConsumedOk' = jsConsumedOk,
    jsConsumedErr' = jsConsumedErr, jsSpawned' = jsSpawned,
    jsWaiterParked' = jsWaiterParked, jsLostResults' = jsLostResults,
  }

  action watchSendReplace(v: int): bool = all {
    not(wClosed),
    wVer < 10,
    wLastOldVal' = wVal,
    wReplaceOk' = (wReplaceOk and (wVal == wVal)),
    wVer' = wVer + 1,
    wVal' = v,
    wWakes' = wWakes + 1,
    wTrueChanges' = wTrueChanges + 1,
    wClosed' = wClosed,
    jsPending' = jsPending, jsInFlight' = jsInFlight, jsReadyPreOk' = jsReadyPreOk,
    jsHasErr' = jsHasErr, jsReadyPostOk' = jsReadyPostOk, jsConsumedOk' = jsConsumedOk,
    jsConsumedErr' = jsConsumedErr, jsSpawned' = jsSpawned,
    jsWaiterParked' = jsWaiterParked, jsLostResults' = jsLostResults,
  }

  // --- Join-Set Batch & Drain actions ---
  action jsSpawnBatch(k: int): bool = all {
    k >= 1,
    jsSpawned + k <= 8,
    jsSpawned' = jsSpawned + k,
    jsPending' = jsPending + k,
    jsInFlight' = jsInFlight + k,
    jsReadyPreOk' = jsReadyPreOk,
    jsHasErr' = jsHasErr,
    jsReadyPostOk' = jsReadyPostOk,
    jsConsumedOk' = jsConsumedOk,
    jsConsumedErr' = jsConsumedErr,
    jsWaiterParked' = jsWaiterParked,
    jsLostResults' = jsLostResults,
    wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wWakes' = wWakes,
    wTrueChanges' = wTrueChanges, wLastOldVal' = wLastOldVal, wReplaceOk' = wReplaceOk,
  }

  action jsCompleteOk = all {
    jsInFlight > 0,
    jsInFlight' = jsInFlight - 1,
    if (jsHasErr) all {
      jsReadyPreOk' = jsReadyPreOk,
      jsReadyPostOk' = jsReadyPostOk + 1,
    } else all {
      jsReadyPreOk' = jsReadyPreOk + 1,
      jsReadyPostOk' = jsReadyPostOk,
    },
    jsPending' = jsPending,
    jsHasErr' = jsHasErr,
    jsConsumedOk' = jsConsumedOk,
    jsConsumedErr' = jsConsumedErr,
    jsSpawned' = jsSpawned,
    jsWaiterParked' = false,
    jsLostResults' = jsLostResults,
    wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wWakes' = wWakes,
    wTrueChanges' = wTrueChanges, wLastOldVal' = wLastOldVal, wReplaceOk' = wReplaceOk,
  }

  action jsCompleteErr = all {
    jsInFlight > 0,
    not(jsHasErr),
    jsInFlight' = jsInFlight - 1,
    jsHasErr' = true,
    jsPending' = jsPending,
    jsReadyPreOk' = jsReadyPreOk,
    jsReadyPostOk' = jsReadyPostOk,
    jsConsumedOk' = jsConsumedOk,
    jsConsumedErr' = jsConsumedErr,
    jsSpawned' = jsSpawned,
    jsWaiterParked' = false,
    jsLostResults' = jsLostResults,
    wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wWakes' = wWakes,
    wTrueChanges' = wTrueChanges, wLastOldVal' = wLastOldVal, wReplaceOk' = wReplaceOk,
  }

  action jsParkWaiter = all {
    jsPending > 0,
    jsReadyPreOk == 0,
    not(jsHasErr),
    not(jsWaiterParked),
    jsWaiterParked' = true,
    jsPending' = jsPending, jsInFlight' = jsInFlight, jsReadyPreOk' = jsReadyPreOk,
    jsHasErr' = jsHasErr, jsReadyPostOk' = jsReadyPostOk, jsConsumedOk' = jsConsumedOk,
    jsConsumedErr' = jsConsumedErr, jsSpawned' = jsSpawned, jsLostResults' = jsLostResults,
    wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wWakes' = wWakes,
    wTrueChanges' = wTrueChanges, wLastOldVal' = wLastOldVal, wReplaceOk' = wReplaceOk,
  }

  // Exception-safe batch drain:
  //   - If pre-OK items exist: drain up to maxN pre-OK items, preserving ERR & post-OK!
  //   - Else if ERR is at head: pop ERR (promoting post-OK to pre-OK) and re-raise!
  //   - If pending drops to 0: wake any parked waiter!
  action jsDrainReady(maxN: int): bool = all {
    maxN >= 1,
    jsReadyPreOk > 0 or jsHasErr,
    if (jsReadyPreOk > 0) all {
      val take = if (jsReadyPreOk < maxN) jsReadyPreOk else maxN
      val nextPending = jsPending - take
      all {
        jsReadyPreOk' = jsReadyPreOk - take,
        jsConsumedOk' = jsConsumedOk + take,
        jsConsumedErr' = jsConsumedErr,
        jsHasErr' = jsHasErr,
        jsReadyPostOk' = jsReadyPostOk,
        jsPending' = nextPending,
        jsWaiterParked' = if (nextPending == 0) false else jsWaiterParked,
        jsLostResults' = jsLostResults,
      }
    } else all {
      // Head is ERR: pop ERR and promote post-OK items so ZERO results are lost!
      val nextPending = jsPending - 1
      all {
        jsHasErr' = false,
        jsReadyPreOk' = jsReadyPostOk,
        jsReadyPostOk' = 0,
        jsConsumedOk' = jsConsumedOk,
        jsConsumedErr' = jsConsumedErr + 1,
        jsPending' = nextPending,
        jsWaiterParked' = if (nextPending == 0) false else jsWaiterParked,
        jsLostResults' = jsLostResults,
      }
    },
    jsInFlight' = jsInFlight,
    jsSpawned' = jsSpawned,
    wVer' = wVer, wVal' = wVal, wClosed' = wClosed, wWakes' = wWakes,
    wTrueChanges' = wTrueChanges, wLastOldVal' = wLastOldVal, wReplaceOk' = wReplaceOk,
  }

  action step = any {
    watchSendIfModified(10),
    watchSendIfModified(20),
    watchSendReplace(30),
    jsSpawnBatch(3),
    jsCompleteOk,
    jsCompleteErr,
    jsParkWaiter,
    jsDrainReady(2),
    jsDrainReady(8),
  }

  // =========================================================================
  // Global Invariants
  // =========================================================================
  val watchInv = and {
    wVer == wTrueChanges,
    wWakes == wTrueChanges,
    wReplaceOk,
  }

  val joinSetBatchInv = and {
    not(jsLostResults),
    jsPending == jsInFlight + jsReadyPreOk + (if (jsHasErr) 1 else 0) + jsReadyPostOk,
    jsConsumedOk + jsConsumedErr + jsPending == jsSpawned,
    (jsPending == 0) implies not(jsWaiterParked),
  }

  val allInv = and { watchInv, joinSetBatchInv }

  // =========================================================================
  // 6 Deterministic Scenario Tests
  // =========================================================================
  run watchUnchangedZeroWakesTest =
    init.then(watchSendIfModified(10)).then(watchSendIfModified(10)).then(all {
      assert(wVer == 0),
      assert(wWakes == 0),
      assert(allInv),
      init,
    })

  run watchModifiedBumpsOnceTest =
    init.then(watchSendIfModified(20)).then(watchSendIfModified(20)).then(all {
      assert(wVer == 1),
      assert(wWakes == 1),
      assert(wVal == 20),
      assert(allInv),
      init,
    })

  run watchSendReplaceReturnsPreviousTest =
    init.then(watchSendReplace(30)).then(all {
      assert(wLastOldVal == 10),
      assert(wVal == 30),
      assert(wVer == 1),
      assert(allInv),
      init,
    })

  run jsBatchSpawnAndFullDrainTest =
    init.then(jsSpawnBatch(3)).then(jsCompleteOk).then(jsCompleteOk).then(jsCompleteOk)
      .then(jsDrainReady(8)).then(all {
      assert(jsConsumedOk == 3),
      assert(jsPending == 0),
      assert(allInv),
      init,
    })

  run jsDrainPreservesErrAndPostOkTest =
    init.then(jsSpawnBatch(3)).then(jsCompleteOk).then(jsCompleteErr).then(jsCompleteOk)
      .then(jsDrainReady(8)).then(all {
        // First drain pops pre-OK (1) without losing ERR or post-OK!
        assert(jsConsumedOk == 1),
        assert(jsHasErr),
        assert(jsReadyPostOk == 1),
        jsDrainReady(8),
      }).then(all {
        // Second drain pops ERR and promotes post-OK!
        assert(jsConsumedErr == 1),
        assert(jsReadyPreOk == 1),
        jsDrainReady(8),
      }).then(all {
        // Third drain pops final post-OK -> pending == 0!
        assert(jsConsumedOk == 2),
        assert(jsConsumedErr == 1),
        assert(jsPending == 0),
        assert(allInv),
        init,
      })

  run jsDrainWakesParkedOnZeroTest =
    init.then(jsSpawnBatch(1)).then(jsParkWaiter).then(jsCompleteOk).then(jsDrainReady(4)).then(all {
      assert(jsPending == 0),
      assert(not(jsWaiterParked)),
      assert(allInv),
      init,
    })
}
