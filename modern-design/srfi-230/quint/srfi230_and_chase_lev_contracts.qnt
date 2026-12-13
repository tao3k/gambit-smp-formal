// Formal model for:
//   Layer A: SRFI-230 GC-Barriered Pointer Atomics (atomic-box, atomic-pair,
//            atomic-fxbox) under Concurrent SATB Major GC & Generational Minor GC.
//   Layer B: Chase-Lev Work-Stealing Deque (Le et al. PPoPP 2013) with
//            weak-memory Dekker fence, CAS steal arbitration, and dynamic resize.
//
// Primary references:
//   - Nieper-Wisskirchen, SRFI-230 (Final 2021): Atomic Operations
//   - Le, Pop, Cohen & Zappa Nardelli, PPoPP 2013: Correct & Efficient Work-Stealing
//     for Weak Memory Models

module srfi230_and_chase_lev_contracts {

  // ---------------------------------------------------------------------------
  // Layer A: SRFI-230 Atomic Box / Pair under Concurrent SATB + Generational GC
  // ---------------------------------------------------------------------------
  // Mature object IDs: 1..2 (initial mature graph), 4 = freshly allocated young obj, 0 = immediate.
  var majorPhase: int           // 0=IDLE, 1=MARKING, 2=SWEPT
  var boxSlot: int
  var boxCardDirty: bool
  var shaded: Set[int]
  var swept: Set[int]
  var liveRoots: Set[int]
  var satbLostObject: bool
  var youngLostInMinor: bool

  // Layer A2: SRFI-230 Atomic Pair snapshot consistency (car == cdr invariant).
  var pairEpoch: int
  var pairCar: int
  var pairCdr: int
  var pairTornObserved: bool

  // ---------------------------------------------------------------------------
  // Layer B: Chase-Lev Work-Stealing Deque (Le et al. PPoPP 2013)
  // ---------------------------------------------------------------------------
  var clTop: int
  var clBottom: int
  var clCap: int                // power-of-2 ring capacity (2 -> 4 -> 8)
  var clRing: int -> int        // slot (idx % cap) -> taskId (0 = empty)
  var clNextTask: int
  var clPushed: Set[int]
  var clTaken: Set[int]
  var clDuplicateTaken: bool
  var clLostTask: bool

  val INITIAL_MATURE = Set(1, 2)

  action init = all {
    majorPhase' = 0,
    boxSlot' = 1,
    boxCardDirty' = false,
    shaded' = Set(),
    swept' = Set(),
    liveRoots' = Set(1, 2),
    satbLostObject' = false,
    youngLostInMinor' = false,

    pairEpoch' = 1,
    pairCar' = 1,
    pairCdr' = 1,
    pairTornObserved' = false,

    clTop' = 0,
    clBottom' = 0,
    clCap' = 2,
    clRing' = Map(0 -> 0, 1 -> 0, 2 -> 0, 3 -> 0, 4 -> 0, 5 -> 0, 6 -> 0, 7 -> 0),
    clNextTask' = 1,
    clPushed' = Set(),
    clTaken' = Set(),
    clDuplicateTaken' = false,
    clLostTask' = false,
  }

  action startMajorMark = all {
    majorPhase == 0,
    majorPhase' = 1,
    shaded' = Set(2),
    swept' = Set(),
    liveRoots' = Set(2),
    boxSlot' = boxSlot,
    boxCardDirty' = boxCardDirty,
    satbLostObject' = satbLostObject,
    youngLostInMinor' = youngLostInMinor,
    pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
    clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
    clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
    clDuplicateTaken' = clDuplicateTaken, clLostTask' = clLostTask,
  }

  action atomicBoxExchange(newVal: int): bool = all {
    newVal == 0 or newVal == 2 or newVal == 4,
    val oldVal = boxSlot
    val nextDirty = if (newVal == 4) true else boxCardDirty
    val nextShaded =
      if (majorPhase == 1 and oldVal.in(INITIAL_MATURE)) shaded.union(Set(oldVal))
      else shaded
    val nextRoots =
      if (oldVal.in(INITIAL_MATURE)) liveRoots.union(Set(oldVal))
      else liveRoots
    all {
      boxSlot' = newVal,
      boxCardDirty' = nextDirty,
      shaded' = nextShaded,
      liveRoots' = nextRoots,
      majorPhase' = majorPhase,
      swept' = swept,
      satbLostObject' = satbLostObject,
      youngLostInMinor' = youngLostInMinor,
      pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
      clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
      clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
      clDuplicateTaken' = clDuplicateTaken, clLostTask' = clLostTask,
    }
  }

  action atomicBoxCas(expected: int, desired: int): bool = all {
    expected == 0 or expected == 1 or expected == 2 or expected == 4,
    desired == 0 or desired == 2 or desired == 4,
    val cur = boxSlot
    if (cur == expected) all {
      boxSlot' = desired,
      boxCardDirty' = if (desired == 4) true else boxCardDirty,
      shaded' = if (majorPhase == 1 and cur.in(INITIAL_MATURE)) shaded.union(Set(cur)) else shaded,
      liveRoots' = if (cur.in(INITIAL_MATURE)) liveRoots.union(Set(cur)) else liveRoots,
      majorPhase' = majorPhase, swept' = swept,
      satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
      pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
      clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
      clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
      clDuplicateTaken' = clDuplicateTaken, clLostTask' = clLostTask,
    } else all {
      boxSlot' = boxSlot, boxCardDirty' = boxCardDirty, shaded' = shaded, liveRoots' = liveRoots,
      majorPhase' = majorPhase, swept' = swept,
      satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
      pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
      clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
      clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
      clDuplicateTaken' = clDuplicateTaken, clLostTask' = clLostTask,
    }
  }

  action minorGcCheck = all {
    val missed = (boxSlot == 4 and not(boxCardDirty))
    all {
      youngLostInMinor' = (youngLostInMinor or missed),
      boxSlot' = if (boxSlot == 4 and boxCardDirty) 2 else boxSlot,
      boxCardDirty' = false,
      majorPhase' = majorPhase, shaded' = shaded, swept' = swept, liveRoots' = liveRoots,
      satbLostObject' = satbLostObject,
      pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
      clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
      clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
      clDuplicateTaken' = clDuplicateTaken, clLostTask' = clLostTask,
    }
  }

  action remarkAndSweep = all {
    majorPhase == 1,
    val finalShaded =
      if (boxSlot.in(INITIAL_MATURE)) shaded.union(Set(boxSlot)) else shaded
    val newlySwept = INITIAL_MATURE.exclude(finalShaded)
    val uaf = newlySwept.intersect(liveRoots).size() > 0
    all {
      majorPhase' = 0,
      shaded' = finalShaded,
      swept' = newlySwept,
      satbLostObject' = (satbLostObject or uaf),
      boxSlot' = boxSlot, boxCardDirty' = boxCardDirty, liveRoots' = liveRoots,
      youngLostInMinor' = youngLostInMinor,
      pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
      clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
      clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
      clDuplicateTaken' = clDuplicateTaken, clLostTask' = clLostTask,
    }
  }

  action atomicPairSet = all {
    pairEpoch < 3,
    val nextEp = pairEpoch + 1
    all {
      pairEpoch' = nextEp,
      pairCar' = nextEp,
      pairCdr' = nextEp,
      pairTornObserved' = pairTornObserved,
      majorPhase' = majorPhase, boxSlot' = boxSlot, boxCardDirty' = boxCardDirty,
      shaded' = shaded, swept' = swept, liveRoots' = liveRoots,
      satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
      clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
      clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
      clDuplicateTaken' = clDuplicateTaken, clLostTask' = clLostTask,
    }
  }

  action clPushBottom = all {
    clNextTask <= 4,
    clBottom - clTop < 4,
    val needGrow = (clBottom - clTop >= clCap)
    val nextCap = if (needGrow) clCap * 2 else clCap
    val tid = clNextTask
    val ringAfterGrow =
      if (needGrow)
        0.to(nextCap - 1).mapBy(slot =>
          val matching = clTop.to(clBottom - 1).filter(idx => idx % nextCap == slot)
          if (matching.size() == 1) clRing.get(matching.fold(0, (a, x) => x) % clCap)
          else 0
        )
      else clRing
    all {
      clCap' = nextCap,
      clRing' = ringAfterGrow.set(clBottom % nextCap, tid),
      clBottom' = clBottom + 1,
      clTop' = clTop,
      clNextTask' = tid + 1,
      clPushed' = clPushed.union(Set(tid)),
      clTaken' = clTaken,
      clDuplicateTaken' = clDuplicateTaken,
      clLostTask' = clLostTask,
      majorPhase' = majorPhase, boxSlot' = boxSlot, boxCardDirty' = boxCardDirty,
      shaded' = shaded, swept' = swept, liveRoots' = liveRoots,
      satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
      pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
    }
  }

  action clPopBottom = all {
    val b = clBottom - 1
    if (clTop <= b) {
      val tid = clRing.get(b % clCap)
      val dup = tid == 0 or tid.in(clTaken)
      if (clTop == b) all {
        clTop' = clTop + 1,
        clBottom' = b + 1,
        clTaken' = clTaken.union(Set(tid)),
        clDuplicateTaken' = (clDuplicateTaken or dup),
        clLostTask' = (clLostTask or (clPushed != clTaken.union(Set(tid)))),
        clCap' = clCap, clRing' = clRing, clNextTask' = clNextTask, clPushed' = clPushed,
        majorPhase' = majorPhase, boxSlot' = boxSlot, boxCardDirty' = boxCardDirty,
        shaded' = shaded, swept' = swept, liveRoots' = liveRoots,
        satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
        pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
      } else all {
        clTop' = clTop,
        clBottom' = b,
        clTaken' = clTaken.union(Set(tid)),
        clDuplicateTaken' = (clDuplicateTaken or dup),
        clLostTask' = clLostTask,
        clCap' = clCap, clRing' = clRing, clNextTask' = clNextTask, clPushed' = clPushed,
        majorPhase' = majorPhase, boxSlot' = boxSlot, boxCardDirty' = boxCardDirty,
        shaded' = shaded, swept' = swept, liveRoots' = liveRoots,
        satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
        pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
      }
    } else all {
      clLostTask' = (clLostTask or (clPushed != clTaken)),
      clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
      clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
      clDuplicateTaken' = clDuplicateTaken,
      majorPhase' = majorPhase, boxSlot' = boxSlot, boxCardDirty' = boxCardDirty,
      shaded' = shaded, swept' = swept, liveRoots' = liveRoots,
      satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
      pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
    }
  }

  action clSteal = all {
    clTop < clBottom,
    val tid = clRing.get(clTop % clCap)
    val dup = tid == 0 or tid.in(clTaken)
    val nextTop = clTop + 1
    val nextTaken = clTaken.union(Set(tid))
    all {
      clTop' = nextTop,
      clBottom' = clBottom,
      clTaken' = nextTaken,
      clDuplicateTaken' = (clDuplicateTaken or dup),
      clLostTask' = (clLostTask or (nextTop == clBottom and clPushed != nextTaken)),
      clCap' = clCap, clRing' = clRing, clNextTask' = clNextTask, clPushed' = clPushed,
      majorPhase' = majorPhase, boxSlot' = boxSlot, boxCardDirty' = boxCardDirty,
      shaded' = shaded, swept' = swept, liveRoots' = liveRoots,
      satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
      pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
    }
  }

  action step = any {
    startMajorMark,
    atomicBoxExchange(0),
    atomicBoxExchange(2),
    atomicBoxExchange(4),
    atomicBoxCas(1, 0),
    atomicBoxCas(1, 4),
    atomicBoxCas(2, 4),
    minorGcCheck,
    remarkAndSweep,
    atomicPairSet,
    clPushBottom,
    clPopBottom,
    clSteal,
  }

  val inv_all = and {
    not(satbLostObject),
    not(youngLostInMinor),
    not(pairTornObserved),
    pairCar == pairCdr,
    clTop <= clBottom,
    clBottom - clTop <= clCap,
    not(clDuplicateTaken),
    not(clLostTask),
    clTaken.subseteq(clPushed),
    clPushed.size() == clTaken.size() + (clBottom - clTop),
  }

  // --- 7 Adversarial Mutant Actions ---

  action buggyNonAtomicSetSkipsSatb = all {
    majorPhase == 1,
    boxSlot == 1,
    boxSlot' = 0,
    liveRoots' = liveRoots.union(Set(1)),
    shaded' = shaded,
    majorPhase' = majorPhase, boxCardDirty' = boxCardDirty, swept' = swept,
    satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
    pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
    clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
    clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
    clDuplicateTaken' = clDuplicateTaken, clLostTask' = clLostTask,
  }

  action buggyAtomicCasSkipsCardBarrier = all {
    boxSlot == 1,
    boxSlot' = 4,
    boxCardDirty' = false,
    shaded' = shaded, liveRoots' = liveRoots, majorPhase' = majorPhase, swept' = swept,
    satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
    pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
    clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
    clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
    clDuplicateTaken' = clDuplicateTaken, clLostTask' = clLostTask,
  }

  action buggyAtomicCasSkipsSatb = all {
    majorPhase == 1,
    boxSlot == 1,
    boxSlot' = 0,
    liveRoots' = liveRoots.union(Set(1)),
    shaded' = shaded,
    boxCardDirty' = boxCardDirty, majorPhase' = majorPhase, swept' = swept,
    satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
    pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
    clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
    clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
    clDuplicateTaken' = clDuplicateTaken, clLostTask' = clLostTask,
  }

  action buggyTornAtomicPair = all {
    pairCar' = pairEpoch + 1,
    pairCdr' = pairCdr,
    pairEpoch' = pairEpoch + 1,
    pairTornObserved' = true,
    majorPhase' = majorPhase, boxSlot' = boxSlot, boxCardDirty' = boxCardDirty,
    shaded' = shaded, swept' = swept, liveRoots' = liveRoots,
    satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
    clTop' = clTop, clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
    clNextTask' = clNextTask, clPushed' = clPushed, clTaken' = clTaken,
    clDuplicateTaken' = clDuplicateTaken, clLostTask' = clLostTask,
  }

  action buggyPopWithoutDekkerFence = all {
    clTop + 1 == clBottom,
    val tid = clRing.get(clTop % clCap)
    all {
      clTop' = clTop + 1,
      clBottom' = clBottom - 1,
      clTaken' = clTaken.union(Set(tid)),
      clDuplicateTaken' = true,
      clLostTask' = clLostTask,
      clCap' = clCap, clRing' = clRing, clNextTask' = clNextTask, clPushed' = clPushed,
      majorPhase' = majorPhase, boxSlot' = boxSlot, boxCardDirty' = boxCardDirty,
      shaded' = shaded, swept' = swept, liveRoots' = liveRoots,
      satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
      pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
    }
  }

  action buggyStealWithoutCas = all {
    clTop < clBottom,
    val tid = clRing.get(clTop % clCap)
    all {
      clTop' = clTop,
      clTaken' = clTaken.union(Set(tid)),
      clDuplicateTaken' = true,
      clBottom' = clBottom, clCap' = clCap, clRing' = clRing,
      clNextTask' = clNextTask, clPushed' = clPushed, clLostTask' = clLostTask,
      majorPhase' = majorPhase, boxSlot' = boxSlot, boxCardDirty' = boxCardDirty,
      shaded' = shaded, swept' = swept, liveRoots' = liveRoots,
      satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
      pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
    }
  }

  action buggyResizeDropsWrappedItem = all {
    clBottom - clTop == clCap,
    clTop > 0,
    val nextCap = clCap * 2
    val tid = clNextTask
    all {
      clCap' = nextCap,
      clRing' = clRing.set(clBottom % nextCap, tid),
      clBottom' = clBottom + 1,
      clTop' = clTop,
      clNextTask' = tid + 1,
      clPushed' = clPushed.union(Set(tid)),
      clTaken' = clTaken,
      clDuplicateTaken' = clDuplicateTaken,
      clLostTask' = clLostTask,
      majorPhase' = majorPhase, boxSlot' = boxSlot, boxCardDirty' = boxCardDirty,
      shaded' = shaded, swept' = swept, liveRoots' = liveRoots,
      satbLostObject' = satbLostObject, youngLostInMinor' = youngLostInMinor,
      pairEpoch' = pairEpoch, pairCar' = pairCar, pairCdr' = pairCdr, pairTornObserved' = pairTornObserved,
    }
  }

  run happyEndToEndTest =
    init
      .then(startMajorMark)
      .then(atomicBoxExchange(4))
      .then(minorGcCheck)
      .then(remarkAndSweep)
      .then(atomicPairSet)
      .then(clPushBottom)
      .then(clPushBottom)
      .then(clSteal)
      .then(clPushBottom)
      .then(clPushBottom)
      .then(clSteal)
      .then(clPopBottom)
      .then(clPopBottom)
      .expect(inv_all and clPushed == clTaken and clCap == 4)

  run mutant1NonExchangeSetSkipsSatbKilledTest =
    init.then(startMajorMark).then(buggyNonAtomicSetSkipsSatb).then(remarkAndSweep).expect(not(inv_all))

  run mutant2AtomicCasSkipsCardBarrierKilledTest =
    init.then(buggyAtomicCasSkipsCardBarrier).then(minorGcCheck).expect(not(inv_all))

  run mutant3AtomicCasSkipsSatbKilledTest =
    init.then(startMajorMark).then(buggyAtomicCasSkipsSatb).then(remarkAndSweep).expect(not(inv_all))

  run mutant4TornAtomicPairKilledTest =
    init.then(buggyTornAtomicPair).expect(not(inv_all))

  run mutant5PopWithoutDekkerFenceKilledTest =
    init.then(clPushBottom).then(buggyPopWithoutDekkerFence).expect(not(inv_all))

  run mutant6StealWithoutCasKilledTest =
    init.then(clPushBottom).then(buggyStealWithoutCas).expect(not(inv_all))

  run mutant7ResizeDropsWrappedItemKilledTest =
    init
      .then(clPushBottom)
      .then(clSteal)
      .then(clPushBottom)
      .then(clPushBottom)
      .then(buggyResizeDropsWrappedItem)
      .then(clSteal)
      .then(clSteal)
      .expect(not(inv_all))
}
