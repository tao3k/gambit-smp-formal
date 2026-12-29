// SPDX-License-Identifier: Apache-2.0 AND LGPL-2.1-or-later
//
// Scaled Exhaustive Quint/TLC + Deep Randomized Simulation Model for Two
// Coupled Gambit-SMP Runtime Protocols:
//   1. Minor-GC Mature Overflow Card-Chunk Scanning & Intrusive Weak-Table List
//      (`vendor/gambit/lib/_mem/generational.inc.c`: `scan_mature_section_overflow_cards`,
//       `scan_mature_card_list_with_state`;
//       `vendor/gambit/lib/_mem/object-scanning.inc.c`: `enqueue_reached_gc_hash_table`;
//       `vendor/gambit/lib/_mem/weak-tables.inc.c`: `process_gc_hash_tables`;
//       `vendor/gambit/lib/_mem/collection-round.inc.c`: `reached_gc_hash_tables` init).
//      Scaled geometry:
//        - 2 back-to-back minor GC rounds (`gcRound` 0 -> 1 -> 2) verifying full
//          re-entrancy of idle `body[___GCHASHTABLE_NEXT] == 0`.
//        - 3 overflow chunks (CHUNK_SIZE = 2, 6 dirty cards across TWO chunk
//          boundaries: 2|3 and 4|5!).
//        - 5 mature weak tables (`T1..T5`):
//            * T1 = [1, 6)   in dirty card 1
//            * T2 = [11, 15) in dirty card 2
//            * T3 = [17, 24) spanning chunk 0|1 boundary (dirty cards 2 & 3)
//            * T4 = [27, 44) mega 3-card spanning table touching dirty card 3,
//                            crossing CLEAN gap card 4 (omitted from dirty list),
//                            and ending in dirty card 5 (across chunk 1|2 boundary!)
//            * T5 = [57, 59) in dirty card 6
//        - Spanning clipped pointer vector V = [46, 56) across dirty cards 5 & 6.
//   2. True-SMP Serial-Number Bijection Registry
//      (`vendor/gambit/lib/_system/serial.scm`: `##object->serial-number`,
//       `##serial-number->object`, `##serial-number-lock`).
//      Scaled concurrency:
//        - Up to 3 concurrent SMP processors (`PROCS = 1..3`) in exhaustive TLC
//          (`initSerialScaled`), assigning serial numbers to 3 distinct objects
//          including `OBJ_FALSE = 1` (Scheme `#f`), cyclic counter wrap-around
//          (`SN_MAX = 4`, wraps `4 -> 1`), recoverable OOM during forward-table
//          resize with reverse-table rollback, and STW GC barrier coordination.
//
// Red-Team fault-injected negative controls (TLC MUST falsify `safe` on ALL 10):
//   1. `initBug_OverflowResetsLastScannedEnd`     : real Gambit bug (cards[63]/cards[64]
//                                                    resets lastScannedEnd=0, unguarded push
//                                                    -> self-loop severs reached chain ->
//                                                    orphaned NEXT + dangling from-space refs).
//   2. `initBug_OverflowResetsWithIdempotentOnly` : resets lastScannedEnd=0 even with CAS
//                                                    sentinel -> duplicate scan of spanning
//                                                    ___sWEAK object (wills/hash tables).
//   3. `initBug_UnguardedDuplicateEnqueue`        : duplicate enqueue without CAS(0->head)
//                                                    -> severs reached chain & dangling ref.
//   4. `initBug_ZeroSentinelConflation`           : LIST_END=0 conflated with idle NEXT=0
//                                                    -> tail table re-enqueues, creating cycle
//                                                    & duplicate cleanup in process_gc_hash_tables.
//   5. `initBug_ClippedVectorSetsLastScannedEnd`  : updates lastScannedEnd on spanning vector
//                                                    -> misses second dirty card of vector.
//   6. `initBug_UnsynchronizedSerialAssign`       : real serial.scm SMP bug (no lock) ->
//                                                    duplicate serial numbers & shared mismatch.
//   7. `initBug_SerialPublishesForwardFirst`      : writes t1 before t2 (or skips OOM t2
//                                                    rollback) -> breaks bijection / reverse ref.
//   8. `initBug_SerialOomLeaksLock`               : OOM inside table-resize leaks lock.
//   9. `initBug_SerialSpinBlocksStwGc`            : waiter spins with interrupts disabled
//                                                    while lock holder awaits STW GC barrier.
//  10. `initBug_SerialFalseOccupancy`             : real latent bug in old serial.scm:
//                                                    `(if (##table-ref t2 n+1 #f) ...)` treats
//                                                    `#f` (OBJ_FALSE) as an empty slot on wrap!

module weak_table_overflow_and_serial_smp {
  // -------------------------------------------------------------------------
  // Part A constants: 6 dirty slots across 3 chunks (boundaries 2|3 and 4|5)
  //   Slot 1 -> card 1 [0,10):   T1=[1,6)
  //   Slot 2 -> card 2 [10,20):  T2=[11,15), T3=[17,24)
  //   --- chunk 0 | chunk 1 boundary ---
  //   Slot 3 -> card 3 [20,30):  T3=[17,24), T4=[27,44)
  //   (card 4 [30,40) is CLEAN — middle of mega table T4!)
  //   Slot 4 -> card 5 [40,50):  T4=[27,44), V=[46,56)   (card index 4 in dirty list)
  //   --- chunk 1 | chunk 2 boundary ---
  //   Slot 5 -> card 6 [50,60):  V=[46,56), T5=[57,59)
  //   Slot 6 -> card 7 [60,70):  tail of T5=[57,64)      (T5 spans chunk 2 card 6|7!)
  // -------------------------------------------------------------------------
  pure val TABLES: Set[int] = Set(1, 2, 3, 4, 5)
  pure val IDLE_NEXT: int = 0
  pure val VALID_END_SENTINEL: int = -1   // models ___FAL (___tSPECIAL, disjoint from 0 & aligned body*)
  pure val MAX_GC_ROUNDS: int = 2         // 2 consecutive minor GCs verify multi-round NEXT==0 re-entrancy

  pure def tblLo(t: int): int =
    if (t == 1) 1
    else if (t == 2) 11
    else if (t == 3) 17
    else if (t == 4) 27
    else 57

  pure def tblHi(t: int): int =
    if (t == 1) 6
    else if (t == 2) 15
    else if (t == 3) 24
    else if (t == 4) 44
    else 64

  // Dirty card slots 1..6 (cards 1, 2, 3, [clean 4 skipped!], 5, 6, 7)
  pure def tablesInDirtySlot(slot: int): List[int] =
    if (slot == 1) [1]
    else if (slot == 2) [2, 3]
    else if (slot == 3) [3, 4]
    else if (slot == 4) [4]      // dirty card 5: tail of T4 across clean card 4!
    else if (slot == 5) [5]      // dirty card 6: head of T5
    else if (slot == 6) [5]      // dirty card 7: tail of T5
    else []

  // -------------------------------------------------------------------------
  // Part B constants: up to 3 concurrent SMP procs, 3 objects (1 == #f!),
  //                   cyclic fixnum counter SN in 1..4 (wraps 4 -> 1!).
  // -------------------------------------------------------------------------
  pure val ALL_PROCS: Set[int] = Set(1, 2, 3)
  pure val OBJS: Set[int] = Set(1, 2, 3)
  pure val OBJ_FALSE: int = 1             // models Scheme `#f` stored inside t2!
  pure val SNS: Set[int] = Set(1, 2, 3, 4)
  pure val SN_MAX: int = 4
  pure val NONE: int = 0

  type GcPhase = str      // "IDLE" | "SCAN" | "CLEANUP" | "DONE"
  type ProcPc = str       // "READY" | "SPIN" | "LOCKED_CHECK" | "LOCKED_T2" | "LOCKED_RESIZE_GC" | "LOCKED_T1" | "DONE" | "OOM_ABORT"

  type FaultCfg = {
    resetCursorAtChunk: bool,
    unguardedEnqueue: bool,
    injectExtraDupPush: bool,
    zeroSentinel: bool,
    clippedVecUpdatesCursor: bool,
    noSerialLock: bool,
    forwardBeforeReverse: bool,
    oomLeaksLock: bool,
    spinBlocksStwGc: bool,
    falseOccupancyBug: bool,
    enableGc: bool,
    enableSerial: bool,
    activeProcs: int,     // 2 for joint exhaustive TLC, 3 for scaled serial exhaustive TLC & sim
    maxGcRounds: int,
    seedFalseWrap: bool,  // pre-bind OBJ_FALSE (#f) -> sn=1 with lastSn=SN_MAX to exercise wrap-around
  }

  type State = {
    // --- GC overflow card scanning & intrusive weak-table list ---
    gcPhase: GcPhase,
    gcRound: int,                  // 0 .. maxGcRounds
    nextSlot: int,                 // 1..7 (slots 1..2=chunk0, 3..4=chunk1, 5..6=chunk2)
    cardSubIdx: int,
    lastScannedEnd: int,
    reachedHead: int,
    tblNext: int -> int,
    tblScanCount: int -> int,
    tblRefGen: int -> int,         // equals gcRound once cleaned up!
    tblProcessed: int -> bool,
    cleanupCurr: int,
    vecSlot4Scanned: bool,         // V in dirty card 5 (slot 4, chunk 1)
    vecSlot5Scanned: bool,         // V in dirty card 6 (slot 5, chunk 2!)
    dupInjected: bool,
    chainSevered: bool,
    duplicateWeakScan: bool,
    duplicateCleanup: bool,

    // --- True-SMP serial-number registry ---
    serialLock: int,
    lastSn: int,                   // cyclic 1..SN_MAX (starts at 0 or SN_MAX)
    t1: int -> int,                // obj -> sn (0 = absent)
    t2: int -> int,                // sn -> obj (0 = absent)
    procPc: int -> ProcPc,
    procTargetObj: int -> int,
    procDraftSn: int -> int,
    procResultSn: int -> int,
    stwGcRequestedBy: int,
    stwGcDeadlocked: bool,
    oomCount: int,
    reverseMissObserved: bool,
    falseOverwritten: bool,

    cfg: FaultCfg,
  }

  var st: State

  pure def listEnd(cfg: FaultCfg): int =
    if (cfg.zeroSentinel) 0 else VALID_END_SENTINEL

  pure def activeProcSet(cfg: FaultCfg): Set[int] =
    if (cfg.activeProcs >= 3) Set(1, 2, 3) else Set(1, 2)

  pure def nextWrappedSn(n: int): int =
    if (n >= SN_MAX) 1 else n + 1

  pure def mkInit(cfg: FaultCfg): State = {
    gcPhase: if (cfg.enableGc) "IDLE" else "DONE",
    gcRound: 0,
    nextSlot: 1,
    cardSubIdx: 0,
    lastScannedEnd: 0,
    reachedHead: listEnd(cfg),
    tblNext: TABLES.mapBy(_ => IDLE_NEXT),
    tblScanCount: TABLES.mapBy(_ => 0),
    tblRefGen: TABLES.mapBy(_ => 0),
    tblProcessed: TABLES.mapBy(_ => not(cfg.enableGc)),
    cleanupCurr: listEnd(cfg),
    vecSlot4Scanned: not(cfg.enableGc),
    vecSlot5Scanned: not(cfg.enableGc),
    dupInjected: false,
    chainSevered: false,
    duplicateWeakScan: false,
    duplicateCleanup: false,

    serialLock: 0,
    lastSn: if (cfg.seedFalseWrap) SN_MAX else 0,
    t1: if (cfg.seedFalseWrap) Map(1 -> 1, 2 -> NONE, 3 -> NONE) else OBJS.mapBy(_ => NONE),
    t2: if (cfg.seedFalseWrap) Map(1 -> OBJ_FALSE, 2 -> NONE, 3 -> NONE, 4 -> NONE) else SNS.mapBy(_ => NONE),
    procPc: ALL_PROCS.mapBy(p => if (cfg.enableSerial and p <= cfg.activeProcs) "READY" else "DONE"),
    procTargetObj: ALL_PROCS.mapBy(_ => 2),
    procDraftSn: ALL_PROCS.mapBy(_ => NONE),
    procResultSn: ALL_PROCS.mapBy(_ => NONE),
    stwGcRequestedBy: 0,
    stwGcDeadlocked: false,
    oomCount: 0,
    reverseMissObserved: false,
    falseOverwritten: false,

    cfg: cfg,
  }

  pure def nominalCfg: FaultCfg = {
    resetCursorAtChunk: false,
    unguardedEnqueue: false,
    injectExtraDupPush: false,
    zeroSentinel: false,
    clippedVecUpdatesCursor: false,
    noSerialLock: false,
    forwardBeforeReverse: false,
    oomLeaksLock: false,
    spinBlocksStwGc: false,
    falseOccupancyBug: false,
    enableGc: true,
    enableSerial: true,
    activeProcs: 2,
    maxGcRounds: 2,
    seedFalseWrap: true,
  }

  // Bounded 6-hop traversal suffices for 5 tables
  pure def reachableFrom(hd: int, nxt: int -> int, endVal: int): Set[int] = {
    val s0 = if (hd.in(TABLES)) Set(hd) else Set()
    val h1 = if (hd.in(TABLES)) nxt.get(hd) else endVal
    val s1 = if (h1.in(TABLES)) s0.union(Set(h1)) else s0
    val h2 = if (h1.in(TABLES) and not(h1.in(s0))) nxt.get(h1) else endVal
    val s2 = if (h2.in(TABLES)) s1.union(Set(h2)) else s1
    val h3 = if (h2.in(TABLES) and not(h2.in(s1))) nxt.get(h2) else endVal
    val s3 = if (h3.in(TABLES)) s2.union(Set(h3)) else s2
    val h4 = if (h3.in(TABLES) and not(h3.in(s2))) nxt.get(h3) else endVal
    val s4 = if (h4.in(TABLES)) s3.union(Set(h4)) else s3
    val h5 = if (h4.in(TABLES) and not(h4.in(s3))) nxt.get(h4) else endVal
    if (h5.in(TABLES)) s4.union(Set(h5)) else s4
  }

  pure def doEnqueue(cur: State, t: int): State = {
    val endVal = listEnd(cur.cfg)
    val prevReach = reachableFrom(cur.reachedHead, cur.tblNext, endVal)
    val canPush =
      if (cur.cfg.unguardedEnqueue) true
      else cur.tblNext.get(t) == IDLE_NEXT
    if (canPush) {
      val newNext = cur.tblNext.set(t, cur.reachedHead)
      val newHead = t
      val newReach = reachableFrom(newHead, newNext, endVal)
      val lostOrCycled = not(prevReach.subseteq(newReach)) or t.in(prevReach)
      { ...cur,
        tblNext: newNext,
        reachedHead: newHead,
        chainSevered: cur.chainSevered or lostOrCycled,
      }
    } else {
      cur
    }
  }

  // -------------------------------------------------------------------------
  // Part A Actions: Multi-round, 3-chunk (6-dirty-card) Minor-GC Overflow Scan
  // -------------------------------------------------------------------------
  action gcStartMinorOverflow = all {
    st.cfg.enableGc,
    st.gcPhase == "IDLE",
    st.gcRound < st.cfg.maxGcRounds,
    st' = { ...st,
      gcPhase: "SCAN",
      gcRound: st.gcRound + 1,
      nextSlot: 1,
      cardSubIdx: 0,
      lastScannedEnd: 0,
      reachedHead: listEnd(st.cfg),
      tblScanCount: TABLES.mapBy(_ => 0),
      tblProcessed: TABLES.mapBy(_ => false),
      vecSlot4Scanned: false,
      vecSlot5Scanned: false,
      dupInjected: false,
    },
  }

  action gcScanNextTableInCard = all {
    st.gcPhase == "SCAN",
    st.nextSlot <= 6,
    st.cardSubIdx < tablesInDirtySlot(st.nextSlot).length(),
    val t = tablesInDirtySlot(st.nextSlot)[st.cardSubIdx]
    val skip = tblLo(t) < st.lastScannedEnd
    val afterScan =
      if (skip) st
      else {
        val cnt = st.tblScanCount.get(t) + 1
        val st1 = { ...st,
          lastScannedEnd: tblHi(t),
          tblScanCount: st.tblScanCount.set(t, cnt),
          duplicateWeakScan: st.duplicateWeakScan or (cnt > 1),
        }
        doEnqueue(st1, t)
      }
    st' = { ...afterScan, cardSubIdx: st.cardSubIdx + 1 },
  }

  action gcFinishCard = all {
    st.gcPhase == "SCAN",
    st.nextSlot <= 6,
    st.cardSubIdx == tablesInDirtySlot(st.nextSlot).length(),
    val sl = st.nextSlot
    // Clipped spanning vector V=[46,56) crosses chunk 1|2 boundary (dirty slots 4 & 5)!
    val v4 = st.vecSlot4Scanned or (sl == 4 and (not(st.cfg.clippedVecUpdatesCursor) or 46 >= st.lastScannedEnd))
    val v5 = st.vecSlot5Scanned or (sl == 5 and (not(st.cfg.clippedVecUpdatesCursor) or 46 >= st.lastScannedEnd))
    val cursorAfterVec =
      if (st.cfg.clippedVecUpdatesCursor and sl == 4) 56
      else st.lastScannedEnd
    val nextSl = sl + 1
    // TWO chunk boundaries: slot 2->3 (chunk 0|1) AND slot 4->5 (chunk 1|2)!
    val hitBoundary = (nextSl == 3 or nextSl == 5)
    val cursorAfterChunk =
      if (hitBoundary and st.cfg.resetCursorAtChunk) 0
      else cursorAfterVec
    st' = { ...st,
      nextSlot: nextSl,
      cardSubIdx: 0,
      lastScannedEnd: cursorAfterChunk,
      vecSlot4Scanned: v4,
      vecSlot5Scanned: v5,
    },
  }

  action gcInjectAdversarialDupEnqueue = all {
    st.gcPhase == "SCAN",
    st.nextSlot == 7,
    not(st.dupInjected),
    st.cfg.injectExtraDupPush or st.cfg.zeroSentinel,
    nondet t = TABLES.oneOf()
    all {
      st.tblScanCount.get(t) >= 1,
      val after = doEnqueue(st, t)
      st' = { ...after, dupInjected: true },
    },
  }

  action gcEnterCleanup = all {
    st.gcPhase == "SCAN",
    st.nextSlot == 7,
    (not(st.cfg.injectExtraDupPush) and not(st.cfg.zeroSentinel)) or st.dupInjected,
    st' = { ...st,
      gcPhase: "CLEANUP",
      cleanupCurr: st.reachedHead,
      reachedHead: listEnd(st.cfg),
    },
  }

  action gcCleanupStep = all {
    st.gcPhase == "CLEANUP",
    val endVal = listEnd(st.cfg)
    if (st.cleanupCurr == endVal or not(st.cleanupCurr.in(TABLES))) {
      st' = { ...st, gcPhase: if (st.gcRound < st.cfg.maxGcRounds) "IDLE" else "DONE" }
    } else {
      val c = st.cleanupCurr
      val nxt = st.tblNext.get(c)
      val wasDone = st.tblProcessed.get(c)
      st' = { ...st,
        tblNext: st.tblNext.set(c, IDLE_NEXT),
        tblRefGen: st.tblRefGen.set(c, st.gcRound),
        tblProcessed: st.tblProcessed.set(c, true),
        duplicateCleanup: st.duplicateCleanup or wasDone,
        cleanupCurr: nxt,
      }
    },
  }

  // -------------------------------------------------------------------------
  // Part B Actions: True-SMP ##object->serial-number with wrap-around & #f
  // -------------------------------------------------------------------------
  action serialStart(p: int, o: int): bool = all {
    st.cfg.enableSerial,
    p <= st.cfg.activeProcs,
    st.procPc.get(p) == "READY",
    st' = { ...st,
      procTargetObj: st.procTargetObj.set(p, o),
      procPc: st.procPc.set(p, if (st.cfg.noSerialLock) "LOCKED_CHECK" else "SPIN"),
    },
  }

  action serialAcquireLock(p: int): bool = all {
    st.procPc.get(p) == "SPIN",
    st.serialLock == 0,
    st' = { ...st,
      serialLock: p,
      procPc: st.procPc.set(p, "LOCKED_CHECK"),
    },
  }

  action serialStwGcSync(p: int): bool = all {
    st.procPc.get(p) == "LOCKED_RESIZE_GC",
    st.stwGcRequestedBy == p,
    val otherBlocked = activeProcSet(st.cfg).exists(q =>
      q != p and st.procPc.get(q) == "SPIN" and st.cfg.spinBlocksStwGc)
    if (otherBlocked) {
      st' = { ...st, stwGcDeadlocked: true }
    } else {
      st' = { ...st,
        stwGcRequestedBy: 0,
        procPc: st.procPc.set(p, "LOCKED_T1"),
      }
    },
  }

  action serialCheckAndDraft(p: int): bool = all {
    st.procPc.get(p) == "LOCKED_CHECK",
    val o = st.procTargetObj.get(p)
    val existing = st.t1.get(o)
    if (existing != NONE) {
      st' = { ...st,
        procResultSn: st.procResultSn.set(p, existing),
        serialLock: if (st.serialLock == p) 0 else st.serialLock,
        procPc: st.procPc.set(p, "DONE"),
      }
    } else {
      val cand = nextWrappedSn(st.lastSn)
      val occVal = st.t2.get(cand)
      // Bug #10 (old serial.scm): truthy check treated OBJ_FALSE (#f) as unoccupied!
      val appearsOccupied =
        if (st.cfg.falseOccupancyBug) (occVal != NONE and occVal != OBJ_FALSE)
        else (occVal != NONE)
      if (appearsOccupied) {
        // Skip occupied slot and loop (advance lastSn)
        st' = { ...st, lastSn: cand }
      } else {
        st' = { ...st,
          lastSn: cand,
          procDraftSn: st.procDraftSn.set(p, cand),
          procPc: st.procPc.set(p, "LOCKED_T2"),
        }
      }
    },
  }

  action serialWriteFirstTable(p: int): bool = all {
    st.procPc.get(p) == "LOCKED_T2",
    val o = st.procTargetObj.get(p)
    val sn = st.procDraftSn.get(p)
    if (st.cfg.forwardBeforeReverse) {
      st' = { ...st,
        t1: st.t1.set(o, sn),
        procPc: st.procPc.set(p, "LOCKED_T1"),
      }
    } else {
      val clobberedFalse = (st.t2.get(sn) == OBJ_FALSE and o != OBJ_FALSE)
      st' = { ...st,
        t2: st.t2.set(sn, o),
        falseOverwritten: st.falseOverwritten or clobberedFalse,
        procPc: st.procPc.set(p, "LOCKED_RESIZE_GC"),
        stwGcRequestedBy: p,
      }
    },
  }

  action serialObserveReverse = {
    nondet o = OBJS.oneOf()
    val sn = st.t1.get(o)
    all {
      st.cfg.enableSerial,
      sn != NONE,
      val rev = st.t2.get(sn)
      st' = { ...st, reverseMissObserved: st.reverseMissObserved or (rev != o) },
    }
  }

  action serialWriteSecondTableOk(p: int): bool = all {
    st.procPc.get(p) == "LOCKED_T1",
    val o = st.procTargetObj.get(p)
    val sn = st.procDraftSn.get(p)
    val clobberedFalse = (st.cfg.forwardBeforeReverse and st.t2.get(sn) == OBJ_FALSE and o != OBJ_FALSE)
    val stWritten =
      if (st.cfg.forwardBeforeReverse) { ...st, t2: st.t2.set(sn, o) }
      else { ...st, t1: st.t1.set(o, sn) }
    st' = { ...stWritten,
      falseOverwritten: st.falseOverwritten or clobberedFalse,
      procResultSn: st.procResultSn.set(p, sn),
      serialLock: if (st.serialLock == p) 0 else st.serialLock,
      procPc: st.procPc.set(p, "DONE"),
    },
  }

  action serialWriteSecondTableOom(p: int): bool = all {
    st.procPc.get(p) == "LOCKED_T1",
    st.oomCount == 0,
    not(st.cfg.noSerialLock),
    val sn = st.procDraftSn.get(p)
    val rolledT2 = if (st.cfg.forwardBeforeReverse) st.t2 else st.t2.set(sn, NONE)
    val nextLock = if (st.cfg.oomLeaksLock) st.serialLock else 0
    st' = { ...st,
      t2: rolledT2,
      serialLock: nextLock,
      oomCount: 1,
      procPc: st.procPc.set(p, "OOM_ABORT"),
    },
  }

  action step = any {
    gcStartMinorOverflow,
    gcScanNextTableInCard,
    gcFinishCard,
    gcInjectAdversarialDupEnqueue,
    gcEnterCleanup,
    gcCleanupStep,
    nondet p = ALL_PROCS.oneOf()
    nondet o = OBJS.oneOf()
    any {
      serialStart(p, o),
      serialAcquireLock(p),
      serialStwGcSync(p),
      serialCheckAndDraft(p),
      serialWriteFirstTable(p),
      serialWriteSecondTableOk(p),
      serialWriteSecondTableOom(p),
    },
    serialObserveReverse,
    all {
      st.gcPhase == "DONE",
      ALL_PROCS.forall(p => st.procPc.get(p) == "DONE" or st.procPc.get(p) == "OOM_ABORT"),
      st' = st,
    },
  }

  // -------------------------------------------------------------------------
  // Safety Invariants (11 obligations)
  // -------------------------------------------------------------------------
  val inv_NoDuplicateWeakScan: bool = not(st.duplicateWeakScan)
  val inv_NoReachedChainCycleOrSever: bool = not(st.chainSevered)
  val inv_NoDuplicateCleanup: bool = not(st.duplicateCleanup)

  val inv_NoOrphanedNextPointerBetweenRounds: bool =
    (st.gcPhase == "IDLE" or st.gcPhase == "DONE") implies
      TABLES.forall(t => st.tblNext.get(t) == IDLE_NEXT)

  val inv_NoDanglingWeakRefPostRound: bool =
    (st.cfg.enableGc and st.gcRound > 0 and (st.gcPhase == "IDLE" or st.gcPhase == "DONE")) implies
      TABLES.forall(t => st.tblProcessed.get(t) and st.tblRefGen.get(t) == st.gcRound)

  val inv_ClippedVectorStillScansAcrossChunkBoundary: bool =
    (st.cfg.enableGc and (st.gcPhase == "CLEANUP" or (st.gcRound > 0 and (st.gcPhase == "IDLE" or st.gcPhase == "DONE")))) implies
      (st.vecSlot4Scanned and st.vecSlot5Scanned)

  val inv_SerialUniquePerObject: bool =
    activeProcSet(st.cfg).forall(p => activeProcSet(st.cfg).forall(q =>
      (st.procPc.get(p) == "DONE" and st.procPc.get(q) == "DONE" and
       st.procResultSn.get(p) != NONE and st.procResultSn.get(q) != NONE) implies (
        (st.procTargetObj.get(p) == st.procTargetObj.get(q) implies st.procResultSn.get(p) == st.procResultSn.get(q)) and
        (st.procTargetObj.get(p) != st.procTargetObj.get(q) implies st.procResultSn.get(p) != st.procResultSn.get(q))
      )
    ))

  val inv_SerialBijectionQuiescent: bool =
    (st.serialLock == 0 and activeProcSet(st.cfg).forall(p =>
      st.procPc.get(p).in(Set("READY", "SPIN", "DONE", "OOM_ABORT")))) implies (
      OBJS.forall(o => st.t1.get(o) == NONE or st.t2.get(st.t1.get(o)) == o) and
      SNS.forall(sn => st.t2.get(sn) == NONE or st.t1.get(st.t2.get(sn)) == sn)
    )

  val inv_SerialReverseDefinedForPublished: bool = not(st.reverseMissObserved)
  val inv_NoOomLockLeak: bool =
    activeProcSet(st.cfg).forall(p => st.procPc.get(p) == "OOM_ABORT" implies st.serialLock != p)
  val inv_NoStwGcDeadlock: bool = not(st.stwGcDeadlocked)
  val inv_FalseBindingNeverClobbered: bool = not(st.falseOverwritten)

  val safe: bool = and {
    inv_NoDuplicateWeakScan,
    inv_NoReachedChainCycleOrSever,
    inv_NoDuplicateCleanup,
    inv_NoOrphanedNextPointerBetweenRounds,
    inv_NoDanglingWeakRefPostRound,
    inv_ClippedVectorStillScansAcrossChunkBoundary,
    inv_SerialUniquePerObject,
    inv_SerialBijectionQuiescent,
    inv_SerialReverseDefinedForPublished,
    inv_NoOomLockLeak,
    inv_NoStwGcDeadlock,
    inv_FalseBindingNeverClobbered,
  }

  val invAll: bool = safe

  // Nominal initial states (joint + scaled 3-proc exhaustive + 2-round/3-chunk/5-table exhaustive)
  action init = { st' = mkInit({ ...nominalCfg, maxGcRounds: 1 }) }
  action initGcScaled = { st' = mkInit({ ...nominalCfg, enableSerial: false, maxGcRounds: 2 }) }
  action initSerialScaled = { st' = mkInit({ ...nominalCfg, enableGc: false, activeProcs: 3 }) }
  action initJointScaledSim = { st' = mkInit({ ...nominalCfg, activeProcs: 3, maxGcRounds: 2 }) }

  // 10 Red-Team fault-injected negative controls (each MUST violate `safe` in TLC)
  action initBug_OverflowResetsLastScannedEnd = {
    st' = mkInit({ ...nominalCfg, enableSerial: false, maxGcRounds: 2, resetCursorAtChunk: true, unguardedEnqueue: true })
  }
  action initBug_OverflowResetsWithIdempotentOnly = {
    st' = mkInit({ ...nominalCfg, enableSerial: false, maxGcRounds: 2, resetCursorAtChunk: true })
  }
  action initBug_UnguardedDuplicateEnqueue = {
    st' = mkInit({ ...nominalCfg, enableSerial: false, maxGcRounds: 1, unguardedEnqueue: true, injectExtraDupPush: true })
  }
  action initBug_ZeroSentinelConflation = {
    st' = mkInit({ ...nominalCfg, enableSerial: false, maxGcRounds: 1, zeroSentinel: true })
  }
  action initBug_ClippedVectorSetsLastScannedEnd = {
    st' = mkInit({ ...nominalCfg, enableSerial: false, maxGcRounds: 1, clippedVecUpdatesCursor: true })
  }
  action initBug_UnsynchronizedSerialAssign = {
    st' = mkInit({ ...nominalCfg, enableGc: false, activeProcs: 3, noSerialLock: true })
  }
  action initBug_SerialPublishesForwardFirst = {
    st' = mkInit({ ...nominalCfg, enableGc: false, activeProcs: 2, forwardBeforeReverse: true })
  }
  action initBug_SerialOomLeaksLock = {
    st' = mkInit({ ...nominalCfg, enableGc: false, activeProcs: 2, oomLeaksLock: true })
  }
  action initBug_SerialSpinBlocksStwGc = {
    st' = mkInit({ ...nominalCfg, enableGc: false, activeProcs: 2, spinBlocksStwGc: true })
  }
  action initBug_SerialFalseOccupancy = {
    st' = mkInit({ ...nominalCfg, enableGc: false, activeProcs: 2, falseOccupancyBug: true })
  }
}
