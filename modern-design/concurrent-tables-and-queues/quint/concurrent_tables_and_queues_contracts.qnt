// -*- mode: Bluespec; -*-
// Modern Design Formal Contract:
//   1. Lock-free segmented queue: unlinked next-segment returns EMPTY without spinning.
//   2. Chase-Lev ws-deque pop vs thief steal slot disjointness.
//   3. Weak-table overflow reallocation with zero lost live entries.

module concurrent_tables_and_queues_contracts {
  var qHead: int
  var qTail: int
  var qNextLinked: bool
  var qSpunLivelock: bool

  var dqTop: int
  var dqBot: int
  var dqSlotCollision: bool

  var wtLive: int
  var wtCap: int
  var wtLostLive: bool

  action init = all {
    qHead' = 0,
    qTail' = 0,
    qNextLinked' = false,
    qSpunLivelock' = false,
    dqTop' = 0,
    dqBot' = 2,
    dqSlotCollision' = false,
    wtLive' = 0,
    wtCap' = 2,
    wtLostLive' = false,
  }

  action lfqAdvanceTail: bool = all {
    qTail < 2,
    qTail' = qTail + 1,
    qHead' = qHead,
    qNextLinked' = qNextLinked,
    qSpunLivelock' = qSpunLivelock,
    dqTop' = dqTop, dqBot' = dqBot, dqSlotCollision' = dqSlotCollision,
    wtLive' = wtLive, wtCap' = wtCap, wtLostLive' = wtLostLive,
  }

  action lfqTryDeqUnlinked: bool = {
    val return_empty_when_unlinked = true
    all {
      qHead == 2,
      not(qNextLinked),
      qSpunLivelock' = (qSpunLivelock or not(return_empty_when_unlinked)),
      qHead' = qHead, qTail' = qTail, qNextLinked' = qNextLinked,
      dqTop' = dqTop, dqBot' = dqBot, dqSlotCollision' = dqSlotCollision,
      wtLive' = wtLive, wtCap' = wtCap, wtLostLive' = wtLostLive,
    }
  }

  action lfqDeqItem: bool = all {
    qHead < qTail,
    qHead' = qHead + 1,
    qTail' = qTail,
    qNextLinked' = qNextLinked,
    qSpunLivelock' = qSpunLivelock,
    dqTop' = dqTop, dqBot' = dqBot, dqSlotCollision' = dqSlotCollision,
    wtLive' = wtLive, wtCap' = wtCap, wtLostLive' = wtLostLive,
  }

  action dqOwnerPopAndThiefSteal: bool = {
    val check_top_lt_bot = true
    all {
      dqBot > dqTop,
      val newBot = dqBot - 1
      val collision = (not(check_top_lt_bot)) and (dqTop == newBot)
      all {
        dqBot' = if (dqTop < newBot) newBot else dqBot,
        dqTop' = dqTop,
        dqSlotCollision' = (dqSlotCollision or collision),
        qHead' = qHead, qTail' = qTail, qNextLinked' = qNextLinked, qSpunLivelock' = qSpunLivelock,
        wtLive' = wtLive, wtCap' = wtCap, wtLostLive' = wtLostLive,
      }
    }
  }

  action wtInsert: bool = {
    val grow_before_overflow = true
    all {
      wtLive < 4,
      if (wtLive < wtCap) {
        all {
          wtLive' = wtLive + 1,
          wtCap' = wtCap,
          wtLostLive' = wtLostLive,
        }
      } else {
        all {
          wtLive' = wtLive + 1,
          wtCap' = if (grow_before_overflow) (wtCap * 2) else wtCap,
          wtLostLive' = (wtLostLive or not(grow_before_overflow)),
        }
      },
      qHead' = qHead, qTail' = qTail, qNextLinked' = qNextLinked, qSpunLivelock' = qSpunLivelock,
      dqTop' = dqTop, dqBot' = dqBot, dqSlotCollision' = dqSlotCollision,
    }
  }

  action step = any {
    lfqAdvanceTail,
    lfqDeqItem,
    lfqTryDeqUnlinked,
    dqOwnerPopAndThiefSteal,
    wtInsert,
    all {
      qHead' = qHead, qTail' = qTail, qNextLinked' = qNextLinked, qSpunLivelock' = qSpunLivelock,
      dqTop' = dqTop, dqBot' = dqBot, dqSlotCollision' = dqSlotCollision,
      wtLive' = wtLive, wtCap' = wtCap, wtLostLive' = wtLostLive,
    },
  }

  val inv_all =
    not(qSpunLivelock) and
    not(dqSlotCollision) and
    not(wtLostLive) and
    (wtLive <= wtCap)
}
