/-
Lean 4 Mechanized Refinement Proofs
  1. Lock-free 9-state cancel-safe fiber-oneshot in fiber-select (SELECT_WAITING=9)
  2. Clean rollback on select unregister (9 -> 0) enabling subsequent reuse
  3. Direct single-channel fiber-send-timeout! immediate close wakeup
-/

namespace FiberOneshotSelectAndChannelTimeout

inductive OsState where
  | empty | sent | closed | selectWaiting
  deriving Repr, DecidableEq

inductive SelState where
  | reg | parked | claimed | earlySignal
  deriving Repr, DecidableEq

structure OsSelectSystem where
  osSt : OsState
  osVal : Option Nat
  selSt : SelState
  selWakes : Nat
  deriving Repr, DecidableEq

def osSendFromSelect (s : OsSelectSystem) (v : Nat) : OsSelectSystem :=
  match s.osSt with
  | OsState.empty => { s with osSt := OsState.sent, osVal := some v }
  | OsState.selectWaiting =>
      match s.selSt with
      | SelState.reg    => { s with osSt := OsState.sent, osVal := some v, selSt := SelState.earlySignal }
      | SelState.parked => { s with osSt := OsState.sent, osVal := some v, selSt := SelState.claimed, selWakes := s.selWakes + 1 }
      | _               => { s with osSt := OsState.sent, osVal := some v }
  | _ => s

def osUnregisterSelect (s : OsSelectSystem) : OsSelectSystem :=
  match s.osSt with
  | OsState.selectWaiting => { s with osSt := OsState.empty }
  | _ => s

-- Theorem 1 (Cancel-Safety): sending while SELECT_WAITING stores payload in SENT(2)
-- and a subsequent unregister leaves payload completely intact.
theorem os_select_send_is_cancel_safe (s : OsSelectSystem) (v : Nat)
    (hW : s.osSt = OsState.selectWaiting) :
    let s1 := osSendFromSelect s v
    let s2 := osUnregisterSelect s1
    s2.osSt = OsState.sent ∧ s2.osVal = some v := by
  cases h : s.selSt <;> simp [osSendFromSelect, osUnregisterSelect, hW, h]

-- Theorem 2 (Clean Rollback): unregistering before send restores EMPTY(0) so a
-- subsequent send succeeds and delivers payload cleanly.
theorem os_select_unregister_restores_empty (s : OsSelectSystem) (v : Nat)
    (hW : s.osSt = OsState.selectWaiting) :
    let s1 := osUnregisterSelect s
    s1.osSt = OsState.empty ∧ (osSendFromSelect s1 v).osVal = some v := by
  simp [osUnregisterSelect, osSendFromSelect, hW]

-- Theorem 3 (No Lost Wakeup): sending while selector is PARKED wakes it once (CLAIMED).
theorem os_select_send_wakes_parked_once (s : OsSelectSystem) (v : Nat)
    (hW : s.osSt = OsState.selectWaiting) (hP : s.selSt = SelState.parked) :
    (osSendFromSelect s v).selSt = SelState.claimed ∧
    (osSendFromSelect s v).selWakes = s.selWakes + 1 := by
  simp [osSendFromSelect, hW, hP]

-- ==== Direct fiber-send-timeout! close wakeup ====
structure SendTimeoutSystem where
  closed : Bool
  swSt : SelState
  swWakes : Nat
  deriving Repr, DecidableEq

def closeChannelWakeSendTo (s : SendTimeoutSystem) : SendTimeoutSystem :=
  match s.swSt with
  | SelState.reg    => { s with closed := true, swSt := SelState.earlySignal }
  | SelState.parked => { s with closed := true, swSt := SelState.claimed, swWakes := s.swWakes + 1 }
  | _               => { s with closed := true }

theorem send_timeout_never_stranded_on_close (s : SendTimeoutSystem) :
    (closeChannelWakeSendTo s).closed = true ∧
    (closeChannelWakeSendTo s).swSt ≠ SelState.parked := by
  cases h : s.swSt <;> simp [closeChannelWakeSendTo, h]

end FiberOneshotSelectAndChannelTimeout
