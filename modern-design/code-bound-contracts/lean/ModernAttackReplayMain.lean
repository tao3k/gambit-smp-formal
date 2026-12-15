import LeanPoo.Verification.AdversarialSearch
import B3BackwardRefutation

/-!
  Live Language-Agnostic BackwardSearch Attack-Trace Replay Driver
  (`gambit-modern-replay`, powered by `LeanPoo` `5137b62` `runBackwardRefutationCheck`).

  Executes kernel-verified `backwardSearch` in Lean 4 on the hardened B3 system
  and on all 4 B3 mutant systems, exports each synthesized `AttackTrace` to
  universal JSON, and replays it LIVE against our compiled C runtime binary
  (`test_parker_worksteal --replay-attack <attack-trace.json>`) under `ProcessGuard`!
-/

open LeanPoo.Verification
open Gambit.ModernDesign.B3BackwardRefutation

private def runOneCheck
    (policy : GuardPolicy)
    (replayBin : String)
    (label probeId : String)
    (sys : BackwardSystem B3State B3Act)
    (badStates : List B3State)
    (expectRefuted : Bool) : IO Bool := do
  let (res, obs, _rss, logs) ←
    runBackwardRefutationCheck policy label probeId
      sys badStates 8 256
      encodeB3State encodeB3Act
      replayBin #["--replay-attack"] "live:b3-c10"
  for l in logs do
    IO.eprintln l
  let ok :=
    match res, expectRefuted with
    | .exhausted _, false => obs.observedRejected
    | .refuted _,   true  => obs.observedRejected
    | _,            _     => false
  let status := if ok then "PASS" else "FAIL"
  let kindStr := match res with
    | .exhausted n => s!"exhausted(visited={n})"
    | .refuted tr  => s!"refuted(len={tr.steps.length}, liveReplayRejected={obs.observedRejected})"
    | .budgetExceeded n => s!"budgetExceeded(visited={n})"
  IO.println s!"[LEANPOO-BACKWARD-REPLAY] {status} target={label} probe={probeId} result={kindStr}"
  pure ok

def main (args : List String) : IO UInt32 := do
  let replayBin :=
    match args with
    | "--replay-bin" :: p :: _ => p
    | p :: _                   => p
    | []                       => ""
  if replayBin.isEmpty then
    IO.eprintln "Usage: gambit-modern-replay --replay-bin <path-to-test_parker_worksteal>"
    return 2

  let policy : GuardPolicy := { timeoutMs := 30000, maxRssMb := 512 }
  let rootDir : System.FilePath := ⟨"."⟩

  -- 1. LeanPoo 4abf763 direct FilePath `.qnt` loader (`runDirectQuintSpecCheck`):
  --    loads real `.qnt` specs from disk (zero rewriting of Quint in Lean!)
  let qSpecs : List (String × String × String) :=
    [ ("b3-epoch-parker-arch", "modern-design/heterogeneous-parker-and-affinity/quint/epoch_parker_affinity_arch.qnt", "epoch_parker_affinity_arch"),
      ("b3-core-worksteal-arch", "modern-design/work-stealing/quint/core_btq_worksteal_arch.qnt", "core_btq_worksteal_arch"),
      ("b2-vm-registry", "modern-design/vm-registry-and-resize-transaction/quint/vm_registry.qnt", "vm_registry"),
      ("b2-vm-resize-tx", "modern-design/vm-registry-and-resize-transaction/quint/vm_resize_transaction.qnt", "vm_resize_transaction") ]
  let mut qAllOk := true
  for (tName, relPath, mainMod) in qSpecs do
    let (obs, _att, _rss, logs) ←
      runDirectQuintSpecCheck policy rootDir tName relPath mainMod [] "live:b3-c10"
    for l in logs do
      IO.eprintln l
    let ok := !obs.isEmpty && obs.all (fun o => o.satisfied "live:b3-c10")
    IO.println s!"[LEANPOO-DIRECT-QUINT] {if ok then "PASS" else "FAIL"} target={tName} file={relPath} checks={obs.length}"
    if !ok then
      qAllOk := false

  -- 2. LeanPoo 4abf763 kernel-verified BackwardSearch + live JSON AttackTrace replay:
  let r0 ← runOneCheck policy replayBin "b3-hardened" "backward:b3-hardened"
    (mkB3System none) allB3BadStates false
  let r1 ← runOneCheck policy replayBin "b3-skip-epoch" "backward:MUTANT_SKIP_EPOCH_RECHECK"
    (mkB3System (some .badSkipEpochCheck)) [badLostWakeupState] true
  let r2 ← runOneCheck policy replayBin "b3-shrink-drift" "backward:MUTANT_SHRINK_FORGOT_IDLE_DEC"
    (mkB3System (some .badShrinkForgotIdleDec)) [badIdleDriftState] true
  let r3 ← runOneCheck policy replayBin "b3-mask-false-neg" "backward:MUTANT_CLEAR_MASK_WHILE_NONEMPTY"
    (mkB3System (some .badClearMaskWhileNonEmpty)) [badMaskFalseNegState] true
  let r4 ← runOneCheck policy replayBin "b3-pinned-steal" "backward:MUTANT_STEAL_PINNED"
    (mkB3System (some .badStealPinned)) [badPinnedStolenState] true

  if qAllOk && r0 && r1 && r2 && r3 && r4 then
    IO.println "[LEANPOO-MODERN-TRIAD-ALL-PASS] 4/4 direct FilePath .qnt specs + 1 hardened exhaustion + 4/4 live JSON AttackTrace replays verified."
    return 0
  else
    IO.eprintln "[LEANPOO-MODERN-TRIAD-FAIL] one or more checks failed"
    return 1
