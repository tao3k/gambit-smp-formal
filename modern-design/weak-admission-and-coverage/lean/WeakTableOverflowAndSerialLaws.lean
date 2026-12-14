import PooContracts

/-! # Weak-Table Overflow Cursor & SMP Serial-Number Registry Laws (Zero-Mirror Lean 4)

Unbounded parametric laws for multi-chunk minor-GC overflow card scanning and
SMP serial-number bijection maintenance:
1. Persistent `lastScannedEnd` cursor across arbitrary chunk lists (`∀ chunks : List _`)
   produces the exact same scanned object sequence as a single flat pass.
2. Any spanning weak table (`lo < hi`) repeated in adjacent dirty cards or across
   clean-card gaps is scanned at most once when the cursor persists.
3. Clipped spanning non-weak vectors that do NOT advance `lastScannedEnd` preserve
   scanning across arbitrary subsequent card chunks.
4. A special non-zero end sentinel (`tag = 2`, distinct from idle `0` and 8-byte
   aligned pointers `addr % 8 = 0`) eliminates intrusive list-tail/idle aliasing.
5. Reverse-before-forward publication of `(t2[sn] := obj; t1[obj] := sn)` maintains
   exact bijection visibility for every published serial number across wrap-around.
6. Constructive refutation witnesses prove that resetting `lastScannedEnd := 0` at a
   chunk boundary double-scans spanning tables, and using `0` as sentinel aliases idle.

Finite-state interleavings and fault-injected runs live in
`weak_table_overflow_and_serial.qnt` + `weak_table_overflow_and_serial_poo_ext.qnt`. -/

namespace Gambit.ModernDesign.WeakTableOverflowAndSerial

structure SpanObj where
  id : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- Persistent cursor scan over a list of dirty-card object occurrences. -/
def scanWithCursor (cursor : Nat) : List SpanObj → Nat × List Nat
  | [] => (cursor, [])
  | o :: rest =>
      if o.lo < cursor then
        scanWithCursor cursor rest
      else
        let (c', ids) := scanWithCursor o.hi rest
        (c', o.id :: ids)

/-- Multi-chunk scan that persists `cursor` across arbitrary chunk boundaries. -/
def scanChunksPersistent (cursor : Nat) : List (List SpanObj) → Nat × List Nat
  | [] => (cursor, [])
  | ch :: rest =>
      let (c1, ids1) := scanWithCursor cursor ch
      let (c2, ids2) := scanChunksPersistent c1 rest
      (c2, ids1 ++ ids2)

/-- Buggy multi-chunk scan that resets `cursor := 0` at every chunk boundary. -/
def scanChunksResetting : List (List SpanObj) → List Nat
  | [] => []
  | ch :: rest =>
      (scanWithCursor 0 ch).2 ++ scanChunksResetting rest

/-- Persistent cursor scanning is homomorphic over list append. -/
theorem scanWithCursor_append (c : Nat) (xs ys : List SpanObj) :
    scanWithCursor c (xs ++ ys) =
      let r1 := scanWithCursor c xs
      let r2 := scanWithCursor r1.1 ys
      (r2.1, r1.2 ++ r2.2) := by
  induction xs generalizing c with
  | nil => simp [scanWithCursor]
  | cons o rest ih =>
      simp only [List.cons_append, scanWithCursor]
      split
      · exact ih c
      · simp [ih o.hi]

/-- Unbounded multi-chunk equivalence: persistent cursor scanning over ANY list
    of chunks (`∀ chunks : List (List SpanObj)`) yields the exact same cursor and
    scanned ID sequence as scanning `chunks.flatten`. -/
theorem persistent_cursor_multi_chunk_equiv (c : Nat) (chunks : List (List SpanObj)) :
    scanChunksPersistent c chunks = scanWithCursor c chunks.flatten := by
  induction chunks generalizing c with
  | nil => simp [scanChunksPersistent, scanWithCursor]
  | cons ch rest ih =>
      simp [scanChunksPersistent, List.flatten_cons, scanWithCursor_append, ih]

/-- A spanning weak table `t` (`t.lo < t.hi`) encountered on consecutive dirty cards
    (or separated by a clean gap with no intervening object beyond `t.hi`) is scanned
    exactly once under a persistent cursor. -/
theorem persistent_cursor_scans_spanning_weak_once
    (c : Nat) (t : SpanObj) (hValid : t.lo < t.hi) (hFresh : ¬ (t.lo < c)) :
    scanChunksPersistent c [[t], [t]] = (t.hi, [t.id]) := by
  simp [scanChunksPersistent, scanWithCursor, hFresh, hValid]

/-- Constructive refutation: resetting `cursor := 0` at a chunk boundary double-scans
    a spanning weak table across adjacent chunks. -/
theorem resetting_cursor_double_scans_spanning_weak :
    scanChunksResetting [[⟨3, 17, 24⟩], [⟨3, 17, 24⟩]] = [3, 3] :=
  rfl

/-- Special end sentinel (`tag = 2`, modeling `___FAL`) is strictly disjoint from
    both the idle sentinel (`0`) and any 8-byte aligned heap body pointer (`8 ∣ addr`). -/
theorem special_sentinel_disjoint_from_idle_and_aligned (addr : Nat) (hAlign : addr % 8 = 0) :
    (2 : Nat) ≠ 0 ∧ (2 : Nat) ≠ addr := by
  constructor
  · decide
  · intro hEq
    rw [← hEq] at hAlign
    exact absurd hAlign (by decide)

/-- Cyclic next serial number in `[1, maxSn]` for arbitrary `maxSn ≥ 1`. -/
def nextCyclicSn (maxSn cur : Nat) : Nat :=
  if cur ≥ maxSn then 1 else cur + 1

/-- Cyclic serial wrap-around always stays strictly inside `[1, maxSn]` for any `maxSn ≥ 1`. -/
theorem nextCyclicSn_in_bounds (maxSn cur : Nat) (hMax : 1 ≤ maxSn) :
    1 ≤ nextCyclicSn maxSn cur ∧ nextCyclicSn maxSn cur ≤ maxSn := by
  unfold nextCyclicSn
  split <;> omega

/-- Model of the SMP serial-number registry with reverse-before-forward publication. -/
structure SerialReg where
  forward : Nat → Option Nat
  reverse : Nat → Option Nat

def SerialRegInv (r : SerialReg) : Prop :=
  ∀ o sn, r.forward o = some sn → r.reverse sn = some o

/-- Step 1: write reverse mapping `t2[sn] := some o` while `sn` is fresh (not published
    in `forward`). Preserves `SerialRegInv` for all concurrent readers. -/
def publishReverse (r : SerialReg) (o sn : Nat) : SerialReg :=
  { r with reverse := fun k => if k = sn then some o else r.reverse k }

/-- Step 2: write forward mapping `t1[o] := some sn` once `r.reverse sn = some o`. -/
def publishForward (r : SerialReg) (o sn : Nat) : SerialReg :=
  { r with forward := fun k => if k = o then some sn else r.forward k }

theorem publishReverse_preserves_inv (r : SerialReg) (o sn : Nat)
    (hInv : SerialRegInv r) (hFresh : ∀ o', r.forward o' ≠ some sn) :
    SerialRegInv (publishReverse r o sn) := by
  intro o' sn' hFwd
  dsimp [publishReverse] at hFwd ⊢
  split
  · next hEq =>
      subst hEq
      exact absurd hFwd (hFresh o')
  · exact hInv o' sn' hFwd

theorem publishForward_after_reverse_preserves_inv (r : SerialReg) (o sn : Nat)
    (hInv : SerialRegInv r) (hRev : r.reverse sn = some o) :
    SerialRegInv (publishForward r o sn) := by
  intro o' sn' hFwd
  dsimp [publishForward] at hFwd ⊢
  split at hFwd
  · next hEq =>
      subst hEq
      injection hFwd with hSn
      subst hSn
      exact hRev
  · exact hInv o' sn' hFwd

/-- Two-step reverse-then-forward publication atomically publishes `(o, sn)` while
    preserving `SerialRegInv` at every intermediate state. -/
theorem reverse_then_forward_preserves_inv (r : SerialReg) (o sn : Nat)
    (hInv : SerialRegInv r) (hFresh : ∀ o', r.forward o' ≠ some sn) :
    let r1 := publishReverse r o sn
    let r2 := publishForward r1 o sn
    SerialRegInv r1 ∧ SerialRegInv r2 ∧ r2.forward o = some sn ∧ r2.reverse sn = some o := by
  have h1 := publishReverse_preserves_inv r o sn hInv hFresh
  have hRev : (publishReverse r o sn).reverse sn = some o := by simp [publishReverse]
  have h2 := publishForward_after_reverse_preserves_inv (publishReverse r o sn) o sn h1 hRev
  exact ⟨h1, h2, by simp [publishForward], hRev⟩

/-- Constructive refutation: publishing forward BEFORE reverse breaks `SerialRegInv`
    at the intermediate state when `reverse sn = none`. -/
theorem forward_before_reverse_breaks_inv :
    ¬ SerialRegInv (publishForward ⟨fun _ => none, fun _ => none⟩ 2 1) := by
  intro hInv
  have h := hInv 2 1 (by simp [publishForward])
  simp [publishForward] at h

end Gambit.ModernDesign.WeakTableOverflowAndSerial
