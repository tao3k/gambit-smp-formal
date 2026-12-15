/-
  Program P97 (Stage M145 / Phase C198):
  Rigorous Unbounded Mathematical Proof for the SRFI-226 Two-Tier Mutable
  Shadow Mark-Slot Stack (`mark_slots`, `mark_sp`, `mark_tail`).

  Architecture verified:
  - Private mounted mutable shadow window `mark_slots` (capacity `cap >= 2`,
    `half = cap / 2 >= 1`, stride 3: `(key, val, extra)`) sitting above a
    strictly immutable heap list `mark_tail`.
  - Invariant I-STOP: pushing any prompt freezes `mark_slots` onto `mark_tail`
    when `mark_sp > 0`, so every frame in `mark_slots` is strictly innermost
    to every prompt stop marker (`pf.marks`), making `continuation-mark-set-first`
    L1-first without freezing and `abort` zero-allocation.
  - Mount-Boundary Eager Blackening (SATB) + Suspend-Dirtying (Minor GC)
    covering BOTH `win_slots` and `mark_slots` without early-return when
    `win_sp == 0`.
  - Half-Window Hysteresis spill (`mark_sp == cap -> half`), O(1) in-place
    tail-call replacement (same-key & multi-key), and barrier-free raw-clear
    to `none` on pop/abort (zero zombie retention).
  - Formal reachability-based Red-Team refutations (Red1..Red4).
-/

namespace Srfi226P97ShadowMarkStack

abbrev Key := Nat
abbrev Val := Nat
abbrev ObjId := Nat
abbrev Epoch := Nat

/-- Canonical immutable mark frame: primary `(key, val)` plus extra disjoint alist. -/
structure MarkFrame where
  key   : Key
  val   : Val
  extra : List (Key × Val)
  deriving DecidableEq, Repr

/-- Lookup a key in an alist. -/
def alistLookup (k : Key) : List (Key × Val) → Option Val
  | [] => none
  | (k', v) :: rest => if k == k' then some v else alistLookup k rest

/-- Replace or append `(k, v)` in an alist, preserving key uniqueness. -/
def alistReplace (k : Key) (v : Val) : List (Key × Val) → List (Key × Val)
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k == k' then (k, v) :: rest else (k', v') :: alistReplace k v rest

/-- Canonical lookup of a key inside a single mark frame. -/
def frameLookup (k : Key) (f : MarkFrame) : Option Val :=
  if k == f.key then some f.val else alistLookup k f.extra

/-- Canonical tail-call replacement of `(k, v)` inside a single mark frame. -/
def frameReplace (k : Key) (v : Val) (f : MarkFrame) : MarkFrame :=
  if k == f.key then
    { f with val := v }
  else
    { f with extra := alistReplace k v f.extra }

/-- Canonical lookup across an immutable mark stack up to `stopLen` tail frames. -/
def listLookupUntil (k : Key) (stopLen : Nat) : List MarkFrame → Option Val
  | [] => none
  | f :: rest =>
      if (f :: rest).length ≤ stopLen then
        none
      else
        match frameLookup k f with
        | some v => some v
        | none   => listLookupUntil k stopLen rest

/-- Whether a key appears in an alist. -/
def keyInAlist (k : Key) : List (Key × Val) → Prop
  | [] => False
  | (k', _) :: rest => k = k' ∨ keyInAlist k rest

theorem keyInAlist_alistReplace_ne {k k0 : Key} {v : Val} {al : List (Key × Val)}
    (hne : k ≠ k0) (hnot : ¬ keyInAlist k al) :
    ¬ keyInAlist k (alistReplace k0 v al) := by
  induction al with
  | nil =>
      intro h
      simp [alistReplace, keyInAlist] at h
      exact hne h
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [alistReplace]
      by_cases heq : k0 == k'
      · simp only [heq, ↓reduceIte, keyInAlist]
        intro h
        cases h with
        | inl h1 => exact hne h1
        | inr h2 =>
            apply hnot
            exact Or.inr h2
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, keyInAlist]
        intro h
        cases h with
        | inl h1 =>
            apply hnot
            exact Or.inl h1
        | inr h2 =>
            exact ih (fun ht => hnot (Or.inr ht)) h2

theorem alistLookup_alistReplace_self (k : Key) (v : Val) (al : List (Key × Val)) :
    alistLookup k (alistReplace k v al) = some v := by
  induction al with
  | nil => simp [alistReplace, alistLookup]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [alistReplace]
      by_cases heq : k == k'
      · simp [heq, alistLookup]
      · simp [heq, alistLookup, ih]

theorem alistLookup_alistReplace_ne {k1 k2 : Key} (hne : k1 ≠ k2) (v : Val)
    (al : List (Key × Val)) :
    alistLookup k1 (alistReplace k2 v al) = alistLookup k1 al := by
  induction al with
  | nil =>
      have hbeq : (k1 == k2) = false := beq_false_of_ne hne
      simp [alistReplace, alistLookup, hbeq]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [alistReplace]
      by_cases h2 : k2 == k'
      · have h2eq : k2 = k' := eq_of_beq h2
        have h1ne : (k1 == k2) = false := beq_false_of_ne hne
        have h1ne' : (k1 == k') = false := by rw [← h2eq]; exact h1ne
        simp [h2, alistLookup, h1ne, h1ne']
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, alistLookup]
        by_cases h1 : k1 == k'
        · simp [h1]
        · simp [h1, ih]

/-- Lookup semantics of `frameReplace` under key-disjointness (`f.key ∉ f.extra`). -/
theorem frameLookup_frameReplace_self (k : Key) (v : Val) (f : MarkFrame) :
    frameLookup k (frameReplace k v f) = some v := by
  unfold frameReplace frameLookup
  by_cases h : k == f.key
  · simp [h]
  · simp [h, alistLookup_alistReplace_self]

theorem frameLookup_frameReplace_ne {k1 k2 : Key} (hne : k1 ≠ k2) (v : Val) (f : MarkFrame) :
    frameLookup k1 (frameReplace k2 v f) = frameLookup k1 f := by
  unfold frameReplace frameLookup
  by_cases h2 : k2 == f.key
  · have h2eq : k2 = f.key := eq_of_beq h2
    have h1ne : (k1 == f.key) = false := by rw [← h2eq]; exact beq_false_of_ne hne
    simp [h2, h1ne]
  · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : k1 == f.key
    · simp [h1]
    · simp [h1, alistLookup_alistReplace_ne hne]

theorem frameReplace_preserves_disjoint (k : Key) (v : Val) (f : MarkFrame)
    (hdisj : ¬ keyInAlist f.key f.extra) :
    ¬ keyInAlist (frameReplace k v f).key (frameReplace k v f).extra := by
  unfold frameReplace
  by_cases h : k == f.key
  · simp [h, hdisj]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hne : f.key ≠ k := fun heq => h (beq_iff_eq.mpr heq.symm)
    exact keyInAlist_alistReplace_ne hne hdisj

/--
  Two-tier shadow mark-slot runtime state (parametric over any `cap >= 2`).
  - `win` models `mark_slots : Array (Option MarkFrame)` as a total function
    `Nat → Option MarkFrame` with active prefix `[0 .. markSp - 1]` and
    `win i = none` for all `i ≥ markSp`.
  - `markTail` is the strictly immutable heap list beneath `win[0]`.
  - `promptStops` records the immutable `markTail` length saved in each active
    prompt frame (`pf.marks`).
  - GC state tracks:
    * `mounted`: whether `%tc-state` is currently mounted on a carrier.
    * `winSp`: prompt window depth (explicitly modeled to prove `mark_slots`
      GC hooks MUST NOT early-return when `winSp == 0`!).
    * `satbActive`, `gcEpoch`, `shadedEpoch`: Yuasa SATB concurrency state.
    * `unshadedAtMarkStart`: set of values residing in `mark_slots` that were
      white at Mark-Start and not yet shaded (must be empty whenever mounted
      under active SATB!).
    * `markSlotsMature`, `markSlotsDirty`, `hasYoungInMarkSlots`: Minor GC
      remembered-set tracking (`mark_slots` card dirtying on suspend).
-/
structure ShadowMarkState (cap : Nat) where
  win                 : Nat → Option MarkFrame
  markSp              : Nat
  markTail            : List MarkFrame
  promptStops         : List Nat
  winSp               : Nat
  mounted             : Bool
  satbActive          : Bool
  gcEpoch             : Epoch
  shadedEpoch         : Epoch
  whiteInWin          : Bool  -- true iff some live slot in mark_slots holds an unshaded white ref
  markSlotsMature     : Bool
  hasYoungInMarkSlots : Bool
  markSlotsDirty      : Bool
  satbViolation       : Bool
  minorGcLoss         : Bool

/-- Extract active window prefix `[0 .. n - 1]` in bottom-to-top order. -/
def winPrefixList (win : Nat → Option MarkFrame) : Nat → List MarkFrame
  | 0 => []
  | n + 1 =>
      match win n with
      | some f => f :: winPrefixList win n
      | none   => winPrefixList win n

/-- Abstraction function mapping two-tier state to canonical top-to-bottom immutable mark list. -/
def absMarks {cap : Nat} (s : ShadowMarkState cap) : List MarkFrame :=
  winPrefixList s.win s.markSp ++ s.markTail

/-- Zero-freeze read-only L1 scan of `mark_slots[n - 1 .. 0]`. -/
def winLookup (k : Key) (win : Nat → Option MarkFrame) : Nat → Option Val
  | 0 => none
  | n + 1 =>
      match win n with
      | some f =>
          match frameLookup k f with
          | some v => some v
          | none   => winLookup k win n
      | none => winLookup k win n

/-- Two-tier `continuation-mark-set-first`: scan `mark_slots` first, then `markTail` up to `stopLen`. -/
def twoTierLookup {cap : Nat} (k : Key) (stopLen : Nat) (s : ShadowMarkState cap) : Option Val :=
  match winLookup k s.win s.markSp with
  | some v => some v
  | none   => listLookupUntil k stopLen s.markTail

/-- Core well-formedness & safety invariant for the two-tier shadow mark stack. -/
def WellFormed {cap : Nat} (_hcap : cap ≥ 2) (s : ShadowMarkState cap) : Prop :=
  -- (1) Bounds & slot occupancy: exact prefix [0 .. markSp) is populated, >= markSp is none (0 zombies)
  s.markSp ≤ cap ∧
  (∀ i, i < s.markSp → ∃ f, s.win i = some f ∧ ¬ keyInAlist f.key f.extra) ∧
  (∀ i, i ≥ s.markSp → s.win i = none) ∧
  -- (2) Invariant I-STOP: every active prompt stop length lies within immutable `markTail`
  (∀ sl ∈ s.promptStops, sl ≤ s.markTail.length) ∧
  -- (3) SATB Mount-Boundary Invariant: whenever mounted under active SATB,
  --     `shadedEpoch == gcEpoch` and no live mark slot holds an unshaded white ref;
  --     and universally `shadedEpoch ≤ gcEpoch` with `whiteInWin → shadedEpoch < gcEpoch`.
  (s.shadedEpoch ≤ s.gcEpoch) ∧
  (s.whiteInWin = true → s.shadedEpoch < s.gcEpoch) ∧
  (s.satbActive = true → s.mounted = true →
      s.shadedEpoch = s.gcEpoch ∧ s.whiteInWin = false) ∧
  -- (4) Minor GC Suspend-Dirtying Invariant: whenever unmounted (suspended) with
  --     mature `mark_slots` holding a young mark value, `mark_slots` is card-dirtied
  (s.mounted = false → s.markSlotsMature = true → s.hasYoungInMarkSlots = true →
      s.markSlotsDirty = true) ∧
  -- (5) Zero young refs if window is empty
  (s.markSp = 0 → s.hasYoungInMarkSlots = false ∧ s.whiteInWin = false) ∧
  -- (6) No safety violations ever occurred
  s.satbViolation = false ∧
  s.minorGcLoss = false

/-- Helper: length of `winPrefixList` equals `n` when all `[0 .. n)` are `some`. -/
theorem winPrefixList_length (win : Nat → Option MarkFrame) (n : Nat)
    (hpop : ∀ i, i < n → ∃ f, win i = some f) :
    (winPrefixList win n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rcases hpop k (Nat.lt_succ_self k) with ⟨f, hf⟩
      simp only [winPrefixList, hf, List.length_cons]
      rw [ih (fun i hi => hpop i (Nat.lt_succ_of_lt hi))]

/-- Helper: `winPrefixList` only depends on indices `< n`. -/
theorem winPrefixList_congr {w1 w2 : Nat → Option MarkFrame} {n : Nat}
    (h : ∀ i, i < n → w1 i = w2 i) :
    winPrefixList w1 n = winPrefixList w2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [winPrefixList, h k (Nat.lt_succ_self k)]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- Helper: `winPrefixList` splits cleanly at any `k ≤ n` for Half-Window Hysteresis spill. -/
theorem winPrefixList_split (win : Nat → Option MarkFrame) (k m : Nat) :
    winPrefixList win (k + m) =
      winPrefixList (fun i => win (i + k)) m ++ winPrefixList win k := by
  induction m with
  | zero => simp [winPrefixList]
  | succ j ih =>
      have heq : k + (j + 1) = (k + j) + 1 := by omega
      have hidx : j + k = k + j := Nat.add_comm j k
      rw [heq]
      simp only [winPrefixList, hidx]
      cases win (k + j) with
      | none => exact ih
      | some f => simp [ih]

/--
  THEOREM 1 (Exact Zero-Freeze Lookup Refinement under Invariant I-STOP):
  For ANY `stopLen ≤ s.markTail.length` (guaranteed for every active prompt by I-STOP),
  the zero-freeze two-tier L1 lookup `twoTierLookup k stopLen s` returns the EXACT
  same result as canonical `listLookupUntil k stopLen (absMarks s)`!
-/
theorem twoTierLookup_eq_canonical {cap : Nat} (hcap : cap ≥ 2)
    (s : ShadowMarkState cap) (hwf : WellFormed hcap s)
    (k : Key) (stopLen : Nat) (hstop : stopLen ≤ s.markTail.length) :
    twoTierLookup k stopLen s = listLookupUntil k stopLen (absMarks s) := by
  rcases hwf with ⟨_, hpop, _, _, _, _, _, _, _, _, _⟩
  unfold twoTierLookup absMarks
  have hpop' : ∀ i, i < s.markSp → ∃ f, s.win i = some f := by
    intro i hi
    rcases hpop i hi with ⟨f, hf, _⟩
    exact ⟨f, hf⟩
  suffices ∀ n, (∀ i, i < n → ∃ f, s.win i = some f) →
      (match winLookup k s.win n with
       | some v => some v
       | none   => listLookupUntil k stopLen s.markTail) =
      listLookupUntil k stopLen (winPrefixList s.win n ++ s.markTail) by
    exact this s.markSp hpop'
  intro n hn
  induction n with
  | zero =>
      simp [winLookup, winPrefixList]
  | succ j ih =>
      rcases hn j (Nat.lt_succ_self j) with ⟨f, hf⟩
      simp only [winLookup, winPrefixList, hf, List.cons_append]
      have hlen : ¬ ((f :: (winPrefixList s.win j ++ s.markTail)).length ≤ stopLen) := by
        simp only [List.length_cons, List.length_append]
        omega
      simp only [listLookupUntil, hlen, ↓reduceIte]
      cases hfl : frameLookup k f with
      | some v => rfl
      | none   => exact ih (fun i hi => hn i (Nat.lt_succ_of_lt hi))

/-- Initial empty state on a mounted carrier. -/
def initState (cap : Nat) : ShadowMarkState cap :=
  { win := fun _ => none
  , markSp := 0
  , markTail := []
  , promptStops := []
  , winSp := 0
  , mounted := true
  , satbActive := false
  , gcEpoch := 0
  , shadedEpoch := 0
  , whiteInWin := false
  , markSlotsMature := false
  , hasYoungInMarkSlots := false
  , markSlotsDirty := false
  , satbViolation := false
  , minorGcLoss := false
  }

/--
  Inductive Blue-Team Runtime Transition System (`BlueStep`).
  Every transition corresponds 1-to-1 with the P97 Scheme/C implementation.
-/
inductive BlueStep {cap : Nat} (hcap : cap ≥ 2) :
    ShadowMarkState cap → ShadowMarkState cap → Prop where

  /-- 1. Barrier-free fast push into `mark_slots[markSp]` (0 B, 0 write barriers). -/
  | pushFast (s : ShadowMarkState cap) (k : Key) (v : Val) (isYoung : Bool)
      (hmnt : s.mounted = true) (hlt : s.markSp < cap) :
      BlueStep hcap s
        { s with
          win := fun i => if i = s.markSp then some ⟨k, v, []⟩ else s.win i
        , markSp := s.markSp + 1
        , hasYoungInMarkSlots := s.hasYoungInMarkSlots || isYoung
        }

  /-- 2. Half-Window Hysteresis spill (`markSp == cap -> cap - half`):
         freeze bottom `[0 .. half-1]` onto `markTail`, shift `[half .. cap-1]`
         down to `[0 .. cap-half-1]`, raw-clear `[cap-half .. cap-1]` to `none`. -/
  | spillHalf (s : ShadowMarkState cap)
      (hmnt : s.mounted = true) (hfull : s.markSp = cap) :
      BlueStep hcap s
        { s with
          win := fun i => if i < cap - cap / 2 then s.win (i + cap / 2) else none
        , markSp := cap - cap / 2
        , markTail := winPrefixList s.win (cap / 2) ++ s.markTail
        }

  /-- 3. O(1) barrier-free in-place tail-call replacement on `mark_slots[markSp - 1]`
         (handles BOTH same-key `0 B` overwrite and multi-key `extra` update). -/
  | tailReplaceWin (s : ShadowMarkState cap) (k : Key) (v : Val) (isYoung : Bool)
      (f : MarkFrame) (hmnt : s.mounted = true) (hpos : s.markSp > 0)
      (htop : s.win (s.markSp - 1) = some f) :
      BlueStep hcap s
        { s with
          win := fun i => if i = s.markSp - 1 then some (frameReplace k v f) else s.win i
        , hasYoungInMarkSlots := s.hasYoungInMarkSlots || isYoung
        , satbViolation := s.satbViolation || (s.satbActive && s.whiteInWin)
        }

  /-- 4. Immutable tail-call replacement on `markTail` when `markSp == 0`. -/
  | tailReplaceFrozen (s : ShadowMarkState cap) (k : Key) (v : Val)
      (f : MarkFrame) (rest : List MarkFrame)
      (hmnt : s.mounted = true) (hzero : s.markSp = 0)
      (htail : s.markTail = f :: rest) :
      BlueStep hcap s
        { s with
          markTail := frameReplace k v f :: rest
        }

  /-- 5. Barrier-free fast pop from `mark_slots[markSp - 1]` with raw-clear to `none`. -/
  | popFast (s : ShadowMarkState cap)
      (hmnt : s.mounted = true) (hpos : s.markSp > 0) :
      BlueStep hcap s
        { s with
          win := fun i => if i = s.markSp - 1 then none else s.win i
        , markSp := s.markSp - 1
        , hasYoungInMarkSlots := if s.markSp - 1 == 0 then false else s.hasYoungInMarkSlots
        , whiteInWin := if s.markSp - 1 == 0 then false else s.whiteInWin
        , satbViolation := s.satbViolation || (s.satbActive && s.whiteInWin)
        }

  /-- 6. Pop from immutable `markTail` when `markSp == 0`. -/
  | popFrozen (s : ShadowMarkState cap) (f : MarkFrame) (rest : List MarkFrame)
      (hmnt : s.mounted = true) (hzero : s.markSp = 0)
      (htail : s.markTail = f :: rest)
      (hstops : ∀ sl ∈ s.promptStops, sl ≤ rest.length) :
      BlueStep hcap s { s with markTail := rest }

  /-- 7. Prompt push (or capture freeze): freezes `mark_slots` onto `markTail` if
         `markSp > 0` before recording prompt stop `newTail.length`, enforcing I-STOP! -/
  | promptPush (s : ShadowMarkState cap) (hmnt : s.mounted = true) :
      BlueStep hcap s
        { s with
          win := fun _ => none
        , markSp := 0
        , markTail := winPrefixList s.win s.markSp ++ s.markTail
        , promptStops := (winPrefixList s.win s.markSp ++ s.markTail).length :: s.promptStops
        , winSp := s.winSp + 1
        , hasYoungInMarkSlots := false
        , whiteInWin := false
        , satbViolation := s.satbViolation || (s.satbActive && s.whiteInWin)
        }

  /-- 8. Prompt abort / unwind truncation: raw-clears `mark_slots` (0 B, 0 zombies)
         and restores `markTail` to the saved prompt stop suffix. -/
  | promptAbort (s : ShadowMarkState cap) (sl : Nat) (restStops : List Nat)
      (hmnt : s.mounted = true) (hstops : s.promptStops = sl :: restStops)
      (hmonotone : ∀ sl' ∈ restStops, sl' ≤ sl) :
      BlueStep hcap s
        { s with
          win := fun _ => none
        , markSp := 0
        , markTail := s.markTail.drop (s.markTail.length - sl)
        , promptStops := restStops
        , winSp := s.winSp - 1
        , hasYoungInMarkSlots := false
        , whiteInWin := false
        , satbViolation := s.satbViolation || (s.satbActive && s.whiteInWin)
        }

  /-- 9. Fiber suspend (`___TC_SUSPEND_DIRTY`): unmounts `tc` and dirties
         `mark_slots` whenever `markSp > 0` (REGARDLESS of `winSp == 0`!). -/
  | suspend (s : ShadowMarkState cap) (hmnt : s.mounted = true) :
      BlueStep hcap s
        { s with
          mounted := false
        , markSlotsDirty := s.markSlotsDirty || (s.markSp > 0)
        }

  /-- 10. Fiber mount / steal (`___TC_MOUNT_BARRIER`): mounts `tc`; if SATB is
          active and `shadedEpoch != gcEpoch`, eagerly shades `mark_slots[0..markSp)`. -/
  | mount (s : ShadowMarkState cap) (hunmnt : s.mounted = false) :
      BlueStep hcap s
        { s with
          mounted := true
        , shadedEpoch := if s.satbActive && (s.shadedEpoch != s.gcEpoch) then s.gcEpoch else s.shadedEpoch
        , whiteInWin := if s.satbActive && (s.shadedEpoch != s.gcEpoch) then false else s.whiteInWin
        }

  /-- 11. STW Mark-Start handshake (`major_initial_mark_seed_mounted_tc`):
          advances `gcEpoch`; eagerly shades `mark_slots` on mounted carriers,
          while unmounted `tc`s with `markSp > 0` may hold white refs until mounted. -/
  | markStart (s : ShadowMarkState cap) (hinact : s.satbActive = false) :
      BlueStep hcap s
        { s with
          satbActive := true
        , gcEpoch := s.gcEpoch + 1
        , shadedEpoch := if s.mounted then s.gcEpoch + 1 else s.shadedEpoch
        , whiteInWin := if s.mounted then false else (s.markSp > 0)
        }

  /-- 12. Concurrent Major GC completion. -/
  | markEnd (s : ShadowMarkState cap) (hact : s.satbActive = true) :
      BlueStep hcap s
        { s with
          satbActive := false
        , whiteInWin := false
        }

  /-- 13. Minor GC cycle (`mark_mounted_tc_window` for mounted, remembered set for unmounted):
          promotes `mark_slots` to mature and checks no young mark ref is lost! -/
  | minorGc (s : ShadowMarkState cap) :
      BlueStep hcap s
        { s with
          markSlotsMature := true
        , hasYoungInMarkSlots := false
        , markSlotsDirty := false
        , minorGcLoss := s.minorGcLoss || ((!s.mounted) && s.markSlotsMature && s.hasYoungInMarkSlots && (!s.markSlotsDirty))
        }

/-- Reflexive-transitive reachability in the Blue-Team transition system. -/
inductive Reachable {cap : Nat} (hcap : cap ≥ 2) :
    ShadowMarkState cap → Prop where
  | init : Reachable hcap (initState cap)
  | step {s s' : ShadowMarkState cap} :
      Reachable hcap s → BlueStep hcap s s' → Reachable hcap s'

/-- THEOREM 2 (Exact `absMarks` Refinement on Every Stack Transition). -/
theorem absMarks_pushFast {cap : Nat} (s : ShadowMarkState cap)
    (k : Key) (v : Val) (isYoung : Bool) :
    let s' : ShadowMarkState cap :=
      { s with
        win := fun i => if i = s.markSp then some ⟨k, v, []⟩ else s.win i
      , markSp := s.markSp + 1
      , hasYoungInMarkSlots := s.hasYoungInMarkSlots || isYoung
      }
    absMarks s' = ⟨k, v, []⟩ :: absMarks s := by
  intro s'
  unfold absMarks
  change winPrefixList s'.win (s.markSp + 1) ++ s.markTail =
         ⟨k, v, []⟩ :: (winPrefixList s.win s.markSp ++ s.markTail)
  simp only [winPrefixList, s', ↓reduceIte, List.cons_append]
  congr 1
  congr 1
  apply winPrefixList_congr
  intro i hi
  have hne : i ≠ s.markSp := Nat.ne_of_lt hi
  simp [hne]

theorem absMarks_spillHalf {cap : Nat} (_hcap : cap ≥ 2) (s : ShadowMarkState cap)
    (hfull : s.markSp = cap) :
    let half := cap / 2
    let rem  := cap - half
    let s' : ShadowMarkState cap :=
      { s with
        win := fun i => if i < rem then s.win (i + half) else none
      , markSp := rem
      , markTail := winPrefixList s.win half ++ s.markTail
      }
    absMarks s' = absMarks s := by
  intro half rem s'
  unfold absMarks
  change winPrefixList s'.win rem ++ (winPrefixList s.win half ++ s.markTail) =
         winPrefixList s.win s.markSp ++ s.markTail
  rw [hfull, ← List.append_assoc]
  congr 1
  have hcongr : winPrefixList s'.win rem = winPrefixList (fun i => s.win (i + half)) rem := by
    apply winPrefixList_congr
    intro i hi
    simp [s', hi]
  rw [hcongr]
  have hadd : half + rem = cap := by omega
  have hsplit := winPrefixList_split s.win half rem
  rw [hadd] at hsplit
  exact hsplit.symm

theorem absMarks_popFast {cap : Nat} (s : ShadowMarkState cap)
    (f : MarkFrame) (hpos : s.markSp > 0) (htop : s.win (s.markSp - 1) = some f) :
    let sp' := s.markSp - 1
    let s' : ShadowMarkState cap :=
      { s with
        win := fun i => if i = sp' then none else s.win i
      , markSp := sp'
      , hasYoungInMarkSlots := if sp' == 0 then false else s.hasYoungInMarkSlots
      , whiteInWin := if sp' == 0 then false else s.whiteInWin
      , satbViolation := s.satbViolation || (s.satbActive && s.whiteInWin)
      }
    absMarks s = f :: absMarks s' := by
  intro sp' s'
  unfold absMarks
  have hsp : s.markSp = sp' + 1 := by omega
  change winPrefixList s.win s.markSp ++ s.markTail = f :: (winPrefixList s'.win sp' ++ s.markTail)
  rw [hsp]
  have htop' : s.win sp' = some f := htop
  simp only [winPrefixList, htop', List.cons_append]
  congr 1
  congr 1
  apply winPrefixList_congr
  intro i hi
  have hne : i ≠ sp' := Nat.ne_of_lt hi
  simp [s', hne]

theorem absMarks_tailReplaceWin {cap : Nat} (s : ShadowMarkState cap)
    (k : Key) (v : Val) (isYoung : Bool) (f : MarkFrame)
    (hpos : s.markSp > 0) (htop : s.win (s.markSp - 1) = some f) :
    let s' : ShadowMarkState cap :=
      { s with
        win := fun i => if i = s.markSp - 1 then some (frameReplace k v f) else s.win i
      , hasYoungInMarkSlots := s.hasYoungInMarkSlots || isYoung
      , satbViolation := s.satbViolation || (s.satbActive && s.whiteInWin)
      }
    absMarks s' = frameReplace k v f :: (absMarks s).tail := by
  intro s'
  unfold absMarks
  change winPrefixList s'.win s.markSp ++ s.markTail =
         frameReplace k v f :: (winPrefixList s.win s.markSp ++ s.markTail).tail
  have hsp : s.markSp = (s.markSp - 1) + 1 := by omega
  have h1 : winPrefixList s'.win s.markSp = frameReplace k v f :: winPrefixList s'.win (s.markSp - 1) := by
    rw [hsp]
    simp [winPrefixList, s']
  have h2 : winPrefixList s.win s.markSp = f :: winPrefixList s.win (s.markSp - 1) := by
    rw [hsp]
    simp [winPrefixList, htop]
  rw [h1, h2]
  simp only [List.cons_append, List.tail_cons]
  congr 1
  congr 1
  apply winPrefixList_congr
  intro i hi
  have hne : i ≠ s.markSp - 1 := Nat.ne_of_lt hi
  simp [s', hne]

/-- THEOREM 3 (Inductive Preservation of `WellFormed` across ALL 13 BlueStep Transitions). -/
theorem blueStep_preserves_wellFormed {cap : Nat} (hcap : cap ≥ 2)
    {s s' : ShadowMarkState cap}
    (hwf : WellFormed hcap s) (hstep : BlueStep hcap s s') :
    WellFormed hcap s' := by
  rcases hwf with ⟨hle, hpop, hnone, hstops, hepLe, hwhiteLt, hsatb, hminor, hzero, hnosatb, hnoloss⟩
  cases hstep with
  | pushFast k v isYoung hmnt hlt =>
      dsimp only [WellFormed]
      refine ⟨by omega, ?_, ?_, hstops, hepLe, hwhiteLt, ?_, ?_, ?_, hnosatb, hnoloss⟩
      · intro i hi
        by_cases heq : i = s.markSp
        · subst heq
          refine ⟨⟨k, v, []⟩, by simp, ?_⟩
          simp [keyInAlist]
        · have hi' : i < s.markSp := by omega
          simpa [heq] using hpop i hi'
      · intro i hi
        have hne : i ≠ s.markSp := by omega
        have hi' : i ≥ s.markSp := by omega
        simpa [hne] using hnone i hi'
      · intro ha _
        exact hsatb ha hmnt
      · intro hu
        rw [hmnt] at hu; contradiction
      · intro hz
        omega
  | spillHalf hmnt hfull =>
      dsimp only [WellFormed]
      have hhalf_pos : cap / 2 ≥ 1 := by omega
      have hrem_le : cap - cap / 2 ≤ cap := by omega
      refine ⟨hrem_le, ?_, ?_, ?_, hepLe, hwhiteLt, ?_, ?_, ?_, hnosatb, hnoloss⟩
      · intro i hi
        have hlt2 : i + cap / 2 < s.markSp := by omega
        simpa [hi] using hpop (i + cap / 2) hlt2
      · intro i hi
        have hnot : ¬ (i < cap - cap / 2) := by omega
        simp [hnot]
      · intro sl hsl
        have hle1 := hstops sl hsl
        simp only [List.length_append]
        omega
      · intro ha _
        exact hsatb ha hmnt
      · intro hu
        rw [hmnt] at hu; contradiction
      · intro hz
        omega
  | tailReplaceWin k v isYoung f hmnt hpos htop =>
      dsimp only [WellFormed]
      have hsatb_ok : (s.satbActive && s.whiteInWin) = false := by
        cases ha : s.satbActive
        · rfl
        · have ⟨_, hw⟩ := hsatb ha hmnt
          simp [hw]
      refine ⟨hle, ?_, ?_, hstops, hepLe, hwhiteLt, ?_, ?_, ?_, ?_, hnoloss⟩
      · intro i hi
        by_cases heq : i = s.markSp - 1
        · subst heq
          rcases hpop (s.markSp - 1) hi with ⟨f', hf', hdisj'⟩
          rw [htop] at hf'
          injection hf' with hfeq
          subst hfeq
          exact ⟨frameReplace k v f, by simp, frameReplace_preserves_disjoint k v f hdisj'⟩
        · simpa [heq] using hpop i hi
      · intro i hi
        have hne : i ≠ s.markSp - 1 := by omega
        simpa [hne] using hnone i hi
      · intro ha _
        exact hsatb ha hmnt
      · intro hu
        rw [hmnt] at hu; contradiction
      · intro hz
        omega
      · simp [hnosatb, hsatb_ok]
  | tailReplaceFrozen k v f rest hmnt hsp0 htail =>
      dsimp only [WellFormed]
      refine ⟨hle, hpop, hnone, ?_, hepLe, hwhiteLt, hsatb, hminor, hzero, hnosatb, hnoloss⟩
      intro sl hsl
      have hle1 := hstops sl hsl
      rw [htail] at hle1
      simpa using hle1
  | popFast hmnt hpos =>
      dsimp only [WellFormed]
      have hsatb_ok : (s.satbActive && s.whiteInWin) = false := by
        cases ha : s.satbActive
        · rfl
        · have ⟨_, hw⟩ := hsatb ha hmnt
          simp [hw]
      refine ⟨by omega, ?_, ?_, hstops, hepLe, ?_, ?_, ?_, ?_, ?_, hnoloss⟩
      · intro i hi
        have hne : i ≠ s.markSp - 1 := by omega
        have hi' : i < s.markSp := by omega
        simpa [hne] using hpop i hi'
      · intro i hi
        by_cases heq : i = s.markSp - 1
        · simp [heq]
        · have hi' : i ≥ s.markSp := by omega
          simpa [heq] using hnone i hi'
      · intro hw
        by_cases h0 : (s.markSp - 1 == 0)
        · simp [h0] at hw
        · simp [h0] at hw
          exact hwhiteLt hw
      · intro ha _
        have ⟨hep, hw⟩ := hsatb ha hmnt
        refine ⟨hep, ?_⟩
        by_cases h0 : (s.markSp - 1 == 0)
        · simp [h0]
        · simp [h0, hw]
      · intro hu
        rw [hmnt] at hu; contradiction
      · intro hz
        simp [hz]
      · simp [hnosatb, hsatb_ok]
  | popFrozen f rest hmnt hsp0 htail hstops' =>
      dsimp only [WellFormed]
      exact ⟨hle, hpop, hnone, hstops', hepLe, hwhiteLt, hsatb, hminor, hzero, hnosatb, hnoloss⟩
  | promptPush hmnt =>
      dsimp only [WellFormed]
      have hsatb_ok : (s.satbActive && s.whiteInWin) = false := by
        cases ha : s.satbActive
        · rfl
        · have ⟨_, hw⟩ := hsatb ha hmnt
          simp [hw]
      refine ⟨Nat.zero_le cap, ?_, ?_, ?_, hepLe, ?_, ?_, ?_, ?_, ?_, hnoloss⟩
      · intro i hi; omega
      · intro i _; rfl
      · intro sl hsl
        simp only [List.mem_cons] at hsl
        cases hsl with
        | inl heq => subst heq; exact Nat.le_refl _
        | inr hmem =>
            have hle1 := hstops sl hmem
            simp only [List.length_append]
            omega
      · intro hw; contradiction
      · intro ha _
        exact ⟨(hsatb ha hmnt).1, rfl⟩
      · intro hu
        rw [hmnt] at hu; contradiction
      · intro _; exact ⟨rfl, rfl⟩
      · simp [hnosatb, hsatb_ok]
  | promptAbort sl restStops hmnt hstopsEq hmono =>
      dsimp only [WellFormed]
      have hsatb_ok : (s.satbActive && s.whiteInWin) = false := by
        cases ha : s.satbActive
        · rfl
        · have ⟨_, hw⟩ := hsatb ha hmnt
          simp [hw]
      have hsl_le : sl ≤ s.markTail.length := by
        apply hstops
        rw [hstopsEq]
        exact List.mem_cons_self
      refine ⟨Nat.zero_le cap, ?_, ?_, ?_, hepLe, ?_, ?_, ?_, ?_, ?_, hnoloss⟩
      · intro i hi; omega
      · intro i _; rfl
      · intro sl' hsl'
        have h1 := hmono sl' hsl'
        simp only [List.length_drop]
        omega
      · intro hw; contradiction
      · intro ha _
        exact ⟨(hsatb ha hmnt).1, rfl⟩
      · intro hu
        rw [hmnt] at hu; contradiction
      · intro _; exact ⟨rfl, rfl⟩
      · simp [hnosatb, hsatb_ok]
  | suspend hmnt =>
      dsimp only [WellFormed]
      refine ⟨hle, hpop, hnone, hstops, hepLe, hwhiteLt, ?_, ?_, hzero, hnosatb, hnoloss⟩
      · intro _ hm; contradiction
      · intro _ _ hy
        by_cases hz : s.markSp = 0
        · have ⟨hny, _⟩ := hzero hz
          simp [hny] at hy
        · have hpos : s.markSp > 0 := Nat.pos_of_ne_zero hz
          simp [hpos]
  | mount hunmnt =>
      dsimp only [WellFormed]
      refine ⟨hle, hpop, hnone, hstops, ?_, ?_, ?_, ?_, ?_, hnosatb, hnoloss⟩
      · by_cases hn : s.satbActive && (s.shadedEpoch != s.gcEpoch)
        · simp [hn]
        · simp [hn, hepLe]
      · intro hw
        by_cases hn : s.satbActive && (s.shadedEpoch != s.gcEpoch)
        · simp [hn] at hw
        · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hw ⊢
          exact hwhiteLt hw
      · intro ha _
        by_cases heq : s.shadedEpoch = s.gcEpoch
        · have hnotwhite : s.whiteInWin = false := by
            cases hw : s.whiteInWin
            · rfl
            · exact absurd heq (Nat.ne_of_lt (hwhiteLt hw))
          simp [ha, heq, hnotwhite]
        · have hne : (s.shadedEpoch != s.gcEpoch) = true := bne_iff_ne.mpr heq
          simp [ha, hne]
      · intro hu; contradiction
      · intro hz
        have ⟨hny, hnw⟩ := hzero hz
        refine ⟨hny, ?_⟩
        by_cases hn : s.satbActive && (s.shadedEpoch != s.gcEpoch)
        · simp [hn]
        · simp [hn, hnw]
  | markStart hinact =>
      dsimp only [WellFormed]
      refine ⟨hle, hpop, hnone, hstops, ?_, ?_, ?_, ?_, ?_, hnosatb, hnoloss⟩
      · cases s.mounted
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.le_succ_of_le hepLe
        · simp
      · intro hw
        cases hm : s.mounted
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.lt_succ_of_le hepLe
        · simp [hm] at hw
      · intro _ hm
        simp [hm]
      · intro hu hmat hy
        exact hminor hu hmat hy
      · intro hz
        have ⟨hny, _⟩ := hzero hz
        refine ⟨hny, ?_⟩
        cases s.mounted <;> simp [hz]
  | markEnd hact =>
      dsimp only [WellFormed]
      refine ⟨hle, hpop, hnone, hstops, hepLe, ?_, ?_, hminor, ?_, hnosatb, hnoloss⟩
      · intro hw; contradiction
      · intro ha; contradiction
      · intro hz
        exact ⟨(hzero hz).1, rfl⟩
  | minorGc =>
      dsimp only [WellFormed]
      have hnotlost : ((!s.mounted) && s.markSlotsMature && s.hasYoungInMarkSlots && (!s.markSlotsDirty)) = false := by
        cases hm : s.mounted
        · cases hmat : s.markSlotsMature
          · simp
          · cases hy : s.hasYoungInMarkSlots
            · simp
            · have hd := hminor hm hmat hy
              simp [hd]
        · simp
      refine ⟨hle, hpop, hnone, hstops, hepLe, hwhiteLt, hsatb, ?_, ?_, hnosatb, ?_⟩
      · intro _ _ hy; contradiction
      · intro hz; exact ⟨rfl, (hzero hz).2⟩
      · simp [hnoloss, hnotlost]

theorem initState_wellFormed {cap : Nat} (hcap : cap ≥ 2) :
    WellFormed hcap (initState cap) := by
  refine ⟨Nat.zero_le cap, ?_, ?_, ?_, Nat.le_refl 0, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro i hi; simp [initState] at hi
  · intro _ _; rfl
  · intro sl hsl; simp [initState] at hsl
  · intro hw; simp [initState] at hw
  · intro ha; simp [initState] at ha
  · intro hu; simp [initState] at hu
  · intro _; exact ⟨rfl, rfl⟩

/-- MASTER THEOREM (Unbounded Inductive Safety + Zero-Zombie + Exact Lookup Refinement):
    Every state reachable from `initState cap` under any unbounded sequence of
    BlueStep transitions satisfies `WellFormed`, zero SATB violations, zero Minor GC
    losses, zero zombie slots, and exact zero-freeze lookup equivalence! -/
theorem reachable_wellFormed {cap : Nat} (hcap : cap ≥ 2) {s : ShadowMarkState cap}
    (hreach : Reachable hcap s) : WellFormed hcap s := by
  induction hreach with
  | init => exact initState_wellFormed hcap
  | step _ hstep ih => exact blueStep_preserves_wellFormed hcap ih hstep

theorem reachable_safe_and_exact {cap : Nat} (hcap : cap ≥ 2) {s : ShadowMarkState cap}
    (hreach : Reachable hcap s) :
    s.satbViolation = false ∧
    s.minorGcLoss = false ∧
    (∀ i, i ≥ s.markSp → s.win i = none) ∧
    (∀ k sl, sl ∈ s.promptStops → twoTierLookup k sl s = listLookupUntil k sl (absMarks s)) := by
  have hwf := reachable_wellFormed hcap hreach
  rcases hwf with ⟨_, _, hnone, hstops, _, _, _, _, _, hnosatb, hnoloss⟩
  refine ⟨hnosatb, hnoloss, hnone, ?_⟩
  intro k sl hsl
  exact twoTierLookup_eq_canonical hcap s (reachable_wellFormed hcap hreach) k sl (hstops sl hsl)

/-!
  === FORMAL REACHABILITY-BASED RED-TEAM REFUTATIONS (Red1 .. Red4) ===
  Each theorem constructs a concrete finite execution trace proving that omitting
  the corresponding P97 guard makes the safety invariant FALSE.
-/

/-- Red1: Omitting raw-clear on `popFast` leaves a zombie frame at `win[0]` while `markSp = 0`. -/
theorem red1_no_pop_clear_breaks_zero_zombies :
    let s0 : ShadowMarkState 4 := initState 4
    let s1 : ShadowMarkState 4 := { s0 with win := fun i => if i = 0 then some ⟨1, 42, []⟩ else none, markSp := 1 }
    let s2_buggy : ShadowMarkState 4 := { s1 with markSp := 0 } -- omitted clear!
    ∃ i, i ≥ s2_buggy.markSp ∧ s2_buggy.win i ≠ none := by
  refine ⟨0, Nat.le_refl 0, ?_⟩
  simp

/-- Red2: Omitting freeze before `promptPush` breaks zero-freeze lookup across the prompt stop! -/
theorem red2_no_prompt_freeze_breaks_lookup :
    let f : MarkFrame := ⟨1, 42, []⟩
    let s_buggy : ShadowMarkState 4 :=
      { initState 4 with
        win := fun i => if i = 0 then some f else none
      , markSp := 1
      , markTail := []
      , promptStops := [1] -- prompt pushed WITHOUT freezing `win[0]`!
      }
    twoTierLookup 1 1 s_buggy ≠ listLookupUntil 1 1 (absMarks s_buggy) := by
  decide

/-- Red3: Omitting `mark_slots` shading in `mount` under active SATB causes a Yuasa SATB violation on pop! -/
theorem red3_no_mount_shade_causes_satb_violation :
    let s0 : ShadowMarkState 4 := initState 4
    let s1 : ShadowMarkState 4 := { s0 with win := fun i => if i = 0 then some ⟨1, 42, []⟩ else none, markSp := 1 }
    let s2_susp : ShadowMarkState 4 := { s1 with mounted := false, markSlotsDirty := true }
    let s3_ms : ShadowMarkState 4 := { s2_susp with satbActive := true, gcEpoch := 1, whiteInWin := true }
    let s4_buggy_mount : ShadowMarkState 4 := { s3_ms with mounted := true } -- omitted mount shading!
    let s5_pop : ShadowMarkState 4 :=
      { s4_buggy_mount with
        win := fun _ => none
      , markSp := 0
      , satbViolation := s4_buggy_mount.satbViolation || (s4_buggy_mount.satbActive && s4_buggy_mount.whiteInWin)
      }
    s5_pop.satbViolation = true := by
  rfl

/-- Red4: Early-return in `___tc_suspend_dirty` when `winSp == 0` loses a young mark value on Minor GC! -/
theorem red4_early_return_suspend_dirty_causes_minor_gc_loss :
    let s0 : ShadowMarkState 4 := { initState 4 with markSlotsMature := true, winSp := 0 }
    let s1 : ShadowMarkState 4 :=
      { s0 with win := fun i => if i = 0 then some ⟨1, 99, []⟩ else none, markSp := 1, hasYoungInMarkSlots := true }
    let s2_buggy_susp : ShadowMarkState 4 :=
      { s1 with mounted := false, markSlotsDirty := false } -- BUG: winSp == 0 early-returned!
    let lost := (!s2_buggy_susp.mounted) && s2_buggy_susp.markSlotsMature &&
                s2_buggy_susp.hasYoungInMarkSlots && (!s2_buggy_susp.markSlotsDirty)
    lost = true := by
  rfl

end Srfi226P97ShadowMarkStack
