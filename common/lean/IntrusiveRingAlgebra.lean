/-!
# Intrusive Circular Doubly-Linked Ring Algebra (Common)

GC-agnostic unbounded algebraic proof that self-resetting `remove!` on an
intrusive circular doubly-linked ring (`define-deq`) preserves the exact
cyclic ring bijection for all remaining nodes and makes repeated removals
on detached nodes strictly idempotent.
-/

namespace Gambit.IntrusiveRingAlgebra

/-- Unbounded intrusive circular doubly-linked ring (`define-deq` in `lib/_thread#.scm`)
    modeling `vm.processor-deq` for an arbitrary list `xs : List α` of waiting
    processors (`(head :: xs).Nodup`):
    `ringNext head xs` maps each node in the cycle `head :: xs` to its cyclic
    successor and every detached node to itself (`y ∉ head :: xs → next y = y`).
    `ringPrev head xs` maps each node to its cyclic predecessor and every detached
    node to itself. -/
def fnUpdate {α : Type} [DecidableEq α] (f : α → α) (k v : α) : α → α :=
  fun x => if x = k then v else f x

def chainNext {α : Type} [DecidableEq α] (first : α) : List α → α → α
  | [], y => y
  | [a], y => if y = a then first else y
  | a :: b :: rest, y => if y = a then b else chainNext first (b :: rest) y

def chainPrev {α : Type} [DecidableEq α] (last : α) : List α → α → α
  | [], y => y
  | [a], y => if y = a then last else y
  | a :: b :: rest, y => if y = b then a else chainPrev last (b :: rest) y

def ringNext {α : Type} [DecidableEq α] (head : α) (xs : List α) : α → α :=
  chainNext head (head :: xs)

def ringPrev {α : Type} [DecidableEq α] (head : α) (xs : List α) : α → α :=
  let last := (head :: xs).getLast (List.cons_ne_nil head xs)
  fun y => if y = head then last else chainPrev last (head :: xs) y

def removeNextSelfReset {α : Type} [DecidableEq α] (nxt prv : α → α) (x : α) : α → α :=
  fnUpdate (fnUpdate nxt (prv x) (nxt x)) x x

def removePrevSelfReset {α : Type} [DecidableEq α] (nxt prv : α → α) (x : α) : α → α :=
  fnUpdate (fnUpdate prv (nxt x) (prv x)) x x

private theorem chainNext_not_mem {α : Type} [DecidableEq α]
    (first : α) : ∀ (l : List α) (y : α), y ∉ l → chainNext first l y = y
  | [], _, _ => rfl
  | [a], y, h => by
    simp only [List.mem_singleton] at h
    simp [chainNext, h]
  | a :: b :: rest, y, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [chainNext, h.1, ↓reduceIte]
    exact chainNext_not_mem first (b :: rest) y (by simp [h.2])

private theorem chainPrev_not_mem {α : Type} [DecidableEq α]
    (last : α) : ∀ (l : List α) (y : α), y ∉ l → chainPrev last l y = y
  | [], _, _ => rfl
  | [a], y, h => by
    simp only [List.mem_singleton] at h
    simp [chainPrev, h]
  | a :: b :: rest, y, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [chainPrev, h.2.1, ↓reduceIte]
    exact chainPrev_not_mem last (b :: rest) y (by simp [h.2])

private theorem chainNext_mem_split {α : Type} [DecidableEq α]
    (first : α) :
    ∀ (l : List α) (p x : α) (r : List α),
      (l ++ p :: x :: r).Nodup →
      chainNext first (l ++ p :: x :: r) x =
        (match r with | [] => first | z :: _ => z) ∧
      chainNext first (l ++ p :: x :: r) p = x ∧
      (∀ y, y ≠ p → y ≠ x →
        chainNext first (l ++ p :: x :: r) y = chainNext first (l ++ p :: r) y)
  | [], p, x, r, hNd => by
    have hpNeX : p ≠ x := by
      simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or] at hNd
      exact hNd.1.1
    cases r with
    | nil =>
      refine ⟨by simp [chainNext, hpNeX.symm], by simp [chainNext], ?_⟩
      intro y hyp hyx; simp [chainNext, hyp, hyx]
    | cons z zs =>
      refine ⟨by simp [chainNext, hpNeX.symm], by simp [chainNext], ?_⟩
      intro y hyp hyx; simp [chainNext, hyp, hyx]
  | a :: as, p, x, r, hNd => by
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at hNd
    have haNeP : a ≠ p := hNd.1.2.1
    have haNeX : a ≠ x := hNd.1.2.2.1
    have ih := chainNext_mem_split first as p x r hNd.2
    cases as with
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.cons_append, List.nil_append, chainNext, haNeX.symm, ↓reduceIte]
        exact ih.1
      · simp [chainNext, haNeP.symm]
      · intro y hyp hyx
        by_cases hya : y = a
        · subst hya; simp [chainNext]
        · simp only [List.cons_append, List.nil_append, chainNext, hya, ↓reduceIte]
          exact ih.2.2 y hyp hyx
    | cons b bs =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.cons_append, chainNext, haNeX.symm, ↓reduceIte]
        exact ih.1
      · simp only [List.cons_append, chainNext, haNeP.symm, ↓reduceIte]
        exact ih.2.1
      · intro y hyp hyx
        by_cases hya : y = a
        · subst hya; simp [chainNext]
        · simp only [List.cons_append, chainNext, hya, ↓reduceIte]
          exact ih.2.2 y hyp hyx

private theorem chainNext_at_p {α : Type} [DecidableEq α]
    (first : α) :
    ∀ (l : List α) (p : α) (r : List α),
      (l ++ p :: r).Nodup →
      chainNext first (l ++ p :: r) p =
        (match r with | [] => first | z :: _ => z)
  | [], p, [], _ => by simp [chainNext]
  | [], p, z :: zs, _ => by simp [chainNext]
  | a :: as, p, r, hNd => by
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at hNd
    have haNeP : a ≠ p := hNd.1.2.1
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append, chainNext, haNeP.symm, ↓reduceIte]
      exact chainNext_at_p first [] p r hNd.2
    | cons b bs =>
      simp only [List.cons_append, chainNext, haNeP.symm, ↓reduceIte]
      exact chainNext_at_p first (b :: bs) p r hNd.2

private theorem chainPrev_mem_split {α : Type} [DecidableEq α]
    (last : α) :
    ∀ (l : List α) (p x : α) (r : List α),
      (l ++ p :: x :: r).Nodup →
      chainPrev last (l ++ p :: x :: r) x = p ∧
      (∀ z zs, r = z :: zs →
        chainPrev last (l ++ p :: x :: r) z = x ∧
        chainPrev last (l ++ p :: r) z = p) ∧
      (∀ y, y ≠ x → (∀ z zs, r = z :: zs → y ≠ z) →
        y ∉ [p] ∨ r ≠ [] →
        chainPrev last (l ++ p :: x :: r) y = chainPrev last (l ++ p :: r) y)
  | [], p, x, r, hNd => by
    simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or] at hNd
    cases r with
    | nil =>
      refine ⟨by simp [chainPrev], ?_, ?_⟩
      · intro z zs h; cases h
      · intro y hyx _ hNotLast
        have hyp : y ≠ p := by
          rcases hNotLast with h | h
          · simpa using h
          · exact absurd rfl h
        simp [chainPrev, hyx, hyp]
    | cons z zs =>
      have hxNeZ : x ≠ z := by
        have := hNd.2
        simp only [List.nodup_cons, List.mem_cons, not_or] at this
        exact this.1.1
      refine ⟨by simp [chainPrev], ?_, ?_⟩
      · intro z' zs' hEq
        injection hEq with h1 h2; subst h1; subst h2
        exact ⟨by simp [chainPrev, hxNeZ.symm], by simp [chainPrev]⟩
      · intro y hyx hyNeZ _
        have hNeZ := hyNeZ z zs rfl
        simp [chainPrev, hyx, hNeZ]
  | a :: as, p, x, r, hNd => by
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at hNd
    have ih := chainPrev_mem_split last as p x r hNd.2
    cases as with
    | nil =>
      have hpNeX : p ≠ x := by
        have := hNd.2
        simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or] at this
        exact this.1.1
      refine ⟨?_, ?_, ?_⟩
      · simp [chainPrev, hpNeX.symm]
      · intro z zs hr
        subst hr
        have hpNeZ : p ≠ z := by
          have := hNd.2
          simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or] at this
          exact this.1.2.1
        have hxNeZ : x ≠ z := by
          have := hNd.2
          simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or] at this
          exact this.2.1.1
        exact ⟨by simp [chainPrev, hpNeZ.symm, hxNeZ.symm], by simp [chainPrev, hpNeZ.symm]⟩
      · intro y hyx hyNeZ _
        by_cases hyp : y = p
        · subst hyp; simp [chainPrev]
        · simp only [List.cons_append, List.nil_append, chainPrev, hyp, ↓reduceIte]
          exact ih.2.2 y hyx hyNeZ (Or.inl (by simpa using hyp))
    | cons b bs =>
      have hbNeX : b ≠ x := by
        have := hNd.2
        simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at this
        exact this.1.2.2.1
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.cons_append, chainPrev, hbNeX.symm, ↓reduceIte]
        exact ih.1
      · intro z zs hr
        subst hr
        have hbNeZ : b ≠ z := by
          have := hNd.2
          simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at this
          exact this.1.2.2.2.1
        have h := ih.2.1 z zs rfl
        exact ⟨by simp only [List.cons_append, chainPrev, hbNeZ.symm, ↓reduceIte]; exact h.1,
               by simp only [List.cons_append, chainPrev, hbNeZ.symm, ↓reduceIte]; exact h.2⟩
      · intro y hyx hyNeZ hNotLast
        by_cases hyb : y = b
        · subst hyb; simp [chainPrev]
        · simp only [List.cons_append, chainPrev, hyb, ↓reduceIte]
          exact ih.2.2 y hyx hyNeZ hNotLast

/-- Unbounded intrusive `define-deq` `,remove!` self-reset theorem (`lib/_thread#.scm`):
    For ANY sentinel `head`, ANY waiting-processor list `xs` with `(head :: xs).Nodup`,
    and ANY non-head processor `x ≠ head`:
    1. Removing `x` via self-resetting `remove!` yields the exact ring of `xs.erase x`
       (`removeNextSelfReset = ringNext head (xs.erase x)` and
        `removePrevSelfReset = ringPrev head (xs.erase x)`), preserving every other
       waiting processor in `vm.processor-deq` with zero orphaned/wiped cores;
    2. Removing an already-detached processor `x ∉ xs` (e.g., post-select `##wait!`
       after `##add-thread-to-run-queue-of-some-processor` or `##wait-abort!`) is
       strictly the identity map on both `next` and `prev` (100% idempotent). -/
theorem intrusive_deq_self_reset_remove_preserves_ring_and_is_idempotent
    {α : Type} [DecidableEq α] (head : α) (xs : List α) (x : α)
    (hNd : (head :: xs).Nodup) (hxNe : x ≠ head) :
    removeNextSelfReset (ringNext head xs) (ringPrev head xs) x =
      ringNext head (xs.erase x) ∧
    removePrevSelfReset (ringNext head xs) (ringPrev head xs) x =
      ringPrev head (xs.erase x) ∧
    (x ∉ xs →
      removeNextSelfReset (ringNext head xs) (ringPrev head xs) x = ringNext head xs ∧
      removePrevSelfReset (ringNext head xs) (ringPrev head xs) x = ringPrev head xs) := by
  by_cases hxIn : x ∈ xs
  · obtain ⟨l, r, hSplit⟩ := List.append_of_mem hxIn
    subst hSplit
    have hErase : (l ++ x :: r).erase x = l ++ r := by
      have hNdXs : (l ++ x :: r).Nodup := (List.nodup_cons.mp hNd).2
      have hxNotL : x ∉ l := by
        intro hMem
        have := List.nodup_append.mp hNdXs
        exact this.2.2 x hMem x (List.mem_cons_self) rfl
      have hEraseAux : ∀ (us : List α), x ∉ us → (us ++ x :: r).erase x = us ++ r := by
        intro us; induction us with
        | nil => intro _; simp
        | cons u us' ih =>
          intro hNot
          simp only [List.mem_cons, not_or] at hNot
          have hNe : (u == x) = false := beq_false_of_ne (Ne.symm hNot.1)
          simp only [List.cons_append, List.erase_cons, hNe]
          exact congrArg (u :: ·) (ih hNot.2)
      exact hEraseAux l hxNotL
    rw [hErase]
    have hPreEx : ∀ (a : α) (as : List α), ∃ pre p, a :: as = pre ++ [p] := by
      intro a as
      induction as generalizing a with
      | nil => exact ⟨[], a, rfl⟩
      | cons b bs ih =>
        obtain ⟨pre', p', h'⟩ := ih b
        exact ⟨a :: pre', p', by simp [h']⟩
    obtain ⟨pre, p, hPre⟩ := hPreEx head l
    have hCycOld : head :: (l ++ x :: r) = pre ++ p :: x :: r := by
      calc head :: (l ++ x :: r) = (head :: l) ++ x :: r := rfl
        _ = (pre ++ [p]) ++ x :: r := by rw [hPre]
        _ = pre ++ p :: x :: r := by simp [List.append_assoc]
    have hCycNew : head :: (l ++ r) = pre ++ p :: r := by
      calc head :: (l ++ r) = (head :: l) ++ r := rfl
        _ = (pre ++ [p]) ++ r := by rw [hPre]
        _ = pre ++ p :: r := by simp [List.append_assoc]
    have hNdOld : (pre ++ p :: x :: r).Nodup := hCycOld ▸ hNd
    have hNdNew : (pre ++ p :: r).Nodup := by
      have h1 := List.nodup_append.mp hNdOld
      have h2 := List.nodup_cons.mp h1.2.1
      have h3 := List.nodup_cons.mp h2.2
      rw [List.nodup_append]
      refine ⟨h1.1, List.nodup_cons.mpr ⟨?_, h3.2⟩, ?_⟩
      · intro hpR; exact h2.1 (List.mem_cons_of_mem x hpR)
      · intro a ha b hb
        apply h1.2.2 a ha b
        rcases List.mem_cons.mp hb with rfl | hbR
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem p (List.mem_cons_of_mem x hbR)
    have hNxtSplit := chainNext_mem_split head pre p x r hNdOld
    have hNxtAtP := chainNext_at_p head pre p r hNdNew
    let hLastOld := (head :: (l ++ x :: r)).getLast (List.cons_ne_nil _ _)
    have hPrvSplit := chainPrev_mem_split hLastOld pre p x r hNdOld
    have hPrvX : ringPrev head (l ++ x :: r) x = p := by
      simp only [ringPrev, hxNe, ↓reduceIte]
      change chainPrev hLastOld (head :: (l ++ x :: r)) x = p
      rw [hCycOld]
      exact hPrvSplit.1
    have hNxtX : ringNext head (l ++ x :: r) x = r.headD head := by
      simp only [ringNext, hCycOld]
      cases r <;> simpa [List.headD] using hNxtSplit.1
    have hpNeX : p ≠ x := by
      have h1 := List.nodup_append.mp hNdOld
      exact fun hEq => (List.nodup_cons.mp h1.2.1).1 (hEq ▸ List.mem_cons_self)
    refine ⟨?_, ?_, fun hNot => absurd hxIn hNot⟩
    · funext y
      simp only [removeNextSelfReset, fnUpdate, hPrvX, ringNext, hCycOld, hCycNew]
      by_cases hyx : y = x
      · subst y
        simp only [↓reduceIte]
        have hxNotNew : x ∉ pre ++ p :: r := by
          intro hMem
          have h1 := List.nodup_append.mp hNdOld
          rcases List.mem_append.mp hMem with hInPre | hInPR
          · exact h1.2.2 x hInPre x (List.mem_cons_of_mem p List.mem_cons_self) rfl
          · rcases List.mem_cons.mp hInPR with rfl | hInR
            · exact hpNeX rfl
            · exact (List.nodup_cons.mp (List.nodup_cons.mp h1.2.1).2).1 hInR
        exact (chainNext_not_mem head (pre ++ p :: r) x hxNotNew).symm
      · by_cases hyp : y = p
        · subst y; simp only [hyx, ↓reduceIte]; exact hNxtSplit.1.trans hNxtAtP.symm
        · simp only [hyx, hyp, ↓reduceIte]; exact hNxtSplit.2.2 y hyp hyx
    · funext y
      simp only [removePrevSelfReset, fnUpdate, hNxtX]
      by_cases hyx : y = x
      · subst y
        simp only [↓reduceIte, ringPrev, hxNe]
        have hxNotNew : x ∉ head :: (l ++ r) := by
          rw [hCycNew]
          intro hMem
          have h1 := List.nodup_append.mp hNdOld
          rcases List.mem_append.mp hMem with hInPre | hInPR
          · exact h1.2.2 x hInPre x (List.mem_cons_of_mem p List.mem_cons_self) rfl
          · rcases List.mem_cons.mp hInPR with rfl | hInR
            · exact hpNeX rfl
            · exact (List.nodup_cons.mp (List.nodup_cons.mp h1.2.1).2).1 hInR
        exact (chainPrev_not_mem _ (head :: (l ++ r)) x hxNotNew).symm
      · cases r with
        | nil =>
          have hNewLast : (head :: (l ++ [])).getLast (List.cons_ne_nil _ _) = p := by
            have h1 : ∀ (us : List α) (h : (us ++ [p]) ≠ []), (us ++ [p]).getLast h = p := by
              intro us; induction us with
              | nil => intro _; rfl
              | cons u us' ih =>
                intro h
                have h' : (u :: (us' ++ [p])).getLast (List.cons_ne_nil _ _) =
                    (us' ++ [p]).getLast (List.append_ne_nil_of_right_ne_nil us' (List.cons_ne_nil _ _)) :=
                  List.getLast_cons _
                exact h'.trans (ih _)
            have h2 := h1 pre (List.append_ne_nil_of_right_ne_nil pre (List.cons_ne_nil _ _))
            have h3 : (head :: (l ++ [])).getLast (List.cons_ne_nil _ _) =
                (pre ++ [p]).getLast (List.append_ne_nil_of_right_ne_nil pre (List.cons_ne_nil _ _)) := by
              congr 1
            exact h3.trans h2
          by_cases hyh : y = head
          · subst y
            simp only [hyx, List.headD, ↓reduceIte]
            rw [hPrvX]
            simp only [ringPrev, ↓reduceIte, hNewLast]
          · simp only [hyx, hyh, List.headD, ↓reduceIte, ringPrev]
            generalize ((head :: (l ++ [x])).getLast (List.cons_ne_nil _ _)) = lOld
            generalize ((head :: (l ++ [])).getLast (List.cons_ne_nil _ _)) = lNew
            by_cases hyp : y = p
            · subst y
              rw [hCycOld, hCycNew]
              cases pre with
              | nil =>
                have : head = p := by
                  have := congrArg List.head? hPre; simp at this; exact this
                exact absurd this.symm hyh
              | cons q qs =>
                have hSame : ∀ (u : α) (us : List α) (l1 l2 : α),
                    (u :: us ++ [p, x]).Nodup →
                    chainPrev l1 (u :: us ++ p :: [x]) p = chainPrev l2 (u :: us ++ [p]) p := by
                  intro u us l1 l2 hU
                  induction us generalizing u with
                  | nil => simp [chainPrev]
                  | cons v vs ihU =>
                    have hNd' := List.nodup_cons.mp hU
                    have hvNeP : v ≠ p := by
                      intro hv; subst hv
                      exact (List.nodup_cons.mp hNd'.2).1 (by simp)
                    simp only [List.cons_append, chainPrev, hvNeP.symm, ↓reduceIte]
                    exact ihU v hNd'.2
                exact hSame q qs lOld lNew hNdOld
            · rw [hCycOld, hCycNew]
              by_cases hyPre : y ∈ pre
              · have hStep : ∀ (a : α) (as t1 t2 : List α) (l1 l2 : α),
                    y ∈ as → y ≠ a →
                    chainPrev l1 (a :: as ++ t1) y = chainPrev l2 (a :: as ++ t2) y := by
                  intro a as t1 t2 l1 l2
                  induction as generalizing a with
                  | nil => intro h; cases h
                  | cons b bs ihB =>
                    intro hInB hyNeA
                    by_cases hyb : y = b
                    · subst hyb; simp [chainPrev]
                    · simp only [List.cons_append, chainPrev, hyb, ↓reduceIte]
                      exact ihB b (by rcases List.mem_cons.mp hInB with rfl | h2; exact absurd rfl hyb; exact h2) hyb
                cases pre with
                | nil => cases hyPre
                | cons w ws =>
                  have hwEq : w = head := by
                    have := congrArg List.head? hPre; simpa using this.symm
                  subst w
                  have hyInWs : y ∈ ws := by
                    rcases List.mem_cons.mp hyPre with rfl | hIn
                    · exact absurd rfl hyh
                    · exact hIn
                  exact hStep head ws (p :: [x]) [p] lOld lNew hyInWs hyh
              · have hNotOld : y ∉ pre ++ p :: [x] := by simp [hyPre, hyp, hyx]
                have hNotNew : y ∉ pre ++ [p] := by simp [hyPre, hyp]
                rw [chainPrev_not_mem _ _ y hNotOld, chainPrev_not_mem _ _ y hNotNew]
        | cons z zs =>
          have hLastApp : ∀ (us vs : List α) (hv : vs ≠ []),
              (us ++ vs).getLast (List.append_ne_nil_of_right_ne_nil us hv) = vs.getLast hv := by
            intro us vs hv
            induction us with
            | nil => rfl
            | cons u us' ih =>
              simp only [List.cons_append]
              rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil us' hv)]
              exact ih
          have hLastEq :
              (head :: (l ++ x :: z :: zs)).getLast (List.cons_ne_nil _ _) =
              (head :: (l ++ z :: zs)).getLast (List.cons_ne_nil _ _) := by
            have h1 : (head :: (l ++ x :: z :: zs)).getLast (List.cons_ne_nil _ _) =
                (z :: zs).getLast (List.cons_ne_nil _ _) := by
              rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil _ _))]
              rw [hLastApp l (x :: z :: zs) (List.cons_ne_nil _ _)]
              exact List.getLast_cons (List.cons_ne_nil _ _)
            have h2 : (head :: (l ++ z :: zs)).getLast (List.cons_ne_nil _ _) =
                (z :: zs).getLast (List.cons_ne_nil _ _) := by
              rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil _ _))]
              exact hLastApp l (z :: zs) (List.cons_ne_nil _ _)
            exact h1.trans h2.symm
          have hNeHeadZ : z ≠ head := by
            intro hz
            have := (List.nodup_cons.mp hNd).1
            rw [hz] at this
            exact this (by simp)
          by_cases hyz : y = z
          · subst y
            simp only [hyx, List.headD, ↓reduceIte]
            rw [hPrvX]
            simp only [ringPrev, hNeHeadZ, ↓reduceIte]
            rw [← hLastEq]
            change p = chainPrev hLastOld (head :: (l ++ z :: zs)) z
            rw [hCycNew]
            exact (hPrvSplit.2.1 z zs rfl).2.symm
          · by_cases hyh : y = head
            · subst y; simp only [hyx, hyz, List.headD, ↓reduceIte, ringPrev, hLastEq]
            · simp only [hyx, hyz, hyh, List.headD, ↓reduceIte, ringPrev]
              rw [← hLastEq]
              change chainPrev hLastOld (head :: (l ++ x :: z :: zs)) y =
                     chainPrev hLastOld (head :: (l ++ z :: zs)) y
              rw [hCycOld, hCycNew]
              exact hPrvSplit.2.2 y hyx
                (fun z' zs' hEq => by injection hEq with h1; subst h1; exact hyz)
                (Or.inr (List.cons_ne_nil z zs))
  · have hxNotMem : x ∉ head :: xs := by simp [hxNe, hxIn]
    have hNx : ringNext head xs x = x := chainNext_not_mem head (head :: xs) x hxNotMem
    have hPx : ringPrev head xs x = x := by
      simp only [ringPrev, hxNe, ↓reduceIte]
      exact chainPrev_not_mem _ (head :: xs) x hxNotMem
    have hIdN : removeNextSelfReset (ringNext head xs) (ringPrev head xs) x = ringNext head xs := by
      funext y
      simp only [removeNextSelfReset, fnUpdate, hNx, hPx]
      by_cases hyx : y = x
      · subst hyx; simp [hNx]
      · simp [hyx]
    have hIdP : removePrevSelfReset (ringNext head xs) (ringPrev head xs) x = ringPrev head xs := by
      funext y
      simp only [removePrevSelfReset, fnUpdate, hNx, hPx]
      by_cases hyx : y = x
      · subst hyx; simp [hPx]
      · simp [hyx]
    have hErase : xs.erase x = xs := List.erase_of_not_mem hxIn
    rw [hErase]
    exact ⟨hIdN, hIdP, fun _ => ⟨hIdN, hIdP⟩⟩


end Gambit.IntrusiveRingAlgebra
