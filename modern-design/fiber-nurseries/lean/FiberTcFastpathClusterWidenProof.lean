/-!
  FiberP99TcFastpathClusterWidenProof.lean

  Unbounded formal mathematical model and safety/liveness proofs for:
  1. Unified `tc`-aware zero-hop C fast paths (`fiber_set_tc_inline`,
     Detach-Before-Publish, Dekker Reclaim-Win-Only-Restore, and
     Freelist-Clear + Mount-After-Oneshot-Win).
  2. Saturation-aware Cluster-1 I/O widening (`fiber_io_wake_sleeper_elastic`,
     `fiber_io_steal_skip`, and `fiber_io_dispatch_batch_inline`) eliminating
     the bistable Cluster-0 saturation trap while preserving small-load
     cluster locality and deadlock-free E-core fallback.

  Zero `sorry`, zero warnings (`lean -DwarningAsError=true`), completely
  unbounded in carrier count, fiber count, `tc` IDs, GC epochs, and cluster
  dimensions.
-/

namespace FiberTcFastpathClusterWiden

abbrev CarrierId := Nat
abbrev TcId := Nat
abbrev FkId := Nat
abbrev Epoch := Nat

inductive FkState where
  | inPool (c : CarrierId) (zombieTc : Option TcId)
  | published (tc : Option TcId)
  | claimed (c : CarrierId) (tc : Option TcId)
  deriving DecidableEq, Repr

structure TcGcMeta where
  shadedEpoch : Epoch
  dirtyCard   : Bool
  hasYoungRef : Bool
  deriving DecidableEq, Repr

structure RuntimeState where
  gcEpoch      : Epoch
  satbActive   : Bool
  carrierTc    : CarrierId -> Option TcId
  fkState      : FkId -> FkState
  tcMeta       : TcId -> TcGcMeta

def ExclusiveMount (s : RuntimeState) : Prop :=
  ∀ c1 c2 t, s.carrierTc c1 = some t -> s.carrierTc c2 = some t -> c1 = c2

def MountedDisjointFromFk (s : RuntimeState) : Prop :=
  ∀ c fk t, s.carrierTc c = some t ->
    (∀ t', s.fkState fk = FkState.published (some t') -> t ≠ t') ∧
    (∀ c' t', s.fkState fk = FkState.claimed c' (some t') -> t ≠ t')

def ZeroFreelistZombieTc (s : RuntimeState) : Prop :=
  ∀ fk c z, s.fkState fk = FkState.inPool c z -> z = none

def UniqueFkTc (s : RuntimeState) : Prop :=
  ∀ fk1 fk2 t,
    (s.fkState fk1 = FkState.published (some t) ∨ ∃ c1, s.fkState fk1 = FkState.claimed c1 (some t)) ->
    (s.fkState fk2 = FkState.published (some t) ∨ ∃ c2, s.fkState fk2 = FkState.claimed c2 (some t)) ->
    fk1 = fk2

def SatbMountedShaded (s : RuntimeState) : Prop :=
  s.satbActive = true -> ∀ c t, s.carrierTc c = some t -> (s.tcMeta t).shadedEpoch = s.gcEpoch

def SuspendedYoungDirty (s : RuntimeState) : Prop :=
  ∀ fk t,
    (s.fkState fk = FkState.published (some t) ∨ ∃ c, s.fkState fk = FkState.claimed c (some t)) ->
    (s.tcMeta t).hasYoungRef = true ->
    (s.tcMeta t).dirtyCard = true

structure SafeState (s : RuntimeState) : Prop where
  exclMount   : ExclusiveMount s
  disjointFk  : MountedDisjointFromFk s
  zeroZombie  : ZeroFreelistZombieTc s
  uniqueFk    : UniqueFkTc s
  satbShaded  : SatbMountedShaded s
  suspDirty   : SuspendedYoungDirty s

def upd {α β : Type} [DecidableEq α] (f : α -> β) (k : α) (v : β) : α -> β :=
  fun x => if x = k then v else f x

def applySuspendDirty (tm : TcId -> TcGcMeta) (ot : Option TcId) : TcId -> TcGcMeta :=
  match ot with
  | none   => tm
  | some t => upd tm t { tm t with dirtyCard := true }

def applyMountBarrier (satb : Bool) (ep : Epoch) (tm : TcId -> TcGcMeta) (nt : Option TcId) :
    TcId -> TcGcMeta :=
  match nt with
  | none   => tm
  | some t => if satb then upd tm t { tm t with shadedEpoch := ep } else tm

def stepYieldNoop (s : RuntimeState) : RuntimeState := s

theorem stepYieldNoop_preserves_safe (s : RuntimeState) (hs : SafeState s) :
    SafeState (stepYieldNoop s) := hs

def stepDetachAndPublish (s : RuntimeState) (c : CarrierId) (fk : FkId) : RuntimeState :=
  let curTc := s.carrierTc c
  { s with
    carrierTc := upd s.carrierTc c none
    fkState   := upd s.fkState fk (FkState.published curTc)
    tcMeta    := applySuspendDirty s.tcMeta curTc }

theorem stepDetachAndPublish_preserves_safe
    (s : RuntimeState) (c : CarrierId) (fk : FkId)
    (hs : SafeState s) :
    SafeState (stepDetachAndPublish s c fk) := by
  constructor
  · intro c1 c2 t h1 h2
    simp only [stepDetachAndPublish, upd] at h1 h2
    split at h1
    · cases h1
    · split at h2
      · cases h2
      · exact hs.exclMount c1 c2 t h1 h2
  · intro c1 fk1 t h1
    simp only [stepDetachAndPublish, upd] at h1
    split at h1
    · cases h1
    · rename_i hne
      constructor
      · intro t' hpub
        simp only [stepDetachAndPublish, upd] at hpub
        split at hpub
        · injection hpub with hcur
          intro heq
          subst heq
          exact hne (hs.exclMount c1 c t h1 hcur)
        · exact (hs.disjointFk c1 fk1 t h1).1 t' hpub
      · intro c' t' hcl
        simp only [stepDetachAndPublish, upd] at hcl
        split at hcl
        · cases hcl
        · exact (hs.disjointFk c1 fk1 t h1).2 c' t' hcl
  · intro fk1 c1 z hin
    simp only [stepDetachAndPublish, upd] at hin
    split at hin
    · cases hin
    · exact hs.zeroZombie fk1 c1 z hin
  · intro fk1 fk2 t h1 h2
    simp only [stepDetachAndPublish, upd] at h1 h2
    by_cases he1 : fk1 = fk <;> by_cases he2 : fk2 = fk
    · exact he1.trans he2.symm
    · simp only [he1, ↓reduceIte] at h1
      simp only [he2, ↓reduceIte] at h2
      have hcur : s.carrierTc c = some t := by
        rcases h1 with h1a | ⟨_, h1b⟩
        · injection h1a
        · cases h1b
      rcases h2 with h2a | ⟨c2, h2b⟩
      · exact False.elim ((hs.disjointFk c fk2 t hcur).1 t h2a rfl)
      · exact False.elim ((hs.disjointFk c fk2 t hcur).2 c2 t h2b rfl)
    · simp only [he1, ↓reduceIte] at h1
      simp only [he2, ↓reduceIte] at h2
      have hcur : s.carrierTc c = some t := by
        rcases h2 with h2a | ⟨_, h2b⟩
        · injection h2a
        · cases h2b
      rcases h1 with h1a | ⟨c1, h1b⟩
      · exact False.elim ((hs.disjointFk c fk1 t hcur).1 t h1a rfl)
      · exact False.elim ((hs.disjointFk c fk1 t hcur).2 c1 t h1b rfl)
    · simp only [he1, ↓reduceIte] at h1
      simp only [he2, ↓reduceIte] at h2
      exact hs.uniqueFk fk1 fk2 t h1 h2
  · intro hsatb c1 t h1
    simp only [stepDetachAndPublish, upd] at h1
    split at h1
    · cases h1
    · have hOrig := hs.satbShaded hsatb c1 t h1
      simp only [stepDetachAndPublish, applySuspendDirty]
      cases hct : s.carrierTc c with
      | none => exact hOrig
      | some tc0 =>
        simp only [upd]
        split
        · rename_i heq; subst heq; exact hOrig
        · exact hOrig
  · intro fk1 t hlive hy
    simp only [stepDetachAndPublish, upd] at hlive
    by_cases he : fk1 = fk
    · simp only [he, ↓reduceIte] at hlive
      have hcur : s.carrierTc c = some t := by
        rcases hlive with ha | ⟨_, hb⟩
        · injection ha
        · cases hb
      simp only [stepDetachAndPublish, applySuspendDirty, hcur, upd, ↓reduceIte]
    · simp only [he, ↓reduceIte] at hlive
      simp only [stepDetachAndPublish, applySuspendDirty] at hy ⊢
      cases hct : s.carrierTc c with
      | none =>
        simp only [hct] at hy
        exact hs.suspDirty fk1 t hlive hy
      | some tc0 =>
        simp only [hct, upd] at hy ⊢
        by_cases hteq : t = tc0
        · simp only [hteq, ↓reduceIte]
        · simp only [hteq, ↓reduceIte] at hy ⊢
          exact hs.suspDirty fk1 t hlive hy

def stepClaimFk (s : RuntimeState) (c : CarrierId) (fk : FkId) (ot : Option TcId) : RuntimeState :=
  { s with fkState := upd s.fkState fk (FkState.claimed c ot) }

theorem stepClaimFk_preserves_safe
    (s : RuntimeState) (c : CarrierId) (fk : FkId) (ot : Option TcId)
    (hs : SafeState s)
    (hPub : s.fkState fk = FkState.published ot) :
    SafeState (stepClaimFk s c fk ot) := by
  constructor
  · exact hs.exclMount
  · intro c1 fk1 t h1
    constructor
    · intro t' hpub1
      simp only [stepClaimFk, upd] at hpub1
      split at hpub1
      · cases hpub1
      · exact (hs.disjointFk c1 fk1 t h1).1 t' hpub1
    · intro c' t' hcl1
      simp only [stepClaimFk, upd] at hcl1
      split at hcl1
      · injection hcl1 with _ hteq
        subst hteq
        exact (hs.disjointFk c1 fk t h1).1 t' hPub
      · exact (hs.disjointFk c1 fk1 t h1).2 c' t' hcl1
  · intro fk1 c1 z hin
    simp only [stepClaimFk, upd] at hin
    split at hin
    · cases hin
    · exact hs.zeroZombie fk1 c1 z hin
  · intro fk1 fk2 t h1 h2
    have h1' : s.fkState fk1 = FkState.published (some t) ∨ ∃ c1, s.fkState fk1 = FkState.claimed c1 (some t) := by
      simp only [stepClaimFk, upd] at h1
      by_cases he : fk1 = fk
      · simp only [he, ↓reduceIte] at h1
        rcases h1 with ha | ⟨_, hb⟩
        · cases ha
        · injection hb with _ hteq; left; rw [he, hPub, hteq]
      · simp only [he, ↓reduceIte] at h1; exact h1
    have h2' : s.fkState fk2 = FkState.published (some t) ∨ ∃ c2, s.fkState fk2 = FkState.claimed c2 (some t) := by
      simp only [stepClaimFk, upd] at h2
      by_cases he : fk2 = fk
      · simp only [he, ↓reduceIte] at h2
        rcases h2 with ha | ⟨_, hb⟩
        · cases ha
        · injection hb with _ hteq; left; rw [he, hPub, hteq]
      · simp only [he, ↓reduceIte] at h2; exact h2
    exact hs.uniqueFk fk1 fk2 t h1' h2'
  · exact hs.satbShaded
  · intro fk1 t hlive hy
    have hlive' : s.fkState fk1 = FkState.published (some t) ∨ ∃ c1, s.fkState fk1 = FkState.claimed c1 (some t) := by
      simp only [stepClaimFk, upd] at hlive
      by_cases he : fk1 = fk
      · simp only [he, ↓reduceIte] at hlive
        rcases hlive with ha | ⟨_, hb⟩
        · cases ha
        · injection hb with _ hteq; left; rw [he, hPub, hteq]
      · simp only [he, ↓reduceIte] at hlive; exact hlive
    exact hs.suspDirty fk1 t hlive' hy

def stepDekkerReclaimWin (s : RuntimeState) (c : CarrierId) (fk : FkId) (ot : Option TcId) :
    RuntimeState :=
  { s with
    carrierTc := upd s.carrierTc c ot
    fkState   := upd s.fkState fk (FkState.inPool c none)
    tcMeta    := applyMountBarrier s.satbActive s.gcEpoch s.tcMeta ot }

theorem stepDekkerReclaimWin_preserves_safe
    (s : RuntimeState) (c : CarrierId) (fk : FkId) (ot : Option TcId)
    (hs : SafeState s)
    (hPub : s.fkState fk = FkState.published ot) :
    SafeState (stepDekkerReclaimWin s c fk ot) := by
  constructor
  · intro c1 c2 t h1 h2
    simp only [stepDekkerReclaimWin, upd] at h1 h2
    by_cases hc1 : c1 = c <;> by_cases hc2 : c2 = c
    · exact hc1.trans hc2.symm
    · simp only [hc1, ↓reduceIte] at h1
      simp only [hc2, ↓reduceIte] at h2
      subst h1
      exact False.elim ((hs.disjointFk c2 fk t h2).1 t hPub rfl)
    · simp only [hc1, ↓reduceIte] at h1
      simp only [hc2, ↓reduceIte] at h2
      subst h2
      exact False.elim ((hs.disjointFk c1 fk t h1).1 t hPub rfl)
    · simp only [hc1, ↓reduceIte] at h1
      simp only [hc2, ↓reduceIte] at h2
      exact hs.exclMount c1 c2 t h1 h2
  · intro c1 fk1 t h1
    simp only [stepDekkerReclaimWin, upd] at h1
    by_cases hc1 : c1 = c
    · simp only [hc1, ↓reduceIte] at h1
      subst h1
      constructor
      · intro t' hpub1
        simp only [stepDekkerReclaimWin, upd] at hpub1
        split at hpub1
        · cases hpub1
        · rename_i hfkne
          intro heq; subst heq
          exact hfkne (hs.uniqueFk fk1 fk t (Or.inl hpub1) (Or.inl hPub))
      · intro c' t' hcl1
        simp only [stepDekkerReclaimWin, upd] at hcl1
        split at hcl1
        · cases hcl1
        · rename_i hfkne
          intro heq; subst heq
          exact hfkne (hs.uniqueFk fk1 fk t (Or.inr ⟨c', hcl1⟩) (Or.inl hPub))
    · simp only [hc1, ↓reduceIte] at h1
      constructor
      · intro t' hpub1
        simp only [stepDekkerReclaimWin, upd] at hpub1
        split at hpub1
        · cases hpub1
        · exact (hs.disjointFk c1 fk1 t h1).1 t' hpub1
      · intro c' t' hcl1
        simp only [stepDekkerReclaimWin, upd] at hcl1
        split at hcl1
        · cases hcl1
        · exact (hs.disjointFk c1 fk1 t h1).2 c' t' hcl1
  · intro fk1 c1 z hin
    simp only [stepDekkerReclaimWin, upd] at hin
    split at hin
    · injection hin with _ hz; exact hz.symm
    · exact hs.zeroZombie fk1 c1 z hin
  · intro fk1 fk2 t h1 h2
    simp only [stepDekkerReclaimWin, upd] at h1 h2
    by_cases he1 : fk1 = fk
    · simp only [he1, ↓reduceIte] at h1
      rcases h1 with ha | ⟨_, hb⟩ <;> cases ‹_›
    · by_cases he2 : fk2 = fk
      · simp only [he2, ↓reduceIte] at h2
        rcases h2 with ha | ⟨_, hb⟩ <;> cases ‹_›
      · simp only [he1, ↓reduceIte] at h1
        simp only [he2, ↓reduceIte] at h2
        exact hs.uniqueFk fk1 fk2 t h1 h2
  · intro hsatb c1 t h1
    dsimp [stepDekkerReclaimWin] at hsatb
    simp only [stepDekkerReclaimWin, upd] at h1
    by_cases hc1 : c1 = c
    · simp only [hc1, ↓reduceIte] at h1
      simp only [stepDekkerReclaimWin, applyMountBarrier, h1, hsatb, ↓reduceIte, upd]
    · simp only [hc1, ↓reduceIte] at h1
      have hOrig := hs.satbShaded hsatb c1 t h1
      simp only [stepDekkerReclaimWin, applyMountBarrier]
      cases ot with
      | none => exact hOrig
      | some t0 =>
        simp only [hsatb, ↓reduceIte, upd]
        by_cases ht : t = t0
        · simp only [ht, ↓reduceIte]
        · simp only [ht, ↓reduceIte]; exact hOrig
  · intro fk1 t hlive hy
    simp only [stepDekkerReclaimWin, upd] at hlive
    by_cases he : fk1 = fk
    · simp only [he, ↓reduceIte] at hlive
      rcases hlive with ha | ⟨_, hb⟩ <;> cases ‹_›
    · simp only [he, ↓reduceIte] at hlive
      have hOrigDirty := hs.suspDirty fk1 t hlive
      simp only [stepDekkerReclaimWin, applyMountBarrier] at hy ⊢
      cases ot with
      | none => exact hOrigDirty hy
      | some t0 =>
        cases hsatb : s.satbActive <;> simp only [hsatb, Bool.false_eq_true, ↓reduceIte] at hy ⊢
        · exact hOrigDirty hy
        · simp only [upd] at hy ⊢
          split at hy
          · rename_i heq; subst heq
            simp only [↓reduceIte]
            exact hOrigDirty hy
          · rename_i hne
            simp only [hne, ↓reduceIte]
            exact hOrigDirty hy

def stepRecycleAndMountOneshot (s : RuntimeState) (c : CarrierId) (fk : FkId) (ot : Option TcId) :
    RuntimeState :=
  { s with
    carrierTc := upd s.carrierTc c ot
    fkState   := upd s.fkState fk (FkState.inPool c none)
    tcMeta    := applyMountBarrier s.satbActive s.gcEpoch s.tcMeta ot }

theorem stepRecycleAndMountOneshot_preserves_safe
    (s : RuntimeState) (c : CarrierId) (fk : FkId) (ot : Option TcId)
    (hs : SafeState s)
    (hClaimed : s.fkState fk = FkState.claimed c ot) :
    SafeState (stepRecycleAndMountOneshot s c fk ot) := by
  constructor
  · intro c1 c2 t h1 h2
    simp only [stepRecycleAndMountOneshot, upd] at h1 h2
    by_cases hc1 : c1 = c <;> by_cases hc2 : c2 = c
    · exact hc1.trans hc2.symm
    · simp only [hc1, ↓reduceIte] at h1
      simp only [hc2, ↓reduceIte] at h2
      subst h1
      exact False.elim ((hs.disjointFk c2 fk t h2).2 c t hClaimed rfl)
    · simp only [hc1, ↓reduceIte] at h1
      simp only [hc2, ↓reduceIte] at h2
      subst h2
      exact False.elim ((hs.disjointFk c1 fk t h1).2 c t hClaimed rfl)
    · simp only [hc1, ↓reduceIte] at h1
      simp only [hc2, ↓reduceIte] at h2
      exact hs.exclMount c1 c2 t h1 h2
  · intro c1 fk1 t h1
    simp only [stepRecycleAndMountOneshot, upd] at h1
    by_cases hc1 : c1 = c
    · simp only [hc1, ↓reduceIte] at h1
      subst h1
      constructor
      · intro t' hpub1
        simp only [stepRecycleAndMountOneshot, upd] at hpub1
        split at hpub1
        · cases hpub1
        · rename_i hfkne
          intro heq; subst heq
          exact hfkne (hs.uniqueFk fk1 fk t (Or.inl hpub1) (Or.inr ⟨c, hClaimed⟩))
      · intro c' t' hcl1
        simp only [stepRecycleAndMountOneshot, upd] at hcl1
        split at hcl1
        · cases hcl1
        · rename_i hfkne
          intro heq; subst heq
          exact hfkne (hs.uniqueFk fk1 fk t (Or.inr ⟨c', hcl1⟩) (Or.inr ⟨c, hClaimed⟩))
    · simp only [hc1, ↓reduceIte] at h1
      constructor
      · intro t' hpub1
        simp only [stepRecycleAndMountOneshot, upd] at hpub1
        split at hpub1
        · cases hpub1
        · exact (hs.disjointFk c1 fk1 t h1).1 t' hpub1
      · intro c' t' hcl1
        simp only [stepRecycleAndMountOneshot, upd] at hcl1
        split at hcl1
        · cases hcl1
        · exact (hs.disjointFk c1 fk1 t h1).2 c' t' hcl1
  · intro fk1 c1 z hin
    simp only [stepRecycleAndMountOneshot, upd] at hin
    split at hin
    · injection hin with _ hz; exact hz.symm
    · exact hs.zeroZombie fk1 c1 z hin
  · intro fk1 fk2 t h1 h2
    simp only [stepRecycleAndMountOneshot, upd] at h1 h2
    by_cases he1 : fk1 = fk
    · simp only [he1, ↓reduceIte] at h1
      rcases h1 with ha | ⟨_, hb⟩ <;> cases ‹_›
    · by_cases he2 : fk2 = fk
      · simp only [he2, ↓reduceIte] at h2
        rcases h2 with ha | ⟨_, hb⟩ <;> cases ‹_›
      · simp only [he1, ↓reduceIte] at h1
        simp only [he2, ↓reduceIte] at h2
        exact hs.uniqueFk fk1 fk2 t h1 h2
  · intro hsatb c1 t h1
    dsimp [stepRecycleAndMountOneshot] at hsatb
    simp only [stepRecycleAndMountOneshot, upd] at h1
    by_cases hc1 : c1 = c
    · simp only [hc1, ↓reduceIte] at h1
      simp only [stepRecycleAndMountOneshot, applyMountBarrier, h1, hsatb, ↓reduceIte, upd]
    · simp only [hc1, ↓reduceIte] at h1
      have hOrig := hs.satbShaded hsatb c1 t h1
      simp only [stepRecycleAndMountOneshot, applyMountBarrier]
      cases ot with
      | none => exact hOrig
      | some t0 =>
        simp only [hsatb, ↓reduceIte, upd]
        by_cases ht : t = t0
        · simp only [ht, ↓reduceIte]
        · simp only [ht, ↓reduceIte]; exact hOrig
  · intro fk1 t hlive hy
    simp only [stepRecycleAndMountOneshot, upd] at hlive
    by_cases he : fk1 = fk
    · simp only [he, ↓reduceIte] at hlive
      rcases hlive with ha | ⟨_, hb⟩ <;> cases ‹_›
    · simp only [he, ↓reduceIte] at hlive
      have hOrigDirty := hs.suspDirty fk1 t hlive
      simp only [stepRecycleAndMountOneshot, applyMountBarrier] at hy ⊢
      cases ot with
      | none => exact hOrigDirty hy
      | some t0 =>
        cases hsatb : s.satbActive <;> simp only [hsatb, Bool.false_eq_true, ↓reduceIte] at hy ⊢
        · exact hOrigDirty hy
        · simp only [upd] at hy ⊢
          split at hy
          · rename_i heq; subst heq
            simp only [↓reduceIte]
            exact hOrigDirty hy
          · rename_i hne
            simp only [hne, ↓reduceIte]
            exact hOrigDirty hy

open Classical in
noncomputable def stepMarkStartHandshake (s : RuntimeState) : RuntimeState :=
  let nextEp := s.gcEpoch + 1
  { s with
    gcEpoch    := nextEp
    satbActive := true
    tcMeta     := fun t =>
      if ∃ c, s.carrierTc c = some t
      then { s.tcMeta t with shadedEpoch := nextEp }
      else s.tcMeta t }

theorem stepMarkStartHandshake_preserves_safe (s : RuntimeState) (hs : SafeState s) :
    SafeState (stepMarkStartHandshake s) := by
  classical
  constructor
  · exact hs.exclMount
  · exact hs.disjointFk
  · exact hs.zeroZombie
  · exact hs.uniqueFk
  · intro _ c t hc
    simp only [stepMarkStartHandshake]
    have hex : ∃ c', s.carrierTc c' = some t := ⟨c, hc⟩
    simp only [hex, ↓reduceIte]
  · intro fk t hlive hy
    simp only [stepMarkStartHandshake] at hy ⊢
    by_cases hex : ∃ c, s.carrierTc c = some t
    · simp only [hex, ↓reduceIte] at hy ⊢
      exact hs.suspDirty fk t hlive hy
    · simp only [hex, ↓reduceIte] at hy ⊢
      exact hs.suspDirty fk t hlive hy

/-! =========================================================================
    Part 2: Saturation-Aware Cluster-1 Widening (Unbounded Cluster Algebra)
    ========================================================================= -/

structure ClusterState where
  halfP     : Nat
  effP      : Nat
  parkedC0  : Nat
  driverC0  : Nat
  parkedP   : Nat
  driverP   : Nat
  ioArmed   : Bool
  ioBulk    : Bool
  hHalfPos  : 1 ≤ halfP
  hEffGe    : halfP ≤ effP
  hC0Bound  : parkedC0 + driverC0 ≤ halfP
  hPBound   : parkedP + driverP ≤ effP

def activeC0 (cs : ClusterState) : Nat := cs.halfP - (cs.parkedC0 + cs.driverC0)
def activeP (cs : ClusterState) : Nat := cs.effP - (cs.parkedP + cs.driverP)

/-- Exact C predicate `c0_no_idle = ((pm & c0mask) == 0ULL)`:
    true whenever Cluster-0 has zero idle/parked cores (every Cluster-0 core is
    either running user fibers or occupied driving `kevent`/`epoll`). -/
def c0Saturated (cs : ClusterState) : Bool :=
  decide (cs.parkedC0 = 0)

def shouldWidenC1Wake (cs : ClusterState) (backlog : Nat) : Bool :=
  cs.ioBulk || decide (backlog ≥ 8) || (c0Saturated cs && decide (backlog ≥ 2))

def c1StealSkip (cs : ClusterState) (avail : Nat) : Bool :=
  if !cs.ioArmed then false
  else if cs.ioBulk || decide (avail ≥ 6) then false
  else if c0Saturated cs && decide (avail ≥ 2) then false
  else if decide (cs.parkedC0 > 0) then true
  else decide (activeC0 cs > 0)

def ecoreStealSkip (cs : ClusterState) : Bool :=
  if !cs.ioArmed then false
  else if decide (cs.parkedP > 0) then true
  else decide (activeP cs > 0)

def dispatchTargetP (cs : ClusterState) (nev : Nat) : Nat :=
  if cs.ioBulk || decide (nev ≥ 16) || (c0Saturated cs && decide (nev ≥ 4))
  then cs.effP
  else cs.halfP

theorem c0_saturated_eliminates_cluster_trap
    (cs : ClusterState) (backlog avail nev : Nat)
    (hPark0 : cs.parkedC0 = 0)
    (hBack : backlog ≥ 2) (hAvail : avail ≥ 2) (hNev : nev ≥ 4) :
    activeC0 cs + cs.driverC0 = cs.halfP ∧
    shouldWidenC1Wake cs backlog = true ∧
    c1StealSkip cs avail = false ∧
    dispatchTargetP cs nev = cs.effP := by
  have hSat : c0Saturated cs = true := by
    simp [c0Saturated, hPark0]
  have hBound := cs.hC0Bound
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold activeC0; omega
  · simp [shouldWidenC1Wake, hSat, hBack]
  · unfold c1StealSkip
    cases cs.ioArmed <;> simp [hSat, hAvail]
  · simp [dispatchTargetP, hSat, hNev]

theorem light_load_preserves_c0_locality
    (cs : ClusterState) (backlog avail nev : Nat)
    (hArmed : cs.ioArmed = true) (hNoBulk : cs.ioBulk = false)
    (hSpare : cs.parkedC0 > 0)
    (hBack : backlog < 8) (hAvail : avail < 6) (hNev : nev < 16) :
    shouldWidenC1Wake cs backlog = false ∧
    dispatchTargetP cs nev = cs.halfP ∧
    c1StealSkip cs avail = true := by
  have hNotSat : c0Saturated cs = false := by
    unfold c0Saturated
    simp only [decide_eq_false_iff_not]
    omega
  have hNotBack8 : ¬(backlog ≥ 8) := by omega
  have hNotAvail6 : ¬(avail ≥ 6) := by omega
  have hNotNev16 : ¬(nev ≥ 16) := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [shouldWidenC1Wake, hNoBulk, hNotBack8, hNotSat]
  · simp [dispatchTargetP, hNoBulk, hNotNev16, hNotSat]
  · unfold c1StealSkip
    simp only [hArmed, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hNoBulk, Bool.false_or, decide_eq_true_eq, hNotAvail6, hNotSat, Bool.false_and]
    simp [hSpare]

theorem ecore_deadlock_fallback
    (cs : ClusterState) (hNoParkP : cs.parkedP = 0) (hNoActP : activeP cs = 0) :
    ecoreStealSkip cs = false := by
  unfold ecoreStealSkip
  cases cs.ioArmed <;> simp [hNoParkP, hNoActP]

theorem widening_is_monotone_relaxation
    (cs : ClusterState) (avail : Nat) :
    c1StealSkip cs avail = true ->
    cs.ioArmed = true ∧ cs.ioBulk = false ∧ avail < 6 ∧ (c0Saturated cs = false ∨ avail < 2) := by
  unfold c1StealSkip
  intro h
  cases ha : cs.ioArmed
  · simp [ha] at h
  · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hb : cs.ioBulk
    · simp only [hb, Bool.false_or] at h
      by_cases hv6 : avail ≥ 6
      · simp [hv6] at h
      · simp only [hv6, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨rfl, rfl, by omega, ?_⟩
        by_cases hsat : c0Saturated cs = true
        · right
          by_cases hv2 : avail ≥ 2
          · simp [hsat, hv2] at h
          · omega
        · left
          cases hs2 : c0Saturated cs
          · rfl
          · exact False.elim (hsat hs2)
    · simp [hb] at h

/-! =========================================================================
    Part 3: Yield-Spin Cooperative Empty-Poll Throttle (Unbounded Timestamps)
    ========================================================================= -/

structure IoPollState where
  waiters       : Nat
  driverLocked  : Bool
  nowaitLocked  : Bool
  lastEmptyUs   : Nat

def afterNowaitHarvest (st : IoPollState) (nEvents nowUs : Nat) : IoPollState :=
  { st with lastEmptyUs := if nEvents = 0 then nowUs else 0 }

def yieldIoNeedsSched (st : IoPollState) (nowUs throttleUs : Nat) : Bool :=
  if decide (st.waiters > 0) && !st.driverLocked && !st.nowaitLocked then
    if throttleUs = 0 then true
    else if st.lastEmptyUs = 0 then true
    else decide (nowUs ≥ st.lastEmptyUs + throttleUs)
  else false

def idleIoMustPoll (st : IoPollState) : Bool :=
  decide (st.waiters > 0) && !st.driverLocked && !st.nowaitLocked

theorem idle_poll_never_throttled (st : IoPollState)
    (hW : st.waiters > 0) (hD : st.driverLocked = false) (hN : st.nowaitLocked = false) :
    idleIoMustPoll st = true := by
  simp [idleIoMustPoll, hW, hD, hN]

theorem nonempty_harvest_clears_throttle (st : IoPollState) (nEvents nowUs now2 throttleUs : Nat)
    (hPos : nEvents > 0) (hW : st.waiters > 0) (hD : st.driverLocked = false) (hN : st.nowaitLocked = false) :
    (afterNowaitHarvest st nEvents nowUs).lastEmptyUs = 0 ∧
    yieldIoNeedsSched (afterNowaitHarvest st nEvents nowUs) now2 throttleUs = true := by
  have hNe : nEvents ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · simp [afterNowaitHarvest, hNe]
  · unfold yieldIoNeedsSched afterNowaitHarvest
    simp only [hNe, ↓reduceIte, hW, decide_true, hD, hN, Bool.not_false, Bool.and_self]
    by_cases ht : throttleUs = 0 <;> simp [ht]

theorem yield_throttle_bounded_liveness (st : IoPollState) (nowUs throttleUs : Nat)
    (hW : st.waiters > 0) (hD : st.driverLocked = false) (hN : st.nowaitLocked = false)
    (hElapsed : nowUs ≥ st.lastEmptyUs + throttleUs) :
    yieldIoNeedsSched st nowUs throttleUs = true := by
  unfold yieldIoNeedsSched
  simp only [hW, decide_true, hD, hN, Bool.not_false, Bool.and_self, ↓reduceIte]
  by_cases ht : throttleUs = 0
  · simp [ht]
  · simp only [ht, ↓reduceIte]
    by_cases h0 : st.lastEmptyUs = 0
    · simp [h0]
    · simp [h0, hElapsed]

theorem zero_waiters_skips_midslice_poll (st : IoPollState) (nowUs throttleUs : Nat)
    (hZero : st.waiters = 0) :
    yieldIoNeedsSched st nowUs throttleUs = false := by
  simp [yieldIoNeedsSched, hZero]

end FiberTcFastpathClusterWiden
