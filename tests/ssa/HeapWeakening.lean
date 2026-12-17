module

import Silmaril.SSA.HeapWeakening.Thms

/-! Public clients for Neel Krishnaswami's *ssa-v2* base calculus. -/

open SSA SSA.Std SSA.Ref SSA.BaseStructure Standard SSA.BasePreservation Escape AllocationCongruence
open SSA.HeapWeakening
open Silmaril.SSA.SpawnLaws (NoInhale)

variable {Γ Δ : Ctx sig} {p : Parameters.Code ℕ Γ}

-- No test on the output address or the observation footprints.
private theorem trial (h : NoInhale p.c) (d : WithHeap (ProtectedNames.trial p)) :
    WithHeap (ProducerTest.fresh p) :=
  fresh_of_noInhale h d

-- Even without a nonblocking promise at the old exit, relay recovers it.
private theorem stronger (σ : Subst Γ Δ) (h : NoInhale p.c)
    (d : WithHeap (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) (p.P.substS σ) Fx.none)) :
    WithHeap (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one)
      (ObservationRelay.relay true (p.c.subst σ)) (p.P.substS σ) Fx.nbOnly) :=
  strong σ (fun _ _ a => a) (.inl (ObservationRelay.relayed_of_noInhale h)) d

-- A real two-block feedback label. The two older syntax tests fail.
private theorem recursiveChoice (σ : Subst [Addr] Δ) :
    let p := Example.code ℕ
    (∀ γ, IsolatedCell.Hidden p.Q γ) ∧ ¬ ObservationRelay.Ready p (ObservationRelay.relay false p.c) ∧
      (∀ d n, ¬ HeapTypicality.Observed.Path .unit d n p.c) ∧
      WithHeap (subst (heapSubst ℕ) (ProducerTest.equation p) σ) :=
  ⟨Example.isolated ℕ, Example.stopped ℕ, Example.not_path ℕ, Example.comparison ℕ σ⟩

private theorem ordinaryPost (K : LTyR (model ℕ) [Addr, Addr] Example.Blocks) :
    ¬ WithHeap (.eqReg K (Example.guard ℕ) (ObservationRelay.relay true (Example.guard ℕ)) (Example.cell ℕ)) :=
  Example.no_raw ℕ

-- A caller may use extra addresses and an arbitrary frame.
private theorem recursiveSite (s : Site ℕ) (h : NoInhale s.c)
    (c : Checked s.produce) (a : Checked s.left) (b : Checked s.right) (A : sig.Ty) :
    WithHeap (wk A s.equation) :=
  (Checked.noInhale s h c a b).weaken A

-- Every possible S2 counterexample in this table needs more than choice.
private theorem necessaryInhale {j : Site.J ℕ} (d : WithHeap j) (A : sig.Ty) (bad : ¬ WithHeap (wk A j)) :
    ∃ s : Site ℕ, WithHeap s.equation ∧ ¬ NoInhale s.c ∧
      (ProtectedNames.Relayed false (ObservationRelay.relay true s.c) →
        ∃ γ, (s.P.sat γ).Nonempty ∧ IsolatedCell.Hidden s.Q γ) := by
  obtain ⟨s, _, _, _, eq, _, _, no⟩ := HeapWeakening.failure d A bad
  refine ⟨s, eq, fun h => no (.inl (ObservationRelay.relayed_of_noInhale h)), ?_⟩
  intro confined
  by_contra h
  exact no (.inr ⟨confined, fun γ en hidden => h ⟨γ, en, hidden⟩⟩)

variable {l k : sig.LTy} {L : LTyR (model ℕ) Γ l} {M V : LTyR (model ℕ) Γ k}
  {t u : RTm (model ℕ) Γ l (.lab k)} {A : sig.Ty} {B : LTyR (model ℕ) (A :: Γ) k}

private theorem unite (a : Entry L t u M) (b : Entry L t u V) :
    WithHeap (.eqLab L t u (M.meet V)) := (HeapWeakening.meet a b).equation

private theorem hide (a : Entry L.wk t.wk u.wk B) :
    WithHeap (.eqLab L t u B.ex) := (HeapWeakening.ex a).equation

#print axioms SSA.HeapWeakening.Checked.substitute
#print axioms SSA.HeapWeakening.compare_visible
#print axioms SSA.HeapWeakening.failure
#print axioms SSA.HeapWeakening.Example.no_raw
#print axioms SSA.HeapWeakening.Example.comparison
