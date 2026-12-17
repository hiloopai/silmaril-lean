module

public import Silmaril.SSA.StandardLazyBack.Quiet.Defs
public import Silmaril.SSA.StandardLazyBack.Heap.Thms
public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thms
import Silmaril.Proofs.SSA.StandardLazyBack.Quiet

/-! Independent application of Neel Krishnaswami's `back_inf` to a
standard SC marked quiet loop. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.StandardLazyBack.Quiet

open Pool SepAlg
open V292a0645.SC.Pool (BackHyp BackInvAt SafeActs PrAt LzBackT)
open scoped ProdAlg

attribute [local instance] StandardLazyBack.Quiet.resourceAlg

/-- Cardinality is invariant under every permutation. No permanent names are needed. -/
theorem named (k : ℕ) (G : Finset ℕ) : (observer k).Named G :=
  Proofs.Quiet.named k G

/-- The standard backward hypotheses hold for any report size. -/
theorem hypotheses (k : ℕ) : BackHyp M sem (observer k) id Heap.dom D :=
  Proofs.Quiet.hypotheses k

/-- The pool fits the displayed part with empty whole. -/
theorem fits (k : ℕ) : FitsAt sem empty ((guarded k).part (.inl rest)) emp :=
  Proofs.Quiet.fits k

/-- The singleton domain supports the initial pool and both layers of the observer. -/
theorem known (k : ℕ) : Known (guarded k) D empty (.inl rest) :=
  Proofs.Quiet.known k

/-- All clauses of the guarded source invariant hold with empty history. -/
theorem invariant (k : ℕ) :
    BackInvAt M sem (observer k) Heap.dom D resume (source empty, ⟨∅⟩) :=
  Proofs.Quiet.invariant k

/-- Both run-wide premises of `back_inf` hold throughout the reachable system. -/
theorem reachable (k : ℕ) {v : Finset ℕ × Config × (guarded k).Q}
    (h : (sys M sem (guarded k)).Reach (source empty) v) :
    v.2.1.out = FMap.empty ∧ SafeActs M v.2.1 :=
  Proofs.Quiet.reachable k h

/-- At the empty binding list the liberal start is an actual related target. -/
theorem related (k : ℕ) :
    LzBackT M sem (observer k) id [] ⟨∅⟩ D empty ((guarded k).part (.inl rest)) rest
      D empty base :=
  Proofs.Quiet.related k

/-- Reporting exactly the seen name gives a marked system self-loop. -/
theorem marked : (sys M sem (guarded 1)).move (source empty) true (source empty) :=
  Proofs.Quiet.marked

/-- Apply `back_inf` to the marked loop. Its prediction must be empty, so
the universal target conclusion gives a run from the displayed liberal start. -/
theorem transfer :
    (sys M sem (guarded 1)).Inf (source empty) ∧ PrAt [] rest ∧
    LzBackT M sem (observer 1) id [] ⟨∅⟩ D empty ((guarded 1).part (.inl rest)) rest
      D empty base ∧ (sys M sem (liberal 1)).Inf target :=
  Proofs.Quiet.transfer

end SSA.StandardLazyBack.Quiet
