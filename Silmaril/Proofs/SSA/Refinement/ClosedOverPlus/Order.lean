module

public import Silmaril.Proofs.SSA.Refinement.ClosedOverPlus.Outcomes
public import Silmaril.SSA.Refinement.ClosedOver.Thms
public import Silmaril.SSA.Refinement.RunOrder.Pool.Thms

public section

namespace SSA.Refinement.ClosedOverPlus.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W Mem X : Type} [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A X]
  {M : Machine A S W}

variable {R : Over M Mem} {F : Type} [Nominal A F] {sem : F → Set (Part A W F)}
  {s : Finset A} {c d : Tree (thrSigF A F S).R X} {h : W} {V : RA.View A} {m : Mem}

-- On the fault-free domain, a subset of the four possible run observations
-- gives inclusion of the author's three tags in the nonfaulting branch.
omit [Nominal A F] in
private theorem sc_le {w : W}
    (hl : .fault ∉ ClosedOutcomes.observed M c w) (hr : .fault ∉ ClosedOutcomes.observed M d w)
    (inc : ClosedOutcomes.observed M c w ⊆ ClosedOutcomes.observed M d w) :
    OutLe (M.withSched.outPlus (run (St.init (Tree.forget c))) w)
      (M.withSched.outPlus (run (St.init (Tree.forget d))) w) := by
  unfold ClosedOutcomes.observed at hl hr
  unfold Machine.outPlus
  rw [← DeadlockOutcomes.legacy_outcomes, ← DeadlockOutcomes.legacy_outcomes]
  unfold DeadlockOutcomes.legacy
  rw [ite_eq_right hl, ite_eq_right hr]
  refine ⟨_, _, rfl, rfl, ?_⟩
  rintro _ (⟨z, hz, rfl⟩ | ⟨hb, rfl⟩)
  · exact Or.inl ⟨z, inc hz, rfl⟩
  · exact Or.inr ⟨inc (a := .deadlock) hb, rfl⟩

theorem le (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hl : LeRet M sem s c d (h, emp)) (hc : R.CurAt V h m) :
    OutLe (closed R c V m) (closed R d V m) := by
  rw [closed, closed, erase_of_not_faults R (ClosedOver.not_faults hl.valid hc),
    erase_of_not_faults R (ClosedOver.not_faults hl.valid' hc)]
  obtain ⟨p, ⟨f, hj⟩, eh, _⟩ := hc
  have join : Join h (R.erase f) (R.erase m) := eh ▸ R.erase_join (join_comm hj)
  obtain ⟨hn, hn', inc⟩ := ClosedOutcomes.outcomes_subset R.sc_equivariant R.sc_noInvent
    R.sc_w1 h0 (RunOrder.of_leR hl) hl.valid' join
  exact sc_le hn hn' inc

theorem equiv (h0 : ∀ a w, M.step a w ≠ some ∅)
    (he : EquivRet M sem s c d (h, emp)) (hc : R.CurAt V h m) :
    closed R c V m = closed R d V m := by
  obtain ⟨O, P, ho, hp, sub⟩ := le h0 he.1 hc
  have rev := le h0 he.2 hc
  rw [hp, ho] at rev
  obtain ⟨_, _, he₁, he₂, back⟩ := rev
  cases Option.some.inj he₁
  cases Option.some.inj he₂
  rw [ho, hp, Set.Subset.antisymm sub back]

end SSA.Refinement.ClosedOverPlus.Proofs
