module

public import Silmaril.SSA.FiniteConsequence.Iteration
import Silmaril.Proofs.SSA.FiniteConsequence.Reach

/-! # Pure simulations project and lift all continuing edges -/

public section

namespace Silmaril.Proofs.SSA.FiniteConsequence

open _root_.SSA.TypeModel Silmaril.SSA.FiniteConsequence Arrow

universe u
variable {D A A' B : Type u}

theorem iter_unif (h : D × A → A') (g : Arrow (D × A) (B ⊕ A)) (g' : Arrow (D × A') (B ⊕ A'))
    (hyp : g.bind (Arrow.case (Arrow.pure fun p => Sum.inl p.2)
        (Arrow.pure fun p => Sum.inr (h (p.1.1, p.2)))) = reidx (fun p => (p.1, h p)) g') :
    g.iter = reidx (fun p => (p.1, h p)) g'.iter := by
  have ret := congrArg Arrow.ret hyp
  apply Arrow.ext (Rel.iter_unif h g.ret g'.ret ret)
  intro X
  have edge (d : D) (a : A) (b : A') : Sum.inr b ∈ g'.ret (d, h (d,a)) ↔
      ∃ c, Sum.inr c ∈ g.ret (d,a) ∧ h (d,c) = b := by
    have eq := congrFun ret (d,a)
    change _ = g'.ret (d, h (d,a)) at eq
    rw [← eq]
    constructor
    · rintro ⟨(x | y), v, t⟩
      · cases t
      · exact ⟨y, v, (Sum.inr.inj t).symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨.inr c, hc, rfl⟩
  have hit := reachable_image (r := g.ret) (s := g'.ret) id h edge X
  have small := congrArg (fun f => f.small (reachable g.ret X)) hyp
  change (g.small (reachable g.ret X) ∧ True ∧ True) =
    g'.small ((fun p => (id p.1, h p)) '' reachable g.ret X) at small
  rw [hit, and_true, and_true] at small
  exact iff_of_eq small

end Silmaril.Proofs.SSA.FiniteConsequence
