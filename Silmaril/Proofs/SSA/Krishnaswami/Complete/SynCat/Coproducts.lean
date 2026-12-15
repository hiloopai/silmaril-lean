module

public import Silmaril.SSA.Krishnaswami.Complete.SynCat.Products.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/SynCat.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

variable {S : Sig}

open Tm

namespace Syn

theorem proof_inl_caseHom {Δ A B C : Syn S} (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) :
    Δ ◁ mk (.inl (.var .z)) ≫ caseHom f g = f := by
  induction f using ind with | h f => ?_
  induction g using ind with | h g => ?_
  rw [whiskerLeft_mk]
  refine mk_eq_mk.2 ?_
  simpa only [tmnorm] using PEqv.caseT_inl f g

theorem proof_inr_caseHom {Δ A B C : Syn S} (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) :
    Δ ◁ mk (.inr (.var .z)) ≫ caseHom f g = g := by
  induction f using ind with | h f => ?_
  induction g using ind with | h g => ?_
  rw [whiskerLeft_mk]
  refine mk_eq_mk.2 ?_
  simpa only [tmnorm] using PEqv.caseT_inr f g

theorem proof_caseHom_ext {Δ A B C : Syn S} {h h' : Δ ⊗ (Ty.sum A B : S.Ty) ⟶ C}
    (hl : Δ ◁ mk (.inl (.var .z)) ≫ h = Δ ◁ mk (.inl (.var .z)) ≫ h')
    (hr : Δ ◁ mk (.inr (.var .z)) ≫ h = Δ ◁ mk (.inr (.var .z)) ≫ h') : h = h' := by
  induction h using ind with | h h => ?_
  induction h' using ind with | h h' => ?_
  rw [whiskerLeft_mk, mk_comp_mk, mk_comp_mk, mk_eq_mk] at hl hr
  simp only [tmnorm] at hl hr
  exact mk_eq_mk.2 (PEqv.caseT_ext hl hr)

end Syn

end SSA
