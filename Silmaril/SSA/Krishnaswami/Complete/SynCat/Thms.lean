module

public import Silmaril.SSA.Krishnaswami.Complete.SynCat.Products.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Complete.SynCat.Coproducts

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/SynCat.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

variable {S : Sig}

open Tm

namespace Syn

/-- `Syn S` is distributive: the empty type and the sum types, with copairing in a context
`case π₂ p {ιl a. f⟨(π₁ p, a)⟩; ιr b. g⟨(π₁ p, b)⟩}` and the map `abort (π₂ p)` out of `Δ × 0`.
Existence is case-β; uniqueness is the strong η-rule for sums (`Eqv.caseT_eta`) and for the
empty type (`Eqv.abortT_eta`). -/
instance distributive : Distributive (Syn S) where
  zero := (Ty.zero : S.Ty)
  sum A B := (Ty.sum A B : S.Ty)
  inl A B := mk (.inl (.var .z))
  inr A B := mk (.inr (.var .z))
  case f g := caseHom f g
  inl_case f g := by exact proof_inl_caseHom f g
  inr_case f g := by exact proof_inr_caseHom f g
  case_ext hl hr := by exact proof_caseHom_ext hl hr
  abort := mk abortT
  abort_ext h h' := by
    induction h using ind with | h h => ?_
    induction h' using ind with | h h' => ?_
    exact mk_eq_mk.2 (PEqv.abortT_ext h h')

theorem zero_eq : (Distributive.zero : Syn S) = (Ty.zero : S.Ty) := rfl

theorem sum_eq (A B : Syn S) : (A ⊕ₒ B) = (Ty.sum A B : S.Ty) := rfl

/-- The left injection is the class of `ιl x`. -/
@[synmk] theorem inl_eq (A B : Syn S) : Distributive.inl A B = mk (.inl (.var .z)) := rfl

/-- The right injection is the class of `ιr x`. -/
@[synmk] theorem inr_eq (A B : Syn S) : Distributive.inr A B = mk (.inr (.var .z)) := rfl

/-- The copairing of the classes of `f` and `g` is the class of `Tm.caseT f g`. -/
@[synmk] theorem case_mk {Δ A B C : Syn S} (f : Tm S .pure [.prod Δ A] C)
    (g : Tm S .pure [.prod Δ B] C) :
    Distributive.case (mk f : Δ ⊗ A ⟶ C) (mk g : Δ ⊗ B ⟶ C) = mk (caseT f g) := rfl

/-- The map out of `Δ × 0` is the class of `abort (π₂ p)`. -/
@[synmk] theorem abort_eq {Δ C : Syn S} :
    (Distributive.abort : Δ ⊗ (Distributive.zero : Syn S) ⟶ C) = mk abortT := rfl

end Syn

end SSA
