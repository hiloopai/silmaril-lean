module

public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Assn.Thms

/-! Input tests for reversible changes of entry in Neel Krishnaswami’s base label
equations. See `NOTICES/KrishnaswamiSSA` for the original release. -/

@[expose] public noncomputable section
namespace SSA.EntryRetractions
open Nom Ref SSA.Std SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- At one argument two compatible owned parts require opposite sides,
even after each side accepts arbitrary extensions. Their common
extension owns no cell at a key in `G`. -/
def Conflict (G : Finset N) (P Q : Set (Heap N)) : Prop :=
  ∃ p ∈ P, ∃ q ∈ Q, p ∉ SepAlg.star Q Set.univ ∧ q ∉ SepAlg.star P Set.univ ∧
    ∃ w f g, Join p f w ∧ Join q g w ∧ Disjoint w.dom G

/-- The argument at the conflicting entry carries a name absent from the environment. -/
def ConflictAt (L R : LTyR (model N) Γ l) (γ : (model N).env Γ) : Prop :=
  ∃ x, ¬ supp (𝔸 := N) x ⊆ supp γ ∧ Conflict (supp γ) (L.at γ x) (R.at γ x)

/-- Some admitted argument has a name outside the environment and its
footprint owns none of the ambient addresses. -/
def MissingName (L : LTyR (model N) Γ l) (γ : (model N).env Γ) : Prop :=
  ∃ x, ¬ supp (𝔸 := N) x ⊆ supp γ ∧ ∃ p ∈ L.at γ x, Disjoint p.dom (supp γ)

end SSA.EntryRetractions
