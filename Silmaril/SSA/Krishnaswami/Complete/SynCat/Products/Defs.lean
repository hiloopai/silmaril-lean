module

public import Silmaril.SSA.Krishnaswami.Complete.SynCat.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Complete.SynCat.Products

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/SynCat.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

variable {S : Sig}

open Tm

namespace Syn

/-- `Ty.prod X Y` is a product of `X` and `Y`: β and η for pure pairs (`PEqv.pr₁_pair`,
`PEqv.pr₂_pair`, `PEqv.pair_eta`). -/
def productCone (X Y : Syn S) : LimitCone (pair X Y) :=
  ⟨BinaryFan.mk (P := (Ty.prod X Y : S.Ty)) (mk (pr₁ (.var .z))) (mk (pr₂ (.var .z))),
    BinaryFan.IsLimit.mk _ (fun f g => pairHom f g)
      (by exact fun f g => proof_pairHom_fst f g)
      (by exact fun f g => proof_pairHom_snd f g)
      (by rintro T f g m rfl rfl; exact proof_pairHom_eta m)⟩

/-- `Syn S` has chosen finite products: the unit type and the product types. -/
instance cartesian : CartesianMonoidalCategory (Syn S) where
  tensorObj X Y := (Ty.prod X Y : S.Ty)
  tensorUnit := (Ty.unit : S.Ty)
  __ := CartesianMonoidalCategory.ofChosenFiniteProducts terminalCone productCone

theorem unit_eq : 𝟙_ (Syn S) = (Ty.unit : S.Ty) := rfl

theorem tensor_eq (X Y : Syn S) : X ⊗ Y = (Ty.prod X Y : S.Ty) := rfl

/-- The first projection is the class of `π₁ x`. -/
@[synmk] theorem fst_eq (X Y : Syn S) : fst X Y = mk (pr₁ (.var .z)) := rfl

/-- The second projection is the class of `π₂ x`. -/
@[synmk] theorem snd_eq (X Y : Syn S) : snd X Y = mk (pr₂ (.var .z)) := rfl

/-- The pairing of the classes of `v` and `w` is the class of `(v, w)`. -/
@[synmk] theorem lift_mk {T X Y : Syn S} (v : Tm S .pure [T] X) (w : Tm S .pure [T] Y) :
    lift (mk v) (mk w) = mk (.pair v w) := rfl

/-- The map to the terminal object is the class of `()`. -/
@[synmk] theorem toUnit_eq (X : Syn S) : toUnit X = mk .unit := toUnit_unique _ _

/-- `u ▷ A` is the class of `(u⟨π₁ x⟩, π₂ x)`. -/
@[synmk] theorem whiskerRight_mk {X Y : Syn S} (u : Tm S .pure [X] Y) (A : Syn S) :
    mk u ▷ A = mk (.pair (u.inst (pr₁ (.var .z))) (pr₂ (.var .z))) := by
  rw [← lift_fst_comp_snd, fst_eq, snd_eq, mk_comp_mk, lift_mk]

/-- `Δ ◁ u` is the class of `(π₁ x, u⟨π₂ x⟩)`. -/
@[synmk] theorem whiskerLeft_mk (Δ : Syn S) {X Y : Syn S} (u : Tm S .pure [X] Y) :
    Δ ◁ mk u = mk (.pair (pr₁ (.var .z)) (u.inst (pr₂ (.var .z)))) := by
  rw [← lift_fst_snd_comp, fst_eq, snd_eq, mk_comp_mk, lift_mk]

/-! ## Finite coproducts, stable under products -/

/-- The copairing of two maps in a context. -/
def caseHom {Δ A B C : Syn S} (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) :
    Δ ⊗ (Ty.sum A B : S.Ty) ⟶ C :=
  Quotient.map₂
    (fun (f : Tm S .pure [.prod Δ A] C) (g : Tm S .pure [.prod Δ B] C) => caseT f g)
    (fun _ _ hf _ _ hg => PEqv.caseT_congr hf hg) f g

end Syn

end SSA
