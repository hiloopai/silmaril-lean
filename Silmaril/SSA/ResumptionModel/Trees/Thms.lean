module

public import Silmaril.SSA.ResumptionModel.Trees.Defs
import Silmaril.Proofs.SSA.ResumptionModel.Trees

/-! # The terminal coalgebra of Neel Krishnaswami's action trees -/

public section

namespace Silmaril.SSA.ResumptionModel

open CategoryTheory CategoryTheory.Limits Calco2019

universe u
variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

@[simp] theorem observe_ret (x : X) : observe (SSA.Tree.ret x : SSA.Tree R X) = .inl (.inl x) :=
  Proofs.observe_ret x

@[simp] theorem observe_bot : observe (⊥ : SSA.Tree R X) = .inr .unit :=
  Proofs.observe_bot

@[simp] theorem observe_node (a : Act) (k : R a → SSA.Tree R X) :
    observe (SSA.Tree.node a k) = .inl (.inr ⟨a, k⟩) :=
  Proofs.observe_node a k

theorem observe_injective : Function.Injective (observe (R := R) (X := X)) :=
  Proofs.injective

noncomputable def terminal (R : Act → Type u) (X : Type u) : IsTerminal (coalgebra R X) :=
  Proofs.terminal R X

@[expose] noncomputable def trees (R : Act → Type u) :
    FinalResumptions (family R).toParametrizedMonad :=
  ⟨coalgebra R, terminal R⟩

theorem unit_eq (x : X) : (trees R).unit X x = SSA.Tree.ret x :=
  Proofs.unit_eq x

theorem extend_eq (f : X → SSA.Tree R Y) (t : SSA.Tree R X) :
    (trees R).extend typeCoproducts (TypeCat.ofHom f) t = SSA.Tree.bind t f :=
  Proofs.extend_eq f t

theorem suspension_eq (a : Act) (k : R a → X) :
    (Exception.suspension Maybe.Types.elgot (operations R) (trees R)).app X ⟨a, k⟩ =
      SSA.Tree.node a (fun r => SSA.Tree.ret (k r)) :=
  Proofs.suspension_eq a k

/-- The complete Elgot structure on the original trees, via finality. -/
@[expose] noncomputable def free (R : Act → Type u) : Maybe.TotalElgot typeCoproducts :=
  ⟨(family R).resumptionElgotMonad (trees R),
    Exception.resumption_isElgot _ _ _ Maybe.Types.elgot_total⟩

/-- The universal extension preserves iteration as well as the monad operations. -/
theorem freeOn (S : Maybe.TotalElgot (typeCoproducts : Coproducts (Type u)))
    (σ : operations R ⟶ (S.obj.monad : Type u ⥤ Type u)) :
    ∃! k : free R ⟶ S,
      Exception.suspension Maybe.Types.elgot (operations R) (trees R) ≫ k.hom.hom.toNatTrans = σ :=
  Maybe.resumption_freeOn Maybe.Types.elgot_total (trees R) Maybe.Types.initial S σ

end Silmaril.SSA.ResumptionModel
