module

public import Silmaril.SSA.StrongIndexed.Adjunction
public import Silmaril.SSA.Krishnaswami.Cat.MonadFreyd.Thms
public import Silmaril.SSA.Krishnaswami.Cat.FreydEquiv.Thms
public import Silmaril.SSA.Krishnaswami.Cat.Elgot.Thms
import Silmaril.Proofs.SSA.StrongIndexed.Strength

/-!
# The two strong monads of Neel Krishnaswami's EEC† model

New proofs for *ssa-v2*, `notes/proofs.md` §8.2 and §10 item 2.
The operations come from the copower adjunction and the indexed Freyd action.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Model StrongMonad Distributive)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable (M : Model V) {Δ A B C : V}

/-- Direct computations. The underlying monad is exactly the adjunction monad. -/
@[implicit_reducible] def direct : StrongMonad V where
  toMonad := monad M
  str := strength M
  str_naturality := by exact Proofs.natural M
  str_leftUnitor := by exact Proofs.unitor M
  str_associator := by exact Proofs.associator M
  str_eta := by exact Proofs.eta M
  str_mu := by exact Proofs.mu M

/-- Label computations. Duality swaps powers with copowers and reverses composition. -/
abbrev label := direct M.dual

theorem direct_obj (A : V) : (direct M).obj A = M.hom M.I (M.cop A M.I) := rfl

theorem label_obj (A : V) : (label M).obj A = M.hom (M.pow A M.R) M.R := rfl

theorem pure_eq (f : Δ ⟶ A) : M.Kd.pure f = (direct M).ret f :=
  Proofs.pure_eq M f

theorem comp_eq (f : M.Kd.Hom A B) (g : M.Kd.Hom B C) :
    M.Kd.comp f g = f ≫ (direct M).ext g :=
  Proofs.comp_eq M f g

theorem act_eq (Δ : V) (f : M.Kd.Hom A B) :
    M.Kd.act Δ f = Δ ◁ f ≫ (direct M).str Δ B :=
  Proofs.act_eq M Δ f

end Silmaril.SSA.StrongIndexed
