module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Control

/-! # Recursive equations and strength for the closed dictionary interpretation -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive
open Typed CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u v u' v'
variable {A N P T : Type} {S : Spec A P T} {sig : Signatures N T}
  {i o : Shape T} {ws : Code A N P} {d : Dictionary A N P}
  {C : Type u} [Category.{v} C] [PremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributiveTensor C] {L : Layout T C}
  (M : Model S L) (b : Bodies S sig d) {R U : C}

theorem row_comp (halt : L.obj o ⟶ R) (jump : ∀ q : Point S sig o, Entry L q ⟶ R)
    (q : Point S sig o) (k : R ⟶ U) :
    row M b halt jump q ≫ k = row M b (halt ≫ k) (fun p => jump p ≫ k) q :=
  Proofs.row_comp M b halt jump q k

variable {X : Space S sig L o} (hx : IsColimit X)

theorem enter (q : Point S sig o) :
    X.inj q ≫ body M b hx = row M b coprod.inl (fun p => X.inj p ≫ coprod.inr) q :=
  Cofan.IsColimit.fac hx _ q

variable [Iteration C] [ElgotCategory C]

/-- Simultaneous recursive equations at every typed control point. -/
theorem unfold_at (q : Point S sig o) :
    X.inj q ≫ iterate (body M b hx) =
      row M b (𝟙 _) (fun p => X.inj p ≫ iterate (body M b hx)) q := by
  conv_lhs => rw [ElgotCategory.fixpoint, ← Category.assoc, enter, row_comp]
  simp

variable {V : Type u'} [Category.{v'} V] [CartesianMonoidalCategory V] [SymmetricCategory V]
  [HasFiniteCoproducts V] [DistributiveTensor V] [SymmetricPremonoidalCategory C]
  (J : Functor V C) [StrongElgotFreydCategory J]

include J in
/-- Holding an external frame fixed around the whole computation equals
threading it through every dispatch, including saved returns. -/
theorem frame_closed (f : HasType S sig ws i o) (s : Shape T) :
    L.frame s (closed M b hx f) = (L.split i s).hom ≫ L.obj s ◁ X.inj (point f .stop) ≫
      iterate (L.obj s ◁ body M b hx ≫ DistributivePremonoidalCategory.leftInv _ _ _) ≫
      (L.split o s).inv := by
  rw [StrongElgotFreydCategory.strength J]
  simp [Layout.frame, closed, PremonoidalCategory.whiskerLeft_comp]

end Silmaril.Calculi.Forth.Premonoidal.Recursive
