module

public import Silmaril.SSA.AssertionIdeas.Contracts.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Contracts.Thms

/-! # Derived rules for Boolean tests, control flow and instructions -/

public section
namespace Silmaril.SSA.AssertionIdeas.Abstract

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Abstract
open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA.Distributive
open scoped _root_.SSA
universe u v w z
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [_root_.SSA.Distributive V]
  {G : Tests.{u,v,w} V} {Op : V → V → Type w} {T : Theory G Op} {Δ A B E : V}

omit [_root_.SSA.Distributive V] in
theorem all_adj (p : G.Pred (Δ ⊗ A)) (q : G.Pred Δ) :
    q ≤ G.all p ↔ G.pull (fst Δ A) q ≤ p :=
  Proofs.SSA.AssertionIdeas.Abstract.all_adj p q

theorem guard_case (p : G.Pred (Δ ⊗ (A ⊕ₒ B)))
    (f : Code G Op (Δ ⊗ A) E) (g : Code G Op (Δ ⊗ B) E) :
    Der T (.gate p (.branch f g))
      (.branch (.gate (G.pull (Δ ◁ inl A B) p) f) (.gate (G.pull (Δ ◁ inr A B) p) g)) :=
  Proofs.SSA.AssertionIdeas.Abstract.guard_case p f g

theorem weaken {p q : G.Pred Δ} {f g : Code G Op Δ A}
    (le : p ≤ q) (eq : Der T (.gate q f) (.gate q g)) : Der T (.gate p f) (.gate p g) :=
  Proofs.SSA.AssertionIdeas.Abstract.weaken le eq

/-- In the original model, any collection of valid pre/post pairs,
including the framed contracts of a local operation, gives a model of
the corresponding instruction equations. -/
theorem models_posts {H S : Type u} {O : Type u → Type u → Type u}
    {C : Contracts (State.tests H) O} {view : S → H}
    {inst : ∀ {D A}, O D A → D → Silmaril.SSA.AssertionPowerset.Beh S A}
    (ok : Valid C view inst) : Models (State.stateModel view inst) C.theory :=
  Proofs.SSA.AssertionIdeas.Abstract.models_posts ok

end Silmaril.SSA.AssertionIdeas.Abstract
