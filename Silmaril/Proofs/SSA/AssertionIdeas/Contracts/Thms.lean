module

public import Silmaril.SSA.AssertionIdeas.Contracts.Defs

/-! # Derived rules for Boolean tests, control flow and instructions -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.Abstract

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Abstract
open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA.Distributive
open scoped _root_.SSA
universe u v w z
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [_root_.SSA.Distributive V]
  {G : Tests.{u,v,w} V} {Op : V → V → Type w} {T : Theory G Op} {Δ A B E : V}

omit [_root_.SSA.Distributive V] in
theorem all_adj (p : G.Pred (Δ ⊗ A)) (q : G.Pred Δ) :
    q ≤ G.all p ↔ G.pull (fst Δ A) q ≤ p := by
  rw [Tests.all, le_compl_iff_le_compl, G.adj, map_compl', compl_le_compl_iff_le]

theorem guard_case (p : G.Pred (Δ ⊗ (A ⊕ₒ B)))
    (f : Code G Op (Δ ⊗ A) E) (g : Code G Op (Δ ⊗ B) E) :
    Der T (.gate p (.branch f g))
      (.branch (.gate (G.pull (Δ ◁ inl A B) p) f) (.gate (G.pull (Δ ◁ inr A B) p) g)) := by
  apply targetA.mpr
  intro M _
  simp only [eval]
  apply M.K.case_ext <;> simp [M.reidx_gate]

theorem weaken {p q : G.Pred Δ} {f g : Code G Op Δ A}
    (le : p ≤ q) (eq : Der T (.gate q f) (.gate q g)) : Der T (.gate p f) (.gate p g) := by
  apply targetA.mpr
  intro M ok
  simpa only [eval, M.meet, inf_eq_left.mpr le] using
    congrArg (M.gate p) (sound M ok eq)

/-- In the original model, any collection of valid pre/post pairs,
including the framed contracts of a local operation, gives a model of
the corresponding instruction equations. -/
theorem models_posts {H S : Type u} {O : Type u → Type u → Type u}
    {C : Contracts (State.tests H) O} {view : S → H}
    {inst : ∀ {D A}, O D A → D → Silmaril.SSA.AssertionPowerset.Beh S A}
    (ok : Valid C view inst) : Models (State.stateModel view inst) C.theory := by
  intro D E f g h
  cases h with
  | @step A B _ i u p q good k =>
    funext d
    exact guard_post (ok i u p q good d) fun b => eval (State.stateModel view inst) k (d, b)

end Silmaril.Proofs.SSA.AssertionIdeas.Abstract
