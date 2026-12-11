module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Proofs
open Core Reconstruction.Expression
open Pattern.Expression (pack)
variable {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Source.Binding} {ps xs : List String}
  {S : Signature ps.length xs.length} {e : Exports ps S} {h : Header w s bs ps xs S e}
  {D : TypeModel} {O : @Pattern.Observations D} {M : Model w.frag} {R : Pattern.Resolver M ps.length}
  {X : Forms ps} (m : Matrix h R X) (δ : TyEnv ps.length) (f : Table S δ Id) (i : Fin xs.length)

private theorem eval_arrow {a b : Ty ps.length} (eq : a = b) (u : Term w.frag (ctx S) a) :
    eq.symm ▸ ((eq ▸ u : Term _ _ b).eval M δ (env f)) = u.eval M δ (env f) := by cases eq; rfl

theorem value (ys : Env δ (inputs h.args i)) :
    Matrix.applyAt (h := h) i δ (env (step m.bodies M δ f) i) ys =
      (m.arms i).select δ (m.rhs i δ) ((peers xs S).property.env δ (env f))
        (pack δ (inputs h.args i) ys) ((h.args.result i).denote δ).point := by
  have children : (fun j => (m.emitted i j).eval M δ) = m.rhs i δ :=
    funext fun j => (m.tree i j).eval_emit m.data m.lists (m.realizes δ) (m.meets i j)
  change Curried.uncurry _ _ _ ((arrow h.args i).symm ▸ (m.bodies i).eval M δ (env f)) ys = _
  rw [Matrix.bodies, eval_arrow, ← (peers xs S).property.eval_inward, Matrix.compiled,
    Pattern.Linker.SameScope.in_out, Matrix.decision, Pattern.Source.functionCode_select, children]

private theorem injective : Function.Injective (Matrix.applyAt (D := D) (h := h) i δ) := by
  intro v u eq
  have p := congrArg (Curried.curry δ (inputs h.args i) (h.args.result i)) eq
  unfold Matrix.applyAt at p
  rw [Datatype.curry_uncurry, Datatype.curry_uncurry] at p
  exact eq_of_heq ((eqRec_heq _ _).symm.trans ((heq_of_eq p).trans (eqRec_heq _ _)))

theorem unfolds_iff (out : Table S δ Id) : m.Unfolds δ f out ↔ step m.bodies M δ f = out := by
  have each (i : Fin xs.length) (ys : Env δ (inputs h.args i)) :=
    (m.arms i).select_iff (m.covers i δ ((peers xs S).property.env δ (env f)) (pack δ (inputs h.args i) ys))
      (m.rhs i δ) ((h.args.result i).denote δ).point (Matrix.applyAt (h := h) i δ (env out i) ys)
  constructor
  · intro ok
    funext ⟨i, x⟩
    have eq := injective (h := h) δ i (funext fun ys => (value m δ f i ys).trans ((each i ys).mpr (ok i ys)))
    exact congrFun eq x
  · intro eq i ys
    apply (each i ys).mp
    rw [← value, eq]

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Proofs
