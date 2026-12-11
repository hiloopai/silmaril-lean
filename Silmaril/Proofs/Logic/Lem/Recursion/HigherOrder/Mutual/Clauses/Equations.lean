module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Body

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Proofs
open Core Reconstruction.Expression
open Pattern.Expression (pack)
variable {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Source.Binding} {ps xs : List String}
  {S : Signature ps.length xs.length} {e : Exports ps S} {h : Header w s bs ps xs S e}
  {D : TypeModel} {O : @Pattern.Observations D} {M : Model w.frag} {R : Pattern.Resolver M ps.length}
  {X : Forms ps} (m : Matrix h R X) (δ : TyEnv ps.length) (f : Table S δ Id) (i : Fin xs.length)

private theorem applies : Matrix.applyAt (D := D) (h := h) i δ = ⇑(Body.observe (arrow h.args i) δ) :=
  (Body.observe_eq (arrow h.args i) δ).symm

theorem value (ys : Env δ (inputs h.args i)) :
    Matrix.applyAt (h := h) i δ (env (step m.bodies M δ f) i) ys =
      (m.arms i).select δ (m.rhs i δ) ((peers xs S).property.env δ (env f))
        (pack δ (inputs h.args i) ys) ((h.args.result i).denote δ).point := by
  have children : (fun j => (m.emitted i j).eval M δ) = m.rhs i δ :=
    funext fun j => (m.tree i j).eval_emit m.data m.lists (m.realizes δ) (m.meets i j)
  rw [← children, applies]
  exact Body.value (peers xs S).property.types (arrow h.args i)
    ⟨w.lists, m.lists⟩ (m.arms i) (m.emitted i) δ (env f) ys

private theorem injective : Function.Injective (Matrix.applyAt (D := D) (h := h) i δ) :=
  by rw [applies]; exact (Body.observe (arrow h.args i) δ).injective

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
