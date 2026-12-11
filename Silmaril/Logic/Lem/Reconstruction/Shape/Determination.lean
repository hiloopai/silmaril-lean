module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Typed

/-! # Sufficient conditions for determination of the result grouping -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape
open Core Elaboration Expression
variable {F : Fragment} {get : Lookup F} {ns : Namespace} {ps : List String} {X : Forms ps}

/-- A sufficient test for *at most* one result key on a given tree.
It does not license any node. For example, one rigid branch fixes
the result of an if-expression, but both branches must still agree. -/
def Rigid {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    Tree get ns ps X ls Γ e a → Prop
  | .form .. | .nil => TupleShape.clear a
  | .var .. | .bool | .typed .. => True
  | .global r .. => ∀ i, TupleShape.clear (r.args i)
  | .paren t | .block t | .binop t | .cons t => Rigid t
  | .app f _ => Rigid f
  | .lam (p := p) (a := b) _ _ t =>
      (TupleShape.clear b ∨ ∃ name u, simple p = some (name, some u)) ∧ Rigid t
  | .letIn _ x t => Rigid x ∧ Rigid t
  | .ite _ x y => Rigid x ∨ Rigid y
  | .pair x y | .tuple x y => Rigid x ∧ Rigid y
  | .list h t => Rigid h ∨ Rigid t

end Silmaril.Logic.Lem.Reconstruction.Shape
