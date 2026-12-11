module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Typed
public import Silmaril.Logic.Lem.Elaboration.Shape.Expression

/-! # Agreement with lexical binding in grouped search -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape
open Core Elaboration Expression
variable {F : Fragment} {get : Lookup F} {ns : Namespace} {ps : List String}

/-- The ordinary variable grammar never tests for constructors. The
pattern-aware grouping reader does. This sufficient disjointness check
mentions only names bound in the tree, not the other names in scope. -/
def VariableBinders {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode}
    {a : Ty ps.length} : Tree get ns ps (Expression.ordinary ps) ls Γ e a → Prop
  | .form op _ => nomatch op
  | .var .. | .global .. | .bool | .nil => True
  | .paren t | .block t | .typed _ t | .binop t | .cons t => VariableBinders t
  | .lam (x := x) _ _ t => ns.constructorAt [x] = none ∧ VariableBinders t
  | .letIn (x := x) _ v t => ns.constructorAt [x.val] = none ∧ VariableBinders v ∧ VariableBinders t
  | .app x y | .pair x y | .tuple x y | .list x y => VariableBinders x ∧ VariableBinders y
  | .ite c t f => VariableBinders c ∧ VariableBinders t ∧ VariableBinders f

end Silmaril.Logic.Lem.Reconstruction.Shape
