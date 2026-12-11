module

public import Silmaril.Logic.Lem.Numeric.Source.Quantifiers.Defs

/-! # Propose symbolic domains from lexical type ascriptions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Quantifiers
open Elaboration (Namespace)

/-- Propose domains from ascriptions, function arguments and the Boolean
result of a quantifier. Under nested quantifiers, discard evidence for
shadowed names. The checker revisits the complete original matrix. -/
def evidence (ns : Namespace) (ps : Params) :
    Nat → Surface.ExprNode → Option ps.Ty → Option ps.Ty × List (String × ps.Ty)
  | 0, _, _ => (none, [])
  | n+1, e, expected =>
    let go := evidence ns ps n
    match e with
    | .ident ⟨x, []⟩ => (expected, expected.toList.map (x.val, ·))
    | .paren x | .block x => go x.val expected
    | .typed x t =>
      let a := (lowerTypeIn ns ps n t).toOption.map Subtype.val
      (a, (go x.val a).2)
    | .app f x =>
      let (a, ls) := go f.val none
      match a with
      | some (.arr b c) => (some c, ls ++ (go x.val (some b)).2)
      | _ => (none, ls ++ (go x.val none).2)
    | .quant _ bs e =>
      (some .bool, (go e.val (some .bool)).2.filter fun x => bs.all (fresh x.1))
    | .ite c x y => (none, (go c.val none).2 ++ (go x.val none).2 ++ (go y.val none).2)
    | .binop x _ y => (none, (go x.val none).2 ++ (go y.val none).2)
    | .access x .. => (none, (go x.val none).2)
    | _ => (none, [])

end Silmaril.Logic.Lem.Numeric.Source.Quantifiers
