module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Header

/-! # The symbolic expression obtained by restoring the written header -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
variable {F : Core.Fragment} {ns : Elaboration.Namespace} {s : Signature} {raw : Surface.ExprNode}
    {ls : Locals s} {a : s.params.Ty}

/-- Closing at the syntax level preserves references under conversions
and total vector captures. It never resolves the operand a second time. -/
def Header.wrap (u : Expr F s.scheme.ranges (ctx ls) a) :
    {xs : Locals s} → {e : Surface.ExprNode} → {b : s.params.Ty} →
    Header ns raw ls a xs e b → Expr F s.scheme.ranges (ctx xs) b
  | _, _, _, .raw => u
  | _, _, _, .typed _ h => h.wrap u
  | _, _, _, .convert same h => .convert (h.wrap u) same
  | _, _, _, .lam _ _ h => .lam (h.wrap u)
  | xs, _, _, .capture c _ _ h => c.lambda xs (h.wrap u)

end Silmaril.Logic.Lem.Numeric.Source.Whole
