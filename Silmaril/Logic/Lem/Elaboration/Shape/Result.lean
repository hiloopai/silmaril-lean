module

public import Silmaril.Logic.Lem.Elaboration.Expression.Defs

/-! # Optional source evidence alongside an ordinary lowering derivation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core (Ctx Ty)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- Fix the lexical scope, parameter names and local names at the call site. -/
abbrev Shape.Judgment {n d} (Γ : Ctx n d) :=
  Shape.Locals Γ → Surface.ExprNode → {a : Ty n} → TupleShape.Key a → Prop

/-- A reader may use the checked term to guide search. It must justify
the returned key against the original node in the supplied context. -/
abbrev Shape.Reader (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (R : Shape.Judgment Γ) :=
  (δ : Shape.Locals Γ) → {e : Surface.ExprNode} → {a : Ty ps.length} →
    Checked w ns ps ls Γ e a → Option {x : TupleShape.Key a // R δ e x}

def Checked.shape {R : Shape.Judgment Γ} {e a} (c : Checked w ns ps ls Γ e a)
    (read : Shape.Reader w ns ps ls Γ R) (δ : Shape.Locals Γ) :
    Option {x : TupleShape.Key a // R δ e x} :=
  read δ c

end Silmaril.Logic.Lem.Elaboration
