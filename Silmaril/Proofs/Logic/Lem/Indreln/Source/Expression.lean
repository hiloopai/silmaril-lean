module

public import Silmaril.Logic.Lem.Indreln.Source.Expression.Defs

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Proofs

open Core Elaboration

variable {w : World} {ns : Namespace} {blocked : List Key} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {a : Ty ps.length} {e : Surface.ExprNode} {x : Inference.Expr w.frag ls.length}

theorem lowers (r : Resolved w ns blocked ls e x) (t : Term w.frag Γ a) (ht : Inference.forget t.erase = x) :
    Lowers w ns ps ls Γ e a t.erase := by
  induction r generalizing a with
  | localVar h hi =>
      cases t <;> cases ht
      exact .var h hi
  | global c hl _ hk hc =>
      cases t <;> cases ht
      exact .global _ hl hk hc
  | bool =>
      cases t <;> cases ht
      exact .bool
  | app _ _ hf hx =>
      cases t <;> cases ht
      exact .app (hf _ rfl) (hx _ rfl)
  | binop _ ih => exact .binop (ih t ht)
  | paren _ ih => exact .paren (ih t ht)
  | block _ ih => exact .block (ih t ht)

end Silmaril.Logic.Lem.Indreln.Source.Proofs
