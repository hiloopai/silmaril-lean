module

public import Silmaril.Logic.Lem.Indreln.Source.Expression.Defs
public import Silmaril.Logic.Lem.Elaboration.Resolve.Defs

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Proofs

open Elaboration (World Namespace Key)

variable {w : World} {ns : Namespace} {blocked : List Key} {ls : List String}
  {e : Surface.ExprNode} {x : Inference.Expr w.frag ls.length}

theorem shared (r : Resolved w ns blocked ls e x) : Elaboration.Resolved w ns ls e x := by
  induction r with
  | localVar hp hi => exact .var hp hi
  | global c hl _ hk hc => exact .global c hl hk hc
  | bool => exact .bool
  | app _ _ hf hx => exact .app hf hx
  | binop _ ih => exact .binop ih
  | cons _ ih => exact .cons ih
  | pair _ _ ha hb => exact .pair ha hb
  | tuple _ _ ha hb => exact .tuple ha hb
  | nil => exact .nil
  | list _ _ ha hb => exact .list ha hb
  | paren _ ih => exact .paren ih
  | block _ ih => exact .block ih

end Silmaril.Logic.Lem.Indreln.Source.Proofs
