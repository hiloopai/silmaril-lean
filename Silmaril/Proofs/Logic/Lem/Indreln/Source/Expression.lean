module

public import Silmaril.Logic.Lem.Indreln.Source.Expression.Defs
public import Silmaril.Logic.Lem.Elaboration.Resolve.Defs

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Proofs

open Elaboration (World Namespace Key)

variable {w : World} {ns : Namespace} {blocked : List Key} {ls : List String}
  {e : Surface.ExprNode} {x : Inference.Expr w.frag ls.length}

theorem excludes {names z} (ref : Refers z e) (ok : Ordinary names e) : z ∉ names := by
  induction ref with
  | ident eq => cases ok with | ident h => exact eq ▸ h
  | field _ ih => cases ok with | field h => exact ih h
  | set hm _ ih => cases ok with | set hs => exact ih (hs _ hm)
  | lambda _ ih => cases ok with | lambda h => exact ih h
  | quant _ ih => cases ok with | quant h => exact ih h
  | ite hm _ ih => cases ok with | ite hs => exact ih (hs _ hm)
  | record hm _ ih => cases ok with | record hs => exact ih (hs _ hm)
  | letIn hm _ ih => cases ok with | letIn hs => exact ih (hs _ hm)
  | cases hm _ ih => cases ok with | cases hs => exact ih (hs _ hm)
  | comprehension hm _ ih => cases ok with | comprehension hs => exact ih (hs _ hm)
  | fn _ ih => cases ok with | app h _ => exact ih h
  | arg _ ih => cases ok with | app _ h => exact ih h
  | binop _ ih => cases ok with | binop h => exact ih h
  | cons _ ih => cases ok with | cons h => exact ih h
  | listHead _ ih => cases ok with | list h _ => exact ih h
  | listTail _ ih => cases ok with | list _ h => exact ih h
  | pairLeft _ ih => cases ok with | pair h _ => exact ih h
  | pairRight _ ih => cases ok with | pair _ h => exact ih h
  | tupleHead _ ih => cases ok with | tuple h _ => exact ih h
  | tupleTail _ ih => cases ok with | tuple _ h => exact ih h
  | paren _ ih => cases ok with | paren h => exact ih h
  | block _ ih => cases ok with | block h => exact ih h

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
