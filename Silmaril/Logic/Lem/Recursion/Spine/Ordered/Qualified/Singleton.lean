module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Shape

/-! # An ordered singleton row before a recursive cons row -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified
open Core
open Elaboration (Scope)

/-- The singleton row retains the original formal. Only in the last
row may the tail reuse its name. No pattern binds the function. -/
structure Singleton (s : Scope) (b : Source.Binding) where
  arg : Surface.Pattern
  one : Surface.Pattern
  hd : Surface.Pattern
  tl : String
  z : Surface.Expr
  u : Surface.Expr
  c : Surface.Expr
  shape : ∃ f e p q r t, b.head = .function f [arg] ∧
    b.body.val = .cases (some e) [(p, z), (q, u), (r, c)] ∧ ident e = param arg ∧
    rowPattern p.val = .list [] ∧ rowPattern q.val = .list [one] ∧ rowPattern r.val = .cons hd t ∧
    param t = some tl ∧ Binders s (Source.name b) [arg, one] ∧
    Binders s (Source.name b) (hd :: t :: stepArgs [arg] 0 tl)

def singleton? (w : Elaboration.World) (s : Scope) (b : Source.Binding) : Option (Singleton s b) := do
  match fn : b.head, tree : b.body.val with
  | .function _ [arg], .cases (some e) [(p, z), (q, u), (r, c)] =>
    guard (!(w.rules.any (fun rule => rule.reserved s.visible e.val)))
    match hp : rowPattern p.val, hq : rowPattern q.val, hr : rowPattern r.val with
    | .list [], .list [one], .cons hd t =>
      let ⟨tl, ht⟩ ← (param t).attach
      if ok : ident e = param arg ∧ Binders s (Source.name b) [arg, one] ∧
          Binders s (Source.name b) (hd :: t :: stepArgs [arg] 0 tl) then
        return ⟨arg, one, hd, tl, z, u, c, _, e, p, q, r, t, fn, tree, ok.1, hp, hq, hr, ht, ok.2⟩
      else none
    | _, _, _ => none
  | _, _ => none

variable {s : Scope} {b : Source.Binding} (p : Singleton s b)

def Singleton.empty := Elaboration.curry [p.arg] (Elaboration.annotate b.annotation p.z)
def Singleton.short := Elaboration.curry [p.one, p.arg] (Elaboration.annotate b.annotation p.u)
def Singleton.long := Elaboration.curry (p.hd :: stepArgs [p.arg] 0 p.tl) (Elaboration.annotate b.annotation p.c)
def Singleton.shadow := reuse [p.arg] 0 p.tl

/-- Inspect the actual decreasing tail. Both alternatives still
return a function awaiting its original arguments. -/
def chooseShort {F : Fragment} (data : Hom Data.fragment F) (lists : Hom Lists.fragment F)
    {n} {a r : Ty n} (u c : Term F (stepCtx a) r) : Term F (stepCtx a) r :=
  let keep : Term F (stepCtx a) (.arr r (branch a r)) := .lam (.lam (.lam (.var 2)))
  .app (.app (.app (inspect data lists a r) (.var 0)) u) (.app keep c)

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified
