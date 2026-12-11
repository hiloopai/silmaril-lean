module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Shape

/-! # A final wildcard after a cons pattern that binds two variables -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered
open Core
open Elaboration (Scope)

/-- A wildcard is the empty case only when the previous row covers
every nonempty list. Neither binder is a constructor. -/
structure Fallback (s : Scope) (b : Source.Binding) where
  arg : Surface.Pattern
  hd : Surface.Pattern
  tail : String
  z : Surface.Expr
  c : Surface.Expr
  shape : ∃ f e p q t, b.head = .function f [arg] ∧
    b.body.val = .cases (some e) [(p, c), (q, z)] ∧ ident e = param arg ∧
    rowPattern p.val = .cons hd t ∧ rowPattern q.val = .wild ∧ param t = some tail ∧
    Binders s (Source.name b) [arg, hd, t]

def fallback? (w : Elaboration.World) (s : Scope) (b : Source.Binding) : Option (Fallback s b) := do
  match fn : b.head, tree : b.body.val with
  | .function _ [arg], .cases (some e) [(p, c), (q, z)] =>
    guard (!(w.rules.any (fun rule => rule.reserved s.visible e.val)))
    match hp : rowPattern p.val, hq : rowPattern q.val with
    | .cons hd t, .wild =>
      let ⟨tl, ht⟩ ← (param t).attach
      if ok : ident e = param arg ∧ Binders s (Source.name b) [arg, hd, t] then
        return ⟨arg, hd, tl, z, c, _, e, p, q, t, fn, tree, ok.1, hp, hq, ht, ok.2⟩
      else none
    | _, _ => none
  | _, _ => none

variable {s : Scope} {b : Source.Binding} (p : Fallback s b)

def Fallback.empty := Elaboration.curry [p.arg] (Elaboration.annotate b.annotation p.z)
def Fallback.nonempty := Elaboration.curry [p.hd, p.arg] (Elaboration.annotate b.annotation p.c)

/-- For the signature proposal only. The checked premises and
equations use the original arms and their order. -/
def Fallback.hint (b : Source.Binding) : Source.Binding :=
  match b.body.val with
  | .cases e [r, (q, z)] => {b with body := ⟨b.body.span, .cases e [r, (⟨q.span, .list []⟩, z)]⟩}
  | _ => b

theorem Fallback.hint_name (b : Source.Binding) : Source.name (hint b) = Source.name b := by
  unfold hint
  split <;> rfl

end Silmaril.Logic.Lem.Recursion.Spine.Ordered
