module

import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Grouping in composed hooks and lexical scopes -/

namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ty)

private def rules : Rules where
  target := .hol
  reserved _ e := match e with
    | .ident p => p.root.val == "watched"
    | _ => false

private abbrev H := Hooks (some rules) .unit

-- A block re-enters the common checker through a legacy callback.
private def block : H where
  expression _ _ _ _ _ go ls Γ e hint :=
    match e with
    | ⟨_, .block u⟩ => some do
      let ⟨a, t, h⟩ ← go ls Γ u hint
      return ⟨a, t, .block h⟩
    | _ => none

-- The consumer needs the key of the actual checked occurrence.
private def watch (width : Nat) : H where
  expressionKeys w _ _ ns ps _ ls Γ δ e hint :=
    match e with
    | ⟨s, .ident p⟩ =>
      if p.root.val != "watched" then none else some do
        let c ← identifier w ns ps ls Γ p hint
        let some k := c.2.shape (read 32) δ | reject s "missing grouping"
        unless (parts k.val.val).any (·.length == width) do reject s "wrong width"
        return c
    | _ => none

private def blocked : H where
  expression _ _ _ _ _ _ _ _ e _ :=
    if e.val matches .ident _ then some (reject e.span "blocked") else none

private def run (h : H) (body : String) : String :=
  match linkSourcesWith rules .unit h [("client.lem", "open import A " ++ body),
      ("a.lem", "val source [`watched`] : bool * bool * bool let source = (true,false,true)")] with
  | .error d => d.message
  | .ok _ => "ok"

private def outer := "val f : bool * bool * bool -> bool -> bool * bool * bool
  let f watched b = if b then begin watched end else source"
private def inner := "val f : bool * bool * bool -> bool * (bool * bool)
  let f watched = let watched = (true,(false,true)) in begin watched end"

#guard run (block.orElse (watch 3)) outer == "ok"
#guard run (block.orElse (watch 2)) outer == "wrong width"
#guard run (block.orElse (watch 2)) inner == "ok"
#guard run (block.orElse (watch 3)) inner == "wrong width"
#guard run (watch 3) "let f (watched : 'a * bool * 'a) = watched" == "ok"
#guard run ((watch 3).orElse blocked) "let w = watched" == "ok"
#guard run (blocked.orElse (watch 3)) "let w = watched" == "blocked"
#guard run (watch 3) "let inferred = (true,(false,true)) let w = let watched = inferred in watched" ==
  "missing grouping"

end Silmaril.Logic.Lem.Elaboration.Shape
