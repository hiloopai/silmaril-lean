module

import Silmaril.Logic.Lem.Library.Lists.Mapping.Tests
meta import Silmaril.Logic.Lem.Library.Lists.Mapping.Tests

import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked
meta import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked

/-! # Reordered equations with one or more parameters -/

namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split.Tests
open Elaboration

private def syntaxFile := "
type term = Const of bool | Wrap of decl
and decl = Bind of term
type series = Nil | Next of bool * series"

private def functions := "open import Syntax
let rec
visit a (Bind x) = Bind (recolor a x)
and recolor c (Wrap d) = Wrap (visit false d)
and recolor b (Const old) = Const b

let rec push (Next x xs) last = Next x (push xs last)
and push Nil y = Next y Nil"

private def client := "open import Syntax Walk
let inspect = [
  (match visit true (Bind (Const false)) with Bind (Const true) -> true | _ -> false end);
  (match recolor true (Wrap (Bind (Const true))) with Wrap (Bind (Const false)) -> true | _ -> false end);
  (match push (Next true Nil) false with Next true (Next false Nil) -> true | _ -> false end)]"

private def run (t : Surface.Target) (text : String) (withClient : Bool) : Check (List Bool) :=
  let sources := [("syntax.lem", syntaxFile), ("walk.lem", text)]
  (parseSources (if withClient then sources ++ [("client.lem",client)] else sources)).bind fun fs =>
  (Standard.prepare t fs).bind fun p =>
  (linkFilesWith _ _ (adapter p).hooks fs).bind fun dev => do
    if !withClient then return []
    for name in ["visit","recolor","push"] do
      let some x := site? dev ["Walk",name] | reject default "missing equations"
      have _ := x.linked (.adapter p)
    let _ := dev.world.types
    let obs ← dev.exported ⟨⟨default,"Client"⟩, [⟨default,"inspect"⟩]⟩ (.list .bool)
    return obs.term.value dev.world.runtime Fin.elim0

private def accepts (text : String) (expected : List Bool) : Bool :=
  [Surface.Target.hol, .isabelle].all fun t => (run t text true).toOption == some expected

private def rejects (from_ to_ : String) : Bool :=
  [Surface.Target.hol, .isabelle].all fun t =>
    match run t (functions.replace from_ to_) false with
    | .error e => e.span.start.file == "walk.lem"
    | .ok _ => false

#guard accepts functions [true,true,true]
#guard accepts (functions.replace "visit false d" "visit c d") [true,false,true]

-- Wrong sorts, wrong argument types, malformed payloads and repeated binders.
#guard rejects "Bind (recolor a x)" "Bind (visit a x)"
#guard rejects "visit false d" "visit d d"
#guard rejects "Wrap (visit false d)" "Const (visit false d)"
#guard rejects "Const b" "Const (Wrap b)"
#guard rejects "Next y Nil" "Next y y"
#guard rejects "push (Next x xs) last" "push (Next x xs) xs"

-- No coverage certificate for a missing or duplicate occurrence, a
-- catch-all, a recursive argument rebuilt by the caller or a new name.
#guard rejects "and recolor b (Const old) = Const b" ""
#guard rejects "and push Nil y = Next y Nil" "and push Nil y = Next y Nil and push Nil y = Next y Nil"
#guard rejects "and push Nil y" "and push _ y"
#guard rejects "push xs last" "push (Next x xs) last"
#guard rejects "and recolor b" "and other b"

private def relabel := "open import Syntax Walk List
  let lift b rows = List.map (fun (key,t) -> (key, Walk.recolor b t)) rows"

private def useLabels := "open import Syntax Adapt
  let inspect = [
    (match lift true [(false,Const false)] with [(false,Const true)] -> true | _ -> false end);
    (match lift false [(Nil,Const true)] with [(Nil,Const false)] -> true | _ -> false end)]"

private def mapped (t : Surface.Target) (lib code : String) (consumer : Bool) : Check (List Bool) :=
  let deps := Library.Lists.Mapping.Tests.files lib ++
    [("syntax.lem",syntaxFile), ("walk.lem",functions), ("adapt.lem",code)]
  (parseSources (if consumer then deps ++ [("client.lem",useLabels)] else deps)).bind fun fs =>
  (Standard.prepare t fs).bind fun p =>
  (linkFilesWith _ _ (adapter p).hooks fs).bind fun dev => do
    if !consumer then return []
    let _ := dev.world.types
    let obs ← dev.exported ⟨⟨default,"Client"⟩, [⟨default,"inspect"⟩]⟩ (.list .bool)
    return obs.term.value dev.world.runtime Fin.elim0

private def labeled (t : Surface.Target) : Bool :=
  let lib := Library.Lists.Mapping.Tests.source
  (mapped t lib relabel true).toOption == some [true,true] &&
    -- A different function at the same key must keep its actual meaning.
    (mapped t (lib.replace "count_map f l 0" "[]") relabel true).toOption == some [false,false] &&
    match mapped t lib (relabel.replace "recolor b t" "recolor t t") false with
    | .error e => e.span.start.file == "adapt.lem"
    | .ok _ => false

#guard labeled .hol
#guard labeled .isabelle

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split.Tests
