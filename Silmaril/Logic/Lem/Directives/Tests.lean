module

public import Silmaril.Logic.Lem.Directives.Thms
public import Silmaril.Logic.Lem.Surface.Defs
meta import Silmaril.Logic.Lem.Directives.Thms
meta import Silmaril.Logic.Lem.Surface.Defs

/-! # Parsed Lem directive and expansion regressions -/

namespace Silmaril.Logic.Lem.Directives.Tests
open Surface
open Elaboration (Key Check)

private def env : Resolver
  | .function, ["f"] | .function, ["Alias", "f"] => some ⟨["M", "f"], 2⟩
  | .field, ["f"] => some ⟨["M", "f"], 1⟩
  | .ty, ["t"] => some ⟨["M", "t"], 1⟩
  | _, _ => none

private def run (s : String) : Check (List Update) := do
  return (← (← parseFile s).decls.mapM (prepare env ["M"])).flatten

private def slot (s : String) (t : Target := .hol) (k : Component := .function) : Check Slot := do
  collect t ⟨k, ["M", "f"]⟩ (← run s)

private def metadata := "declare ascii_rep function Alias.f = `foo_1`
  declare {hol} ascii_rep field f = `theField`
  declare rename function f = bar
  declare non_exec termination_argument f = manual
  declare ~{hol} compile_message f = \"diagnostic\"
  declare set_flag flag = ignored"

#guard ((run metadata).toOption.map fun us => (us.filterMap Update.alias?).map Prod.fst) ==
  some ["foo_1"]
#guard ((slot metadata).toOption.map fun s =>
  (s.presentation.ascii, s.presentation.automatic, s.presentation.message)) ==
    some (some "foo_1", some false, none)
#guard ((slot metadata .lem).toOption.map fun s => (s.presentation.ascii, s.presentation.renamed)) ==
  some (none, some "bar")
#guard ((slot metadata .ocaml).toOption.map fun s =>
  (s.presentation.automatic, s.presentation.message)) == some (none, some "diagnostic")
#guard ((slot metadata .hol .field).toOption.bind fun s => s.presentation.ascii) == some "theField"

private def rejects (s : String) : Bool :=
  (parseFile s).toOption.isSome && (run s).toOption.isNone

#guard [
  "declare {} rename function absent = foo",
  "declare ascii_rep type t = `name`",
  "declare ascii_rep field f = `a-b`",
  "declare ascii_rep function f = `_1`",
  "declare hol target_rep field f x y = x",
  "declare hol target_rep function f x x = x",
  "declare hol target_rep function f x = infix `+`",
  "declare hol target_rep function f x = special \"%e%e\" x",
  "declare hol target_rep type t = bool",
  "declare hol target_rep type t 'a = list 'b",
  "declare hol target_rep type t ''n = 'n",
  "declare isabelle target_sorts t = _ `len`",
  "declare pattern_match exhaustive t 'a = [f; Alias.f]",
  "declare pattern_match inexhaustive t 'a = [f] f",
  "let inline f (x, y) = x",
  "let lem_transform {hol} f x = x"
].all rejects

#guard (run "declare hol target_rep type t = `poly`").toOption.isSome
#guard (run "declare hol target_rep function f x = special \"%e%e\" x x").toOption.isSome

private def overrideRep := "let inline f x y = x declare hol target_rep function Alias.f = `K`"

#guard ((slot overrideRep).toOption.bind fun s => s.obligations.term.map (·.val.origin)) ==
  some .targetRep
#guard ((slot overrideRep .isabelle).toOption.bind fun s => s.obligations.term.map (·.val.origin)) ==
  some .inline
#guard (slot (overrideRep ++ " declare hol target_rep function f = `K`")).toOption.isNone
#guard (slot "let inline {hol} f x y = x let inline f x y = y").toOption.isNone

private def imports := "import A open B open import {hol} `ATheory` include import {ocaml} `B`
  module N = struct import C open import {hol} `CTheory` end"

#guard ((parseFile imports).toOption.map fun f =>
  (f.imports.map Elaboration.components, backendImports .hol f, backendImports .html f)) ==
    some ([["A"]], ["ATheory"], ["ATheory", "B"])

private def sig : Elaboration.Signature :=
  ⟨["a", "b"], .arr (.param 0) (.arr (.param 1) (.param 0))⟩

/-- Run the polymorphic partial application underneath a same-typed binder.
Also used on the actual specification and template in library/function.lem. -/
public def testConst (scheme : Scheme) (u : Located Template) : Check Bool := do
  let ⟨s, _⟩ ← Elaboration.signature 50 scheme
  unless s.scheme = sig.scheme do Elaboration.reject u.span "unexpected scheme"
  let b ← u.val.check u.span 50 .initial (.mk [] [] []) sig
  let call : Core.Term (Elaboration.World.initial.frag.sum (Elaboration.single sig.scheme))
      (Fin.elim0 : Core.Ctx 0 0) (.arr .bool (.arr .bool .bool)) :=
    .lam (.app (.global ⟨sig.scheme, Sum.inr Elaboration.Single.fresh, fun _ => .bool⟩) (.var 0))
  match (Inline.expand (Inline.definitions b.definitions) call).erase with
  | .lam .bool (.lam .bool (.var i)) => return i.val == 1
  | _ => return false

private def checkConst (s : String) : Option Bool := do
  let file ← (parseFile "val f : forall 'a 'b. 'a -> 'b -> 'a").toOption
  let [⟨_, .spec _ _ scheme⟩] := file.decls | none
  let t ← (← (slot s).toOption).obligations.term
  (testConst scheme t).toOption

#guard checkConst "let inline f x y = x" == some true
#guard checkConst "let lem_transform f x y = x" == some true
#guard checkConst "declare hol target_rep function f x = fun y -> x" == some true
#guard (checkConst "declare hol target_rep function f x y = y").isNone
#guard (checkConst "declare hol target_rep function f x y = (`K` x y)").isNone
#guard (checkConst "declare hol target_rep function f x y = special \"%e\" x").isNone
#guard (checkConst "declare hol target_rep function f =").isNone

private def existing (expected : Elaboration.Signature) : Check Bool := do
  let key := ["M", "f"]
  let w := Elaboration.World.initial.extend key sig.scheme (.lam (.lam (.var 1)))
  let m := Elaboration.Namespace.mk ["M"] [("f", key)] []
  let ns := Elaboration.Namespace.mk ["Here"] [("Alias", key)] [("Alias", m)]
  let f ← parseFile "declare isabelle target_rep function Alias.f x y = x"
  let us ← f.decls.mapM (prepare (resolver w ns) ns.identity)
  let some tpl := (← collect .isabelle ⟨.function, key⟩ us.flatten).obligations.term
    | Elaboration.reject default "missing selected template"
  let _ ← tpl.val.checkExisting tpl.span 50 w ns key expected
  return true

#guard (existing sig).toOption == some true
#guard (existing ⟨[], .arr .bool (.arr .bool .bool)⟩).toOption.isNone

private def conflict (s : String) (symbol : Subject) : Bool :=
  match run s with
  | .error _ => false
  | .ok us => (collect .hol symbol us).toOption.isNone

#guard conflict "declare rename module = a declare {hol} rename module = b" ⟨.mod, ["M"]⟩
#guard conflict "declare hol target_sorts t = _ declare hol target_sorts t = _" ⟨.ty, ["M", "t"]⟩

end Silmaril.Logic.Lem.Directives.Tests
