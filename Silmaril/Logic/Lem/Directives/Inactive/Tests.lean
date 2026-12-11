module

import all Silmaril.Logic.Lem.Directives.Inactive.Thms
import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Directives.Inactive.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Lean.Util.CollectAxioms

/-! # Excluded inline alternatives in parsed programs -/

namespace Silmaril.Logic.Lem.Directives.Inactive.Tests
open Elaboration CrossTarget
open scoped Shallow
local instance : DecidableEq Core.Scheme := Library.Adapter.sameScheme

-- The earlier ordinary job and the later override have different meanings.
-- A parameter of the caller may share the name of the inner binder.
private def program := lem_files% ["test.lem" => "val f : bool -> bool -> bool
let f x y = y
let inline {ocaml} f x = fun y -> x
assert kept : f false true"]
private def hol := lem_standard% program .hol
private def isa := lem_standard% program .isabelle

example : (checkInlines (.standard hol)).isOk := by lem_rfl
example : (Spine.checkStrict (.standard hol) (.standard isa)).isOk := by lem_rfl
example : (hol.development.claims.map (·.run)) = [true] := by lem_rfl

/-- Inspect the actual lowered alternative under an open caller binder.
The inserted caller variable must skip the remaining argument. -/
private def captured : Option Nat := do
  let d := Spine.standard hol
  let (path, decl) ← (declarations d.source.inputs)[2]?
  let .value (.inline ts b) := decl.val | none
  let .ok a := checkInline d path decl.span ts b | none
  let sig : Core.Scheme := ⟨0, .arr .bool (.arr .bool .bool)⟩
  let ⟨scheme, sym⟩ ← a.site.world.lookup (a.site.scope.key a.primary)
  if h : a.req.2.lower = sig ∧ scheme = sig then do
    let body : Elaboration.Body _ sig := h.1 ▸ a.body.closed
    let r : Core.Ref (a.site.view (a.site.scope.key a.primary) a.fuel).frag 0 :=
      ⟨sig, .inl (h.2 ▸ sym), Fin.elim0⟩
    let ctx : Core.Ctx 0 1 := fun _ => .bool
    let part := Inline.apply (Γ := ctx) (Linker.insertBody r body) (.var 0)
    let .lam _ (.var i) := part.erase | none
    return i.val
  else none

example : captured = some 1 := by lem_rfl

private def observe (text : String) : Option (Bool × Bool × Bool) := do
  let ss := [("sample.lem", text)]
  let .ok h := Standard.linkSources .hol ss | none
  let .ok i := Standard.linkSources .isabelle ss | none
  return ((compare h i).isOk, (checkInlines (.standard h)).isOk, (Spine.checkStrict (.standard h) (.standard i)).isOk)

private def pre := "val f : bool -> bool let f x = x let inline {ocaml} f x = "
private def bad := some (true, false, false)
private def good := some (true, true, true)

#guard observe (pre ++ "missing") == bad
#guard observe (pre ++ "missing let missing = true") == bad
#guard observe (pre ++ "fun z -> z") == bad
#guard observe (pre ++ "`I` x") == bad
#guard observe (pre ++ "false") == good
#guard observe (pre ++ "f x") == bad
#guard observe "val f : bool -> bool let inline {coq} f x = x let {hol;isabelle} f x = false" == good
#guard observe "val f : bool -> bool -> bool let f x y = x let inline {coq} f y y = y" == bad
#guard observe "module M = struct val f [`keep`] : bool -> bool let f x = x
  let inline {ocaml} keep x = x end assert fine : M.keep true" == good

private def factory := "instance (Req bool) let req x = x end "
private def classes (before after : String) :=
  "class (Tag 'a) val tag : 'a -> bool end class (Req 'a) val req : 'a -> bool end " ++ before ++
  "val test : forall 'a. Tag 'a => 'a -> bool let test x = tag x
  let inline {ocaml} test x = req true " ++ after

#guard observe (classes factory "") == good
#guard observe (classes "" factory) == bad
#guard observe (classes "" "") == bad

private def hidden (prefixText : String) :=
  "class (Tag 'a) val {coq} tag : 'a -> bool end
val f : forall 'a. " ++ prefixText ++
  "'a -> bool
let f x = true
let inline {coq} f = tag"

#guard observe (hidden "Tag 'a => ") == good
#guard observe (hidden "") == bad

run_elab do
  for name in [``Site.atSource, ``Site.extensions, ``Site.notes, ``Candidate.typed, ``Candidate.eval_closed, ``Linker.insertBody_apps_iff,
      ``checkInlines, ``Spine.Strict.excludedInline] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Directives.Inactive.Tests
