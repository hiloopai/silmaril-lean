module

import all Silmaril.Logic.Lem.Directives.Inactive.Replacement.Word
import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Word
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Lean.Util.CollectAxioms

/-! # Private replacement checks and actual partial application -/

namespace Silmaril.Logic.Lem.Directives.Inactive.Replacement.Tests
open Elaboration CrossTarget
open scoped Shallow
local instance : DecidableEq Core.Scheme := Library.Adapter.sameScheme

private def program := lem_files% ["test.lem" => "val f : bool -> bool -> bool
let f x y = y
declare coq target_rep function f x = fun y -> x
assert kept : f false true"]
private def hol := lem_standard% program .hol
private def isa := lem_standard% program .isabelle

example : (Spine.checkStrict (.standard hol) (.standard isa)).isOk := by lem_rfl

/-- Compare the partially substituted alternative to the canonical
selected symbol. The caller's open variable must pass the remaining binder. -/
private def outcome (x y : Bool) : Option (Bool × Bool) := do
  let d := Spine.standard hol
  let (path, decl) ← (declarations d.source.inputs)[2]?
  let u ← input? decl.val
  let .ok a := check d path decl.span u.dst u.kind u.id u.xs u.rhs | none
  let sig : Core.Scheme := ⟨0, .arr .bool (.arr .bool .bool)⟩
  let ⟨s, sym⟩ ← a.site.world.lookup a.key
  if eq : a.req.2.lower = sig ∧ s = sig then do
    let v := a.site.view a.key a.fuel
    letI := v.types
    let b : Elaboration.Body v.frag sig := eq.1 ▸ a.closed
    let r : Core.Ref v.frag 0 := ⟨sig, .inl (eq.2 ▸ sym), Fin.elim0⟩
    let Γ : Core.Ctx 0 1 := fun _ => .bool
    let part := Inline.apply (Γ := Γ) (Linker.insertBody r b) (.var 0)
    let result := Inline.apply part (.bool y)
    return (result.eval v.runtime Fin.elim0 (fun _ => x), (v.runtime sig r.sym Fin.elim0) x y)
  else none

example : outcome false true = some (false, true) := by lem_rfl
example : outcome true true = some (true, true) := by lem_rfl

private def observeFiles (ss : Sources) : Option (Bool × Bool × Nat) := do
  let .ok h := Standard.linkSources .hol ss | none
  let .ok i := Standard.linkSources .isabelle ss | none
  return ((checkReplacements (.standard h)).isOk, (Spine.checkStrict (.standard h) (.standard i)).isOk,
    (outstanding h.source.inputs [.hol, .isabelle]).length)

private def observe (text : String) := observeFiles [("sample.lem", text)]

private def pre := "val f : bool -> bool let f x = x declare coq target_rep function "
private def good := some (true, true, 0)
private def bad := some (false, false, 0)

#guard observe (pre ++ "g x = true") == bad
#guard observe (pre ++ "f x = missing") == bad
#guard observe (pre ++ "f x = missing let missing = true") == bad
#guard observe (pre ++ "f x y = x") == bad
#guard observe (pre ++ "f x = fun y -> y") == bad
#guard observe (pre ++ "f x = false") == good
#guard observe (pre ++ "f = fun x -> x") == good
#guard observe (pre ++ "f x = if true then x else `foreign`") == some (true, true, 1)
#guard observe (pre ++ "f x = (``x : bool)") == some (true, true, 1)
#guard observe (pre ++ "f = infix `opaque`") == some (true, true, 1)
#guard observe "module M = struct val f [`keep`] : bool -> bool let f x = x
  declare coq target_rep function keep x = x end assert fine : M.keep true" == good
#guard observeFiles [("m.lem", "val f [`keep`] : bool -> bool let f x = x"),
  ("sample.lem", "import M declare coq target_rep function M.keep x = x")] == good

private def agrees (s : String) : Option Bool := do
  let .ok h := Standard.linkSources .hol [("sample.lem", pre ++ s)] | none
  let (k, p) ← (declarations h.source.inputs)[2]?
  let x ← input? p.val
  let .ok b := check (.standard h) k p.span x.dst x.kind x.id x.xs x.rhs | none
  return b.agreement?.isSome

#guard agrees "f x = x" == some true
#guard agrees "f x = false" == some false
#guard agrees "f x = if true then x else `backend`" == none

private def factory := "instance (Tag bool) let tag x = x end "
private def prefixText :=
  "class (Tag 'a) val tag : 'a -> bool end val f : forall 'a. Tag 'a => 'a -> bool let f x = tag x "
private def replace := "declare coq target_rep function f x = "

#guard observe (prefixText ++ replace ++ "true") == good
#guard observe (prefixText ++ replace ++ "tag x") == bad
#guard observe (prefixText ++ factory ++ replace ++ "tag true") == good
#guard observe (prefixText ++ replace ++ "tag true " ++ factory) == bad

run_elab do
  for name in [``outstanding_iff, ``Covered.excluded, ``Body.eval_closed, ``Body.eval_dictionaries,
      ``Inactive.Pair.factories, ``Pair.factories, ``Agrees.substitute, ``Body.agreement?, ``Word.refute?,
      ``checkReplacements, ``Spine.Strict.excludedReplacement] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Directives.Inactive.Replacement.Tests
