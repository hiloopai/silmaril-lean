module

import all Silmaril.Logic.Lem.Directives.Inactive.TypeRep.Thms
meta import Silmaril.Logic.Lem.Directives.Inactive.TypeRep.Thms
meta import Lean.Util.CollectAxioms

/-! # Substitutions omitted by both prover selections -/

namespace Silmaril.Logic.Lem.Directives.Inactive.TypeRep.Tests
open Elaboration CrossTarget

private def inspect (text : String) : Option (Bool × Bool × Nat) := do
  let ss := [("sample.lem", text)]
  let .ok a := Standard.linkSources .hol ss | none
  let .ok b := Standard.linkSources .isabelle ss | none
  let h := Spine.standard a
  let i := Spine.standard b
  return ((checkTypes h).isOk && (checkTypes i).isOk, (h.checkStrict i).isOk,
    (Readback.sites h.source.inputs (fun t => t == .coq)).length)

private def pre := "type box 'a = Box of 'a declare coq target_rep type "
private def good := some (true, true, 0)
private def bad := some (false, false, 0)

#guard inspect (pre ++ "box 'a = list 'a") == good
#guard inspect (pre ++ "missing 'a = list 'a") == bad
#guard inspect (pre ++ "box = bool") == bad
#guard inspect (pre ++ "box 'a = 'b") == bad
#guard inspect (pre ++ "box 'a = later type later = Late of nat") == bad
#guard inspect (pre ++ "box 'a = bool declare coq target_rep type box 'x = nat") == bad
#guard inspect (pre ++ "box 'a = list (`foreign` 'a)") == some (true, true, 1)
#guard inspect "declare coq target_rep type vector 'a ''n = vector 'a (''n + 1)" == good
#guard inspect "declare coq target_rep type vector ''n 'a = vector 'a ''n" == bad
#guard inspect "declare coq target_rep type vector 'a ''n = vector 'a ''m" == bad

run_elab do
  for name in [``Spine.Strict.excludedType, ``Agrees.subst, ``Body.identity?, ``Body.agreement?,
      ``Readback.outstanding_term, ``Readback.type_iff] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Directives.Inactive.TypeRep.Tests
