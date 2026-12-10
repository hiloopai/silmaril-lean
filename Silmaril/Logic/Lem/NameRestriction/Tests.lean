module

import Silmaril.Logic.Lem.NameRestriction.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # Parsed name sections at the Standard entry points -/

namespace Silmaril.Logic.Lem.NameRestriction

private def sample (re x : String) : String :=
  s!"type t [name = \"{re}\"] = | X\nval f : t -> t let f {x} = {x}"

private def error? (t : Surface.Target) (src : String) : Option String :=
  match Standard.linkSources t [("sample.lem", src)] with
  | .ok _ => none
  | .error err => some err.message

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (error? t (sample "" "y")).isNone &&
  (error? t (sample ".*" "y")).isNone &&
  error? t (sample "x" "y") == some "unsupported variable name restriction" &&
  error? t (sample "x" "xyz") == some "unsupported variable name restriction" &&
  error? t "module N = struct type t [name = \"x\"] = | X end" ==
    some "unsupported variable name restriction" &&
  error? t "type r [name = \".*\"] = bool" == some "name restriction on a type abbreviation" &&
  error? t "type r [names = \".*\"] = | R" == some "expected a name restriction"

-- Preparing carriers for unrestricted text cannot authorize a different
-- restriction on the same type when the actual file is linked later.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  match Standard.linkSources t [("sample.lem", sample ".*" "y")] with
  | .error _ => false
  | .ok d =>
    match d.prepared.start [] with
    | .error _ => false
    | .ok prev =>
      (Standard.linkAfter prev [("sample.lem", sample ".*" "y")]).isOk &&
      !(Standard.linkAfter prev [("sample.lem", sample "x" "y")]).isOk

run_elab do
  for name in [``Datatype.Source.DeclaresAll.unrestricted, ``Standard.Linked.unrestricted] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.NameRestriction
