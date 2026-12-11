module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # String patterns in both Standard selections -/

namespace Silmaril.Logic.Lem.Pattern.StringLiteral.Tests
open Elaboration

private def patterns := "
  let exact = function
    \"\" -> true | \"123\" -> true
    | \"\\xC3\\xA9\" -> true | \"é\" -> false
    | \"\\000\\n\" -> true | _ -> false end
  type message = Text of string | Done
  let nested x = match x with Text \"123\" -> true | _ -> false end"

private def probes := "
  open import Patterns
  assert empty : exact \"\"
  assert hit : exact \"123\"
  assert short : exact \"12\"
  assert long : exact \"1234\"
  assert order : exact \"132\"
  assert high : exact \"é\"
  assert escaped : exact \"\\195\\169\"
  assert control : exact \"\\x00\\010\"
  assert zero : exact \"\\000\"
  assert yes : nested (Text \"123\")
  assert no : nested (Text \"1234\")
  assert stop : nested Done"

private def run (t : Surface.Target) : Check (List Bool) :=
  (Standard.linkSources t [("patterns.lem", patterns)]).bind fun base =>
  (Standard.linkAfter base [("probes.lem", probes)]).map fun d => d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t).toOption == some [true, true, false, false, false, true, true, true, false, true, false, false]

-- Ill-typed or uncovered rows must fail, including a row after a catch-all.
private def bad := [
  "let f (x : list char) = match x with \"abc\" -> true | _ -> false end",
  "let f = function \"\" -> true | \"a\" -> false end",
  "let f = function _ -> true | \"x\" -> [] end",
  "let f = function \"x\" -> true | #'x' -> true | _ -> false end"]

#guard bad.all fun s => (Surface.parseFileNamed "bad.lem" s).isOk &&
  [Surface.Target.hol, .isabelle].all (fun t => !(Standard.linkSources t [("bad.lem", s)]).isOk)

-- A string must decode as UTF-8. Character literals have a different range.
#guard !(Surface.parseFileNamed "bad.lem" "let f = function \"\\xFF\" -> true | _ -> false end").isOk

end Silmaril.Logic.Lem.Pattern.StringLiteral.Tests
