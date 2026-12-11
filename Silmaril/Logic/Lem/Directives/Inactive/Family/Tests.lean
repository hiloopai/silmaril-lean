module

import all Silmaril.Logic.Lem.Directives.Inactive.Family.Thms
import all Silmaril.Logic.Lem.Directives.Inactive.Replacement.FieldUse
import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Silmaril.Logic.Lem.Directives.Inactive.Family.Thms
meta import Silmaril.Logic.Lem.Directives.Inactive.Replacement.FieldUse
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Lean.Util.CollectAxioms

/-! # Checking symbolic ranges, class assumptions and selector namespaces -/

namespace Silmaril.Logic.Lem.Directives.Inactive.Tests
open Elaboration CrossTarget

private def results (ss : Sources) : Option (Bool × Bool × Bool) := do
  let .ok h := Standard.linkSources .hol ss | none
  let .ok i := Standard.linkSources .isabelle ss | none
  return ((checkTemplates (.standard h)).isOk, (checkTemplates (.standard i)).isOk,
    (Spine.checkStrict (.standard h) (.standard i)).isOk)

private def one (s : String) := results [("example.lem", s)]
private def good := some (true, true, true)
private def bad := some (false, false, false)

private def first := "val first [`head`] : forall 'a ''w. ''w >= 1 => vector 'a ''w -> 'a
let first v = v.[0] "
private def rep := first ++ "declare coq target_rep function head v = "

#guard one (rep ++ "v.[0]") == good
#guard one (rep ++ "v.[1]") == bad
#guard one (rep ++ "v") == bad
#guard one (first ++ "let inline {ocaml} first v = v.[0]") == good
#guard results [("use.lem", "import Base declare coq target_rep function Base.head v = v.[0]"),
  ("base.lem", first)] == good

private def mixed := "class (C 'a) val ok : 'a -> bool end
val test : forall 'a ''w. C 'a; ''w >= 1 => vector 'a ''w -> bool
let test v = ok v.[0] "

#guard one (mixed ++ "let inline {ocaml} test v = ok v.[0]") == good
#guard one (mixed ++ "declare coq target_rep function test v = ok v.[0]") == bad
#guard one (mixed ++ "declare coq target_rep function test v = true") == good

private def record := "type row = <| flag : bool; other : bool |> "
private def field := record ++ "declare coq target_rep field flag r = "

#guard one (field ++ "r.flag") == good
#guard one (field ++ "r.other") == good
#guard one (field ++ "r") == bad
#guard one (field ++ "r.flag declare coq target_rep field flag r = true") == bad
#guard one (record ++ "declare coq target_rep function flag r = true") == bad
#guard one (record ++ "let flag = true declare coq target_rep field flag r = flag") == good
#guard one "let flag = true declare coq target_rep field flag = false" == bad
#guard results [("use.lem", "import Base declare coq target_rep field Base.flag r = true"),
  ("base.lem", record)] == good

run_elab do
  for name in [``InlinePair.ordinary, ``Replacement.Paired.ordinary, ``Family.Pair.factories,
      ``Family.Body.eval_inline, ``Family.Body.eval_specialize, ``Family.Body.eval_rep, ``Replacement.Field.Body.project_iff,
      ``Replacement.Field.Pair.factories, ``checkTemplates, ``Spine.Strict.excludedInline,
      ``Spine.Strict.excludedReplacement] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Directives.Inactive.Tests
