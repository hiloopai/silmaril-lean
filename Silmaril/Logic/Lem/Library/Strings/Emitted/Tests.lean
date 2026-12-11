module

import Silmaril.Logic.Lem.Library.Strings.Emitted.Thms
meta import Silmaril.Logic.Lem.Library.Strings.Emitted.Thms
import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Defs
meta import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Defs
meta import Lean.Util.CollectAxioms

/-! # The saved comparator, malformed rows and proof dependencies -/

namespace Silmaril.Logic.Lem.Library.Strings.Emitted.Tests

/-- Restore the two conjunction directives from bool.lem lines 41 and 43
at 3802cb0 (NOTICES/Lem/LICENSE). Changing a mismatched-list branch
preserves the entire type and both values on singletons. -/
private def retained (t : Surface.Target) (alter : Bool) : Elaboration.Check Bool :=
  let files := Recursion.Spine.Ordered.Compare.sources.map fun (name,text) =>
    let body := if name == "bool.lem" then text ++ "
declare hol      target_rep function (&&) = infix right_assoc 0 `/\\`
declare isabelle target_rep function (&&) = infix `\\<and>`"
      else if alter then text.replace "([], (_::_)) -> false" "([], (_::_)) -> true"
      else text
    (name,body)
  (Standard.linkSources t files).map fun d => (Lists.Equality.Saved.check? d.development.world).isSome

#guard [Surface.Target.hol,.isabelle].all fun t =>
  (retained t false).toOption == some true && (retained t true).toOption == some false

open Standard.VerifiedTargets.Emitted (bodyFields read)

/-- The repeat count in Isabelle's `makeString_1`. The shared positive
numeral carrier stores the predecessor. Both binary constructors occur. -/
private def repeatCount : Option Nat :=
  let header := ["isabelle", "rhs", "List", "count"]
  let row := header ++ ["nat", "app", "const", "Num", "numeral_class.numeral", "arr", "num", "nat",
    "app", "const", "Num", "num.Bit1", "arr", "num", "num",
    "app", "const", "Num", "num.Bit0", "arr", "num", "num",
    "const", "Num", "num.One", "num"]
  (read (table true) header .nat row).map (eval (a := .nat))

#guard repeatCount == some 5

#guard [false,true].all fun isa =>
  let i := table isa
  let row := ["","","","","bool"] ++ bodyFields i (emptyCase isa).erase
  i.truth? model row == some true && (i.truth? model (row ++ ["true"])).isNone &&
    (i.truth? model (row.map fun x => if x == "char" then "nat" else x)).isNone

run_elab do
  for n in [``Lists.Equality.Saved.Checked.equation, ``Lists.Equality.Saved.Checked.structural,
      ``Source.standard?, ``Source.guarded?, ``Source.method?, ``Compared.value, ``observe?, ``check,
      ``Observation.observed, ``Observation.hol4_iff, ``Observation.isabelle_iff,
      ``Literal.verify?, ``Literal.sentence, ``ordered, ``obligation, ``holds, ``selected_sentence, ``targets] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Quot.sound,``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Library.Strings.Emitted.Tests
