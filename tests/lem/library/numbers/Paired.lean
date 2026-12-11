module

import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Thms
meta import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Thms

open Silmaril.Logic.Lem Standard.VerifiedTargets.Emitted Library.Numbers.Emitted

private def link (t : Surface.Target) (files : Elaboration.Sources) :=
  Standard.linkSources t files (some Tests.Numbers.predicates) (some (Tests.Numbers.reals t))

private theorem link_eq (t : Surface.Target) (files : Elaboration.Sources) :
    link t files = Standard.linkSources t files (some Standard.fullPredicates) (some (Standard.fullReals t)) := by
  rw [link, Tests.Numbers.predicates_eq, Tests.Numbers.reals_eq]

private def row (rows : List Fields) (c : Claim) (kind : String) : IO Fields := do
  let [xs] := rows.filter fun xs => xs[3]? == some c.label && xs[1]? == some kind
    | throw (IO.userError s!"missing or ambiguous {c.label} {kind}")
  return xs

private def verify {t ss} (d : Standard.Linked t ss) (rows : List Fields) : IO Unit := do
  for c in [Claim.negative, .reduced] do
    let xs ← row rows c "claim"
    match t, d with
    | .hol, h =>
      let raw ← row rows c "open"
      unless (openPair? h c xs raw).isSome do throw (IO.userError s!"failed HOL4 comparison at {c.label}")
      let swapped := raw.map fun s => if s == "2" then "1" else if s == "1" then "2" else s
      unless (openPair? h c xs swapped).isNone do throw (IO.userError "accepted reversed projection binders")
    | .isabelle, i =>
      unless (paired? i c xs).isSome do throw (IO.userError s!"failed Isabelle comparison at {c.label}")
    | _, _ => throw (IO.userError "unsupported target")
    let other := if c == .negative then Claim.reduced else Claim.negative
    let lookalike := (← row rows other "claim").set 3 c.label
    unless (paired? d c lookalike).isNone do throw (IO.userError "accepted another true conclusion")
    IO.println s!"{reprStr t} verified source and native {c.label}"

private def discrete {t ss} (d : Standard.Linked t ss) (rows : List Fields) : IO Unit := do
  let mut eqs := 0
  let mut ords := 0
  for xs in rows do
    let some label := xs[3]? | throw (IO.userError "missing name")
    if label.startsWith "real_test" ||
        ["integer_test29","rational_test28","rational_test29"].contains label then continue
    let owner := if label.startsWith "integerOfString_" then "Num_extra" else "Num"
    let some c := Arithmetic.observe? d [owner, label] xs
      | throw (IO.userError s!"failed numerical comparison at {owner}.{label}")
    let result : Bool := Arithmetic.eval c.term
    unless result do throw (IO.userError s!"matched a false assertion at {label}")
    match c.matched with
    | .inl _ => eqs := eqs + 1
    | .inr _ => ords := ords + 1
  unless (eqs, ords) == (153, 40) do throw (IO.userError "incomplete numerical readback")
  -- These substitutions preserve truth. The second even preserves the operands.
  for (label,other) in [("nat_test1","nat_test2"),("nat_test9","nat_test10"),
      ("rational_test7","rational_test8"),("integerOfString_test_1","integerOfString_test_2")] do
    let [xs] := rows.filter (fun xs => xs[3]? == some other) | throw (IO.userError s!"missing {other}")
    let owner := if label.startsWith "integerOfString_" then "Num_extra" else "Num"
    unless (Arithmetic.observe? d [owner, label] (xs.set 3 label)).isNone do
      throw (IO.userError s!"accepted {other} at {label}")
  IO.println s!"{reprStr t} matched {eqs} equalities and {ords} order claims"

private def reals {t ss} (d : Standard.Linked t ss) (rows : List Fields) : IO Unit := do
  let some p := Reals.power? d | throw (IO.userError "unverified realPowInteger")
  let ops := p.pos.site.program p.checked
  if (Reals.method? d ops.mul p.div.term).isSome || (Reals.method? d ops.div p.mul.term).isSome then
    throw (IO.userError "accepted swapped power operations")
  let bs := p.inputs
  unless bs.primitives.length == 13 do throw (IO.userError "missing real primitive")
  let mut checked := 0
  for xs in rows do
    let some label := xs[3]? | throw (IO.userError "missing name")
    unless label.startsWith "real_test" || label == "integer_test29" do continue
    let some c := Reals.observe? d bs ["Num",label] xs
      | throw (IO.userError s!"failed real comparison at {label}")
    unless c.predicate.run do throw (IO.userError s!"matched a false real assertion at {label}")
    checked := checked + 1
  unless checked == 38 do throw (IO.userError "incomplete real observations")
  for (label,other) in [("real_test5a","real_test5b"),("real_test7","real_test8"),("real_test28","real_test29")] do
    let [xs] := rows.filter (fun xs => xs[3]? == some other) | throw (IO.userError s!"missing {other}")
    unless (Reals.observe? d bs ["Num",label] (xs.set 3 label)).isNone do
      throw (IO.userError s!"accepted {other} at {label}")
  IO.println s!"{reprStr t} matched {checked} claims involving mathematical reals"

/-- A separate three-file regression. The original batch is never edited. -/
private def refutable (t : Surface.Target) (files : Elaboration.Sources) : IO Unit := do
  let src := "declare {isabelle;hol} rename module = lem_num
open import Bool Basic_classes
class inline (Numeral 'a)
  val fromNumeral : numeral -> 'a
end
val natFromNumeral : numeral -> nat
instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end
instance (Eq nat)
  let (=) = unsafe_structural_equality
  let (<>) x y = not (unsafe_structural_equality x y)
end
assert wrong : ((0 : nat) = 1)"
  let .ok d := link t (files.take 2 ++ [("num.lem",src)]) | throw (IO.userError "failed to link refutable claim")
  let isa := t == .isabelle
  let hd := if isa then ["isabelle","claim","Lem_numAuxiliary"] else ["hol","claim","lem_numAuxiliary"]
  let eqName := if isa then ["HOL","eq"] else ["min","="]
  let zero := if isa then ["const","Groups","zero_class.zero","nat"] else ["const","num","0","nat"]
  let one := if isa then ["const","Groups","one_class.one","nat"] else ["app","const","num","SUC","arr","nat","nat"] ++ zero
  let row := hd ++ ["wrong","bool","app","app","const"] ++ eqName ++ ["arr","nat","arr","nat","bool"]
  let key := ["Num","wrong"]
  let some c := Arithmetic.observe? d key (row ++ zero ++ one) | throw (IO.userError "rejected false claim")
  let result : Bool := Arithmetic.eval c.term
  if result || (Arithmetic.observe? d key (row ++ one ++ zero)).isSome then
    throw (IO.userError "incorrect order or value of false claim")

public def main (args : List String) : IO Unit := do
  let [dir, target, path] := args | throw (IO.userError "expected library directory, hol or isa, readback")
  let t ← match target with
    | "hol" => pure Surface.Target.hol
    | "isa" => pure .isabelle
    | _ => throw (IO.userError "unsupported target")
  let names := ["bool", "basic_classes", "function", "maybe", "num", "tuple", "list", "string", "assert_extra", "num_extra"]
  let files ← names.mapM fun n => do
    let name := n ++ ".lem"
    return (name, ← IO.FS.readFile (System.FilePath.mk dir / name))
  let rows := (← IO.FS.lines path).toList.map (·.splitOn " ")
  refutable t files
  match link t files with
  | .error e => throw (IO.userError (reprStr e))
  | .ok d => verify d rows; discrete d rows; reals d rows
