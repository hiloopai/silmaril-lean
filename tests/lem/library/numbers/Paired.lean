module

import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Power
meta import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Power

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

private def batch {t ss} (d : Standard.Linked t ss) (rows : List Fields) (full : Bool) : IO Unit := do
  let some p := Reals.power? d | throw (IO.userError "unverified realPowInteger")
  let ops := p.pos.site.program p.checked
  if (Reals.method? d ops.mul p.div.term).isSome || (Reals.method? d ops.div p.mul.term).isSome then
    throw (IO.userError "accepted swapped power operations")
  unless (Joint.compositions? d).isSome do throw (IO.userError "unverified realFromFrac or integerSqrt")
  let some q := Joint.rationalPower? d | throw (IO.userError "unverified rationalPowInteger")
  let rat := q.pos.site.program q.checked
  if (Joint.ratCheck? d rat.mul q.div.term).isSome || (Joint.ratCheck? d rat.div q.mul.term).isSome then
    throw (IO.userError "accepted swapped rational power operations")
  let bs := p.inputs
  unless bs.primitives.length == 13 do throw (IO.userError "missing real primitive")
  let which := if full then Batch.numerical else Batch.selected
  match Batch.check d bs rows which with
  | .error msg => throw (IO.userError msg)
  | .ok result =>
    let counts := [Batch.Kind.equality, .order, .real, .projected, .raw].map (result.val.count ·)
    let openReads := if t == .hol then 2 else 0
    let expected := if full then [271, 58, 38, 2, openReads] else [153, 40, 38, 2, openReads]
    unless counts == expected do throw (IO.userError s!"unexpected counts {counts}")
    if full then
      let closed := (result.val.zip rows).filterMap fun (kind,xs) => match kind with
        | .raw => none
        | .projected => some (Joint.Row.mk .projection xs)
        | .real => some ⟨.real,xs⟩
        | .equality | .order => some ⟨.discrete,xs⟩
      unless Joint.check d bs closed do throw (IO.userError "failed ordered joint comparison")
    let scope := if full then "369 numerical" else "233 nonword"
    IO.println s!"{reprStr t} paired all {scope} claims in order with {openReads} additional open reads"
  let first :: second :: tail := rows | throw (IO.userError "missing numerical rows")
  for bad in [second :: first :: tail, first :: first :: tail, first :: tail] do
    if (Batch.check d bs bad which).isOk then throw (IO.userError "accepted incorrect numerical rows")
  -- These substitutions preserve truth. The second even preserves the operands.
  let words := if full then [("int32_test9","int32_test10"), ("int64_test13a","int64_test13"),
    ("int32_test2","int64_test2"), ("int64_from_int_32_5","int64_from_int_32_2")] else []
  for (label,other) in words ++ [("nat_test1","nat_test2"),("nat_test9","nat_test10"),
      ("rational_test7","rational_test8"),("integerOfString_test_1","integerOfString_test_2")] do
    let [xs] := rows.filter (fun xs => xs[3]? == some other) | throw (IO.userError s!"missing {other}")
    let owner := if label.startsWith "integerOfString_" then "Num_extra" else "Num"
    unless (Arithmetic.observe? d [owner, label] (xs.set 3 label)).isNone do
      throw (IO.userError s!"accepted {other} at {label}")
  for (label,other) in [("real_test5a","real_test5b"),("real_test7","real_test8"),("real_test28","real_test29")] do
    let [xs] := rows.filter (fun xs => xs[3]? == some other) | throw (IO.userError s!"missing {other}")
    unless (Reals.observe? d bs ["Num",label] (xs.set 3 label)).isNone do
      throw (IO.userError s!"accepted {other} at {label}")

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
  let b : Reals.Inputs d := {primitives := []}
  if (Batch.check d b [row ++ zero ++ one]).isOk then throw (IO.userError "batch accepted a false claim")
  unless (Joint.compare? d b key ⟨.discrete,row ++ zero ++ one⟩).isSome do
    throw (IO.userError "joint comparison required assertion truth")
  if result || (Arithmetic.observe? d key (row ++ one ++ zero)).isSome then
    throw (IO.userError "incorrect order or value of false claim")

public def main (args : List String) : IO Unit := do
  let [dir, target, path, selection] := args | throw (IO.userError "expected directory, hol or isa, readback, full or nonword")
  unless ["full","nonword"].contains selection do throw (IO.userError "unknown numerical selection")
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
  | .ok d => verify d rows; batch d rows (selection == "full")
