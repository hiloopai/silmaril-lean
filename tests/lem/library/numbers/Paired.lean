module

import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import Silmaril.Logic.Lem.Library.Numbers.Emitted.Thms
meta import Silmaril.Logic.Lem.Library.Numbers.Emitted.Thms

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
  match link t files with
  | .error e => throw (IO.userError (reprStr e))
  | .ok d => verify d rows
