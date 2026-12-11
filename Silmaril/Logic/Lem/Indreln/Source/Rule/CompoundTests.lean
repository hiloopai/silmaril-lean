module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
import Silmaril.Logic.Lem.Standard.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # Compound rule expressions in both Standard prover selections -/

namespace Silmaril.Logic.Lem.Indreln.Source.CompoundTests
open Elaboration
open scoped Shallow

-- The initializer sees the outer x. The nested x is
-- bound to true only in the body of the let.
private def file := lem_files% ["compound.lem" => "
indreln [P : bool -> bool]
  step : forall x.
    (let y = x in let x = true in if x then y else false) ==> P x
assert yes : P true
assert no : P false
"]

private theorem answer (t : Surface.Target) (h : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t file.val).toOption.map (fun d => d.2.claims.map Claim.run) =
      some [true, false] := by
  rcases h with rfl | rfl <;> lem_rfl

-- The second quantified input has no annotation and is absent from
-- the conclusion. Its only type constraint comes from a record field.
private def projected := lem_files% ["input.lem" => "
type st = <| test : bool -> bool |>
indreln [P : st -> bool] step : forall s i. s.test i ==> P s
"]

private theorem inferred (t : Surface.Target) (h : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t projected.val (some Standard.fullPredicates)).toOption.isSome = true := by
  rcases h with rfl | rfl <;> lem_rfl

private def check (t : Surface.Target) (guardText : String) : Check (List Bool) :=
  (Standard.linkSources t [("guard.lem", "
    type st = <| flag : bool; tag : bool |>
    val hit : set bool -> bool let hit s = exists (a IN s). a
    indreln [P : bool -> bool] step : forall x. " ++ guardText ++ " ==> P x
    assert yes : P true
    assert no : P false")]).map fun d => d.development.claims.map Claim.run

private def recordGuard := "(let s = <| flag = x; tag = false |> in s.flag)"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (check t recordGuard).toOption == some [true, false] &&
    (check t (recordGuard.replace "s.flag" "s.tag")).toOption == some [false, false]

private def setGuard := "hit { y | forall (y IN {x}) | match y with true -> true | _ -> false end }"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (check t setGuard).toOption == some [true, false] &&
    (check t (setGuard.replace "IN {x}" "IN {false}")).toOption == some [false, false]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ["(let ignored = P x in true)", "(if true then x else P x)",
   "(let s = <| flag = x; tag = P x |> in s.flag)",
   "(match x with true -> true | _ -> P x end)",
   "hit { P y | forall (y IN {x}) | true }", "hit { y | forall (y IN {P x}) | true }",
   "hit { y | forall (y IN {x}) | P y }"].all fun text =>
    match check t text with
    | .error e => e.message.contains "forbidden relation"
    | .ok _ => false

run_elab do
  for name in [``answer, ``inferred, ``Ordinary.excludes] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Indreln.Source.CompoundTests
