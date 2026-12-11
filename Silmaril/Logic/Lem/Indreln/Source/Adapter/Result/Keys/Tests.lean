module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Standard.Thms
meta import Lean.Util.CollectAxioms

/-! # Imported relation functions with interleaved inputs and grouped output fields -/

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.ModeTests
open scoped Shallow
set_option maxRecDepth 16384

private def flat := lem_files% ["a.lem" => "indreln [P : bool -> bool -> bool -> bool -> bool -> bool;
  rows : output -> input -> output -> input -> output -> list]
seed : forall x y. x ==> P y x true y false"]

private def nested := lem_files% ["a.lem" => "indreln [P : bool -> bool -> (bool * bool) -> bool -> bool;
  rows : output -> input -> output -> input -> list]
seed : forall x y. x ==> P y x (true, false) y"]

private def triple := lem_files% ["v.lem" => "import A
let saved = A.rows true false
val seen : bool -> bool -> bool
let seen x y = match A.rows x y with [(false,true,false)] -> true | _ -> false end
assert yes : seen true false
assert off : seen false true"]

private def pair := lem_files% ["v.lem" => "import A
let saved = A.rows true false
val seen : bool -> bool -> bool
let seen x y = match A.rows x y with [(false,(true,false))] -> true | _ -> false end
assert yes : seen true false
assert off : seen false true"]

private def witnessed := lem_files% ["a.lem" => "indreln [P : bool -> bool -> bool -> bool witness type W; check chk;
  certs : input -> output -> output -> list W]
seed : forall x. x ==> P x true false",
  "v.lem" => "import A
let saved = A.certs true
val seen : bool -> bool
let seen x = match A.certs x with [(true,false,w)] -> true | _ -> false end
assert yes : seen true
assert off : seen false"]

private def scope : Elaboration.Scope := {path := ["A"], visible := .mk [] [] []}

-- The same lowered carrier must yield two different keys.
private def carrier : Core.Ty 0 := .arr .bool (.arr .bool (.list (.prod .bool (.prod .bool .bool))))

private def exported (fs : List Surface.File) : Option (Core.Ty 0) := do
  let d ← (← fs.head?).decls.head?
  let .relations _ rs rules := d.val | none
  let ns := (scope.install (publication scope rs rules) d.val).exports
  return (← ns.schemeKey ["A", "rows"] ⟨0, carrier⟩).val

private theorem boundaries : exported flat.val =
    some (.arr .bool (.arr .bool (.list (TupleShape.tuple [.bool, .bool, .bool])))) ∧
    exported nested.val = some carrier := by constructor <;> lem_rfl

private def run (t : Surface.Target) (fs : List Surface.File) :=
  (Standard.linkFiles t fs).map fun b => b.2.claims.map Elaboration.Claim.run

private theorem flat_result (t) (h : t = .hol ∨ t = .isabelle) :
    run t (flat.val ++ triple.val) = .ok [true, false] := by
  rcases h with rfl | rfl <;> lem_rfl

private theorem nested_result (t) (h : t = .hol ∨ t = .isabelle) :
    run t (nested.val ++ pair.val) = .ok [true, false] := by
  rcases h with rfl | rfl <;> lem_rfl

private theorem withWitness (t) (h : t = .hol ∨ t = .isabelle) :
    run t witnessed.val = .ok [true, false] := by
  rcases h with rfl | rfl <;> lem_rfl

private def diagnostic (t : Surface.Target) (fs : List Surface.File) :=
  match run t fs with
  | .ok _ => none
  | .error d => some d.message

private theorem conflicts (t) (h : t = .hol ∨ t = .isabelle) :
    diagnostic t (flat.val ++ pair.val) = some "conflicting tuple grouping on pattern input" ∧
    diagnostic t (nested.val ++ triple.val) = some "conflicting tuple grouping on pattern input" := by
  rcases h with rfl | rfl <;> constructor <;> lem_rfl

run_elab do
  for n in [``modeShape_lower, ``modeShape_item, ``publication_schemeKey,
      ``boundaries, ``flat_result, ``nested_result, ``withWitness, ``conflicts] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Adapter.ModeTests
