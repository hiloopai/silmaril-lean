module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Standard.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # Inductive checker results with equal carriers and different tuple boundaries -/

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.GroupingTests

open Elaboration
open scoped Shallow

private def flat := lem_files% ["a.lem" => "
indreln [P : bool -> bool -> bool -> bool witness type W; check chk;]
c : forall. true ==> P true false true"]
private def nested := lem_files% ["a.lem" => "
indreln [P : bool -> (bool * bool) -> bool witness type W; check chk;]
c : forall. true ==> P true (false, true)"]

private def scope : Scope := {path := ["A"], visible := .mk [] [] []}
private def sig : Core.Scheme := ⟨0, .arr (named ["A"] "W") (maybeTy (.prod .bool (.prod .bool .bool)))⟩

private def exported (fs : List Surface.File) : Option (Core.Ty 0) := do
  let d ← (← fs.head?).decls.head?
  let .relations _ rs rules := d.val | none
  let ns := (scope.install (publication scope rs rules) d.val).exports
  return (← ns.schemeKey ["A", "chk"] sig).val

example : exported flat.val = some (.arr (named ["A"] "W") (maybeTy (TupleShape.tuple [.bool, .bool, .bool]))) := by
  lem_rfl
example : exported nested.val = some sig.body := by lem_rfl

private def client (t : Surface.Target) (fs : List Surface.File) (pattern : String) : Check (List Bool) := do
  let extra ← parseSources [
    ("maybe.lem", "type maybe 'a = Nothing | Just of 'a"),
    ("use.lem", "open import A open import Maybe
      val result : W -> bool
      let result w = match chk w with Just " ++ pattern ++ " -> true | _ -> false end
      assert hit : result c_witness")]
  (Standard.linkFiles t (fs ++ extra)).map fun d => d.2.claims.map Claim.run

private def three := "(true,false,true)"
private def two := "(true,(false,true))"

private def rejects (t : Surface.Target) (fs : List Surface.File) (pattern : String) : Bool :=
  match client t fs pattern with
  | .error e => e.message == "conflicting tuple grouping on pattern input"
  | .ok _ => false

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (client t flat.val three).toOption == some [true] &&
  (client t nested.val two).toOption == some [true] &&
  rejects t flat.val two && rejects t nested.val three

-- This client only takes witnesses as inputs, as permitted by pinned Lem.
private def probe := lem_files% [
  "maybe.lem" => "type maybe 'a = Nothing | Just of 'a",
  "use.lem" => "open import A open import Maybe
    val result : W -> bool
    let result w = match chk w with Just (true,false,true) -> true | _ -> false end"]

set_option maxRecDepth 16384
private theorem accepts (t : Surface.Target) (h : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t (flat.val ++ probe.val)).toOption.isSome = true := by
  rcases h with rfl | rfl <;> lem_rfl

private theorem conflicts (t : Surface.Target) (h : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t (nested.val ++ probe.val)).toOption.isSome = false := by
  rcases h with rfl | rfl <;> lem_rfl

run_elab do
  for name in [``publication_checkerKey, ``installed_slot, ``accepts, ``conflicts] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Adapter.GroupingTests
