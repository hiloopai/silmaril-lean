module

import all Silmaril.Logic.Lem.Library.Whole.Supplied
import all Silmaril.Logic.Lem.Recursion.Unfold.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import all Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
meta import Lean.Util.CollectAxioms

/-! # Both opt-in readers on the same original recursive and ordered specifications -/

namespace Silmaril.Logic.Lem.Library.Whole.Supplied.Tests
open Indreln.Source.Comparison (Setup)
open scoped Shallow
noncomputable section
set_option maxRecDepth 65536

private def files := Recursion.Unfold.inputs.append (lem_files% [
  "set_extra.lem" => "val toOrderedListBy : forall 'a. ('a -> 'a -> bool) -> set 'a -> list 'a",
  "client.lem" => "open import List_extra Set_extra assert negative : false"])

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private def prepared (isa : Bool) :=
  (Shallow.success (Standard.prepare (target isa) files.val (profile := Standard.mathematical (target isa)))
    (by cases isa <;> decide +kernel)).val

attribute [local irreducible] prepared

variable (arb : Collections.Ordered.Arbitrary) (outside : Lists.Unfoldr.Outside)

private def setup : (isa : Bool) → Setup (target isa)
  | false => .overOrdered (prepared false) arb (Lists.Unfoldr.adapter .hol (prepared false).groups outside) rfl
  | true => .combined (prepared true) (Lists.Unfoldr.adapter .isabelle (prepared true).groups outside) rfl

private def policy : (isa : Bool) → Supplied (setup arb outside isa).prepared (setup arb outside isa).rules
  | false => .overOrdered (prepared false) arb
  | true => .unfoldr (prepared true)

private def linked (isa : Bool) :=
  let c := setup arb outside isa
  files.link c.rules c.prepared.types c.hooks (by cases isa <;> lem_rfl)

private def read (isa : Bool) := Supplied.reader (setup arb outside isa) (policy arb outside isa)

private theorem covered (isa : Bool) :
    ((read arb outside isa).report (linked arb outside isa).development rfl rfl).all (·.accepted) := by
  cases isa <;> lem_rfl

private def checked (isa : Bool) :=
  let R := read arb outside isa
  R.certificate (linked arb outside isa).development rfl rfl
    ((R.report_all _ rfl rfl).symm.trans (covered arb outside isa))

-- The checker neither evaluates these arbitrary operations nor proves the claim.
example (isa : Bool) : (linked arb outside isa).development.claims.map (·.run) = [false] := by
  cases isa <;> lem_rfl

private def added (isa : Bool) :=
  let b := (linked arb outside isa).development
  let a := policy arb outside isa
  (CrossTarget.Scheduled.sites b.files).filterMap fun z =>
    let hr := z.through.rules_eq.symm.trans b.files.extension.rules_eq
    let hd := z.through.types_eq.symm.trans b.files.extension.types_eq
    (a.extra.install hr hd z.install).map fun _ => z.scope.path

example : added arb outside false = [["List_extra"], ["Set_extra"]] := by lem_rfl
example : added arb outside true = [["List_extra"]] := by lem_rfl

run_elab do
  for n in [``checked, ``Supplied.install_iff] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end
end Silmaril.Logic.Lem.Library.Whole.Supplied.Tests
