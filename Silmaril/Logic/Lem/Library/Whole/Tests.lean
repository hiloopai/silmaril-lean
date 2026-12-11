module

import all Silmaril.Logic.Lem.Library.Whole.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import all Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
meta import Lean.Util.CollectAxioms

/-! # Mixed jobs under the two policies used for original library batches -/

namespace Silmaril.Logic.Lem.Library.Whole.Tests
open Elaboration Reconstruction.Whole.Supplement
open CrossTarget.Scheduled (SpecPolicy)
open Indreln.Source.Comparison (Setup)
open scoped Shallow

private def raw := lem_files% [
  "bool.lem" => "val not : bool -> bool let not x = match x with true -> false | false -> true end",
  "num.lem" => "val natDiv : nat -> nat -> nat",
  "maybe.lem" => "type maybe 'a = Nothing | Just of 'a",
  "function_extra.lem" => "open import Maybe val THE : forall 'a. ('a -> bool) -> maybe 'a",
  "client.lem" => "open import Bool Num let half x y = natDiv x y assert negative : not true"]

noncomputable section
set_option maxRecDepth 65536

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private def prepared (isa : Bool) :=
  (Shallow.success (Standard.prepare (target isa) raw.val (profile := Standard.mathematical (target isa))) (by cases isa <;> decide +kernel)).val

attribute [local irreducible] prepared

private def setup : (isa : Bool) → Setup (target isa)
  | false => .overOrdered (prepared false) (fun _ _ _ => [])
      (Lists.Unfoldr.adapter .hol (prepared false).groups (fun _ _ _ _ => [])) rfl
  | true => .combined (prepared true)
      (Lists.Unfoldr.adapter .isabelle (prepared true).groups (fun _ _ _ _ => [])) rfl

private def linked (isa : Bool) :=
  raw.link (setup isa).rules (setup isa).prepared.types (setup isa).hooks (by cases isa <;> lem_rfl)

private theorem allocations (isa : Bool) :
    PreservesAllocations (setup isa).prepared.rules (setup isa).rules := by
  cases isa
  · exact (ordered _ _).trans (unfoldr _)
  · exact unfoldr _

private theorem specs (isa : Bool) : SpecPolicy (setup isa).prepared (setup isa).rules := by
  cases isa
  · exact SpecPolicy.unfoldr (SpecPolicy.ordered _ _) rfl
  · exact SpecPolicy.unfoldr (SpecPolicy.standard _) rfl

private def read (isa : Bool) :=
  reader (setup isa) (allocations isa) (preservesDescription (specs isa))

private def rows (isa : Bool) :=
  (read isa).report (linked isa).development rfl rfl

private theorem covered (isa : Bool) : (rows isa).all (·.accepted) := by cases isa <;> lem_rfl

private def checked (isa : Bool) :=
  (read isa).certificate (linked isa).development rfl rfl
    (((read isa).report_all _ rfl rfl).symm.trans (covered isa))

-- The same history contains four installations, an ordinary
-- definition and a false claim. The report justifies an entire tree.
example (isa : Bool) : (rows isa).length = 6 ∧ (linked isa).development.claims.map (·.run) = [false] := by
  cases isa <;> constructor <;> lem_rfl

example (isa : Bool) : (checked isa).tree.Matches
    (Reconstruction.Expression.Read.Combined.Guarded.alignment (setup isa).prepared
      (bundle (setup isa) (allocations isa) (preservesDescription (specs isa))).law) :=
  (checked isa).matches

run_elab do
  for ax in ← Lean.collectAxioms ``checked do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end
end Silmaril.Logic.Lem.Library.Whole.Tests
