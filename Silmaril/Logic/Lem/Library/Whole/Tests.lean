module

import all Silmaril.Logic.Lem.Library.Whole.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import all Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered

/-! # Mixed jobs under the two policies used for original library batches -/

namespace Silmaril.Logic.Lem.Library.Whole.Tests
open Elaboration
open Indreln.Source.Comparison (Setup)
open scoped Shallow

private def raw := lem_files% [
  "bool.lem" => "val not : bool -> bool let not x = match x with true -> false | false -> true end",
  "num.lem" => "val natDiv : nat -> nat -> nat",
  "client.lem" => "open import Bool Num let half x y = natDiv x y assert negative : not true"]

noncomputable section
set_option maxRecDepth 65536

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private def prepared (isa : Bool) :=
  (Shallow.success (Standard.prepare (target isa) raw.val) (by cases isa <;> decide +kernel)).val

private def setup : (isa : Bool) → Setup (target isa)
  | false => .overOrdered (prepared false) (fun _ _ _ => [])
      (Lists.Unfoldr.adapter .hol (prepared false).groups (fun _ _ _ _ => [])) rfl
  | true => .combined (prepared true)
      (Lists.Unfoldr.adapter .isabelle (prepared true).groups (fun _ _ _ _ => [])) rfl

private def linked (isa : Bool) :=
  raw.link (setup isa).rules (setup isa).prepared.types (setup isa).hooks (by cases isa <;> lem_rfl)

private def rows (isa : Bool) :=
  (reader (setup isa)).report (linked isa).development rfl rfl

private theorem covered (isa : Bool) : (rows isa).all (·.accepted) := by cases isa <;> lem_rfl

private def checked (isa : Bool) :=
  (reader (setup isa)).certificate (linked isa).development rfl rfl
    (((reader (setup isa)).report_all _ rfl rfl).symm.trans (covered isa))

-- The same history contains the two installations, an ordinary
-- definition and a false claim. The report justifies an entire tree.
example (isa : Bool) : (rows isa).length = 4 ∧ (linked isa).development.claims.map (·.run) = [false] := by
  cases isa <;> constructor <;> lem_rfl

example (isa : Bool) : (checked isa).tree.Matches
    (Reconstruction.Expression.Read.Combined.Guarded.alignment (setup isa).prepared (bundle (setup isa)).law) := (checked isa).matches

end
end Silmaril.Logic.Lem.Library.Whole.Tests
