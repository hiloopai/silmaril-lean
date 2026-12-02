module

public import Silmaril.Formats.Arrow.RowTake.Defs
import Silmaril.Proofs.Formats.Arrow.RowTake.Correctness

public section

namespace Silmaril.Formats.Arrow.RowTake

/-- Dense gathering agrees with optional list lookup in request order,
including its first missing ordinal. -/
theorem select_eq_list {α : Type _} (rows : List α) (ordinals : Array Nat) :
    select rows ordinals = (ordinals.toList.mapM fun ordinal =>
      (rows[ordinal]?).elim (.error (.rowOutOfRange ordinal rows.length)) Except.ok) :=
  Proofs.Formats.Arrow.RowTake.select_eq_list rows ordinals

/-- The global ordinal adds the row count of all preceding batches.
Empty batches contribute zero to that offset. -/
theorem getElem?_flatten_batch {α : Type _} (before : List (List α)) (batch : List α)
    (after : List (List α)) (localIndex : Nat) (within : localIndex < batch.length) :
    (before ++ batch :: after).flatten[before.flatten.length + localIndex]? = batch[localIndex]? :=
  Proofs.Formats.Arrow.RowTake.getElem?_flatten_batch before batch after localIndex within

/-- A successful conversion reads back through EOS with the source schema
and exactly the reference rows, in one output batch. -/
theorem take_readback {limits : Limits} {ordinals : Array Nat} {input wire : KBytes}
    (written : take limits ordinals input = .ok wire) :
    ∃ source rows,
      readRows limits.input input = .ok source ∧
      (ordinals.toList.mapM fun ordinal =>
        (source.batches.flatten[ordinal]?).elim
          (Except.error (Error.rowOutOfRange ordinal source.batches.flatten.length)) Except.ok) = .ok rows ∧
      readRows limits.output wire = .ok ⟨source.fields, [rows]⟩ := by
  obtain ⟨source, rows, decoded, chosen, result⟩ := Proofs.Formats.Arrow.RowTake.take_readback written
  exact ⟨source, rows, decoded, (select_eq_list source.batches.flatten ordinals).symm.trans chosen, result⟩

end Silmaril.Formats.Arrow.RowTake
