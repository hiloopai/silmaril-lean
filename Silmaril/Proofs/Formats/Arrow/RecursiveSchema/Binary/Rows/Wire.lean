module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Projector.Thms

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Rows

open Silmaril.Formats.Arrow.RecursiveSchema.Binary (Schema)
open Silmaril.Formats.Arrow.RecursiveSchema.Binary
open Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows
open Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows (projectWith projectWith_wire)

theorem decode_wire {limits : Batch.Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    {frame : Batch.Frame limits schema input offset} {checked : Checked schema}
    (read : decode frame = .ok checked) : ObservationWire frame checked.observed := by
  unfold decode at read
  cases original : Batch.decode frame with
  | error cause => simp [original, bind, Except.bind, Except.mapError] at read
  | ok physical =>
    cases projected : projectWith index projector limits.schema.depth physical with
    | error cause => simp [original, projected, bind, Except.bind, Except.mapError] at read
    | ok observed =>
      cases typing : checkRows limits.schema.depth schema.fields 0 observed.rows with
      | error cause => simp [original, projected, typing, bind, Except.bind, Except.mapError] at read
      | ok proof =>
        simp [original, projected, typing, bind, Except.bind, Except.mapError, pure, Except.pure] at read
        subst checked
        have wire := Batch.decode_wire original
        have rows := projectWith_wire projected
        exact ⟨⟨physical, wire, rows⟩, rows.rowCount.trans wire.rowCount,
          by simpa [rows.rowCount] using rows.positions.length_eq.symm, proof.down⟩

theorem binary_leaf {values : List (Option KBytes)} {slot : Nat} {value : Value}
    (read : readLeaf (index (.binary values)) true slot = .ok value) :
    ∃ bytes, values[slot]? = some (some bytes) ∧ value = .binary bytes.toList := by
  cases atSlot : values[slot]? with
  | none => simp [readLeaf, index, atSlot, throw] at read
  | some cell =>
    cases cell with
    | none => simp [readLeaf, index, atSlot, throw] at read
    | some bytes =>
      simp [readLeaf, index, atSlot, pure, Except.pure] at read
      exact ⟨bytes, rfl, read.symm⟩

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Rows
