module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows.Defs
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Rows.Wire

@[expose] public section

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows

theorem decode_wire {limits : Batch.Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    {frame : Batch.Frame limits schema input offset} {checked : Checked schema}
    (read : decode frame = .ok checked) : ObservationWire frame checked.observed :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Rows.decode_wire read

/-- The Binary leaf uses only the reached, present slice from the checked
physical observation. An empty slice yields a present empty logical value. -/
theorem binary_leaf {values : List (Option KBytes)} {slot : Nat} {value : Value}
    (read : readLeaf (index (.binary values)) true slot = .ok value) :
    ∃ bytes, values[slot]? = some (some bytes) ∧ value = .binary bytes.toList :=
  Proofs.Formats.Arrow.RecursiveSchema.Binary.Rows.binary_leaf read

end Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows
