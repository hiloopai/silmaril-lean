module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Defs
import Silmaril.Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Readback

public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer

theorem emit_fileWire {limits : Limits} {input : Input} {wire : Bytes}
    (written : emit limits input = .ok wire) : FileWire limits input wire :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer.emit_fileWire written

/-- The public modern reader recovers the original annotation and ordered
optional ticks, and its checked page witnesses refer to the emitted file. -/
theorem emit_readback {limits : Limits} {input : Input} {wire : Bytes}
    (written : emit limits input = .ok wire) :
    ∃ (plan : Internal.Plan) (bound : Leaf.Bound) (group : Delta.CheckedGroup),
      Leaf.openLeaf limits.snapshot wire 1 = .ok bound ∧
      Delta.checkGroup limits.leaf bound 0 = .ok group ∧
      Internal.Matches limits input wire plan bound group ∧
      Delta.readGroup limits.packed limits.leaf bound 0 =
        .ok (input.slots.map (Option.map bound.binding.descriptor.decode)) ∧
      Delta.PageWire limits.packed limits.leaf.page bound 0 plan.frame input.slots :=
  Proofs.Formats.Parquet.Timestamp.Leaf.Delta.Writer.readback (emit_fileWire written)

end Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer
