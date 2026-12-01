module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer

/-- The preflight wire size is exact for a well-formed source. -/
theorem piece_size (input : Input)
    (source : match input with | .literal bytes | .stored bytes => bytes.wf = true | _ => True) :
    (Internal.piece input).len = Internal.wireSize input :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Writer.piece_size input source

/-- Every successful emission passed preflight and expands to the declared
prefix routes and logical bytes in the supplied buffer order. -/
theorem emit_sound {limits : Limits} {inputs : List Input} {body : Body}
    (success : emit limits inputs = .ok body) : Readback limits inputs body :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Writer.emit_sound success

/-- Each descriptor starts at the preceding piece's padded end. -/
theorem Readback.packed {limits : Limits} {inputs : List Input} {body : Body}
    (success : Readback limits inputs body) :
    Arrow.Writer.PackedWire body.bytes.toList 0 (inputs.map Internal.piece) body.descriptors :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Writer.packed success

/-- At each input ordinal, the physical descriptor selects the exact encoded
piece, and the public expander returns the exact logical buffer at that ordinal. -/
theorem Readback.buffer_at {limits : Limits} {inputs : List Input} {body : Body}
    (success : Readback limits inputs body) {ordinal : Nat} {input : Input}
    (selected : inputs[ordinal]? = some input) :
    ∃ (descriptor : Buffer) (buffers : List Expanded) (expanded : Expanded),
      body.descriptors[ordinal]? = some descriptor ∧
      readBody limits.body body.bytes.len body.bytes body.descriptors = .ok buffers ∧
      buffers[ordinal]? = some expanded ∧ expanded.plan.wire = descriptor ∧
      descriptor.length = (Internal.piece input).len ∧
      (body.bytes.slice descriptor.offset descriptor.length).toList = (Internal.piece input).toList ∧
      expanded.plan.lengthPrefix = input.prefix ∧ expanded.bytes.toList = input.logicalBytes ∧
      BufferWire limits.body body.bytes expanded :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Writer.buffer_at success selected

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer
