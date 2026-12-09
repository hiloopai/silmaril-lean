module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Readback
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Unique
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Complete

public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame

theorem Internal.prepare_sound {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {plans : List Plan} (success : Internal.prepare limits declared body wires = .ok plans) :
    PreparedWire limits declared body wires plans :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.prepare_sound success

/-- Successful expansion preserves the ordered physical layout, accounts for
the byte budgets, and relates every logical output to its original wire. -/
theorem readBody_sound {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {buffers : List Expanded} (success : readBody limits declared body wires = .ok buffers) :
    BodyWire limits declared body wires buffers :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.readBody_sound success

/-- Select the original physical descriptor and the exact validated logical
output by the same ordinal. The physical view includes the length word. -/
theorem BodyWire.buffer_at {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {buffers : List Expanded} (checked : BodyWire limits declared body wires buffers)
    {index : Nat} {wire : Buffer} (selected : wires[index]? = some wire) :
    ∃ buffer, buffers[index]? = some buffer ∧ buffer.plan.wire = wire ∧
      BufferWire limits body buffer ∧
      let physical := body.slice wire.offset wire.length
      physical.len = wire.length ∧ physical.toList = (body.toList.drop wire.offset).take wire.length :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.buffer_at checked selected

/-- For one descriptor, the body bytes determine an expanded buffer's plan
(empty, `-1` passthrough, or the announced decompressed size) and its logical
bytes. The bodies may be different well-formed ropes with the same contents.
A compressed buffer's output is fixed by `Compression.Lz4Frame.decode_eq_ok_iff`
under the frame bounds `frameBounds limits wire size`, built from the limits
and the announced size. -/
theorem BufferWire.unique {limits : Limits} {body body' : KBytes} (hb : body.wf = true)
    (hb' : body'.wf = true) (same : body ≈ body') {buffer buffer' : Expanded}
    (wire : BufferWire limits body buffer) (wire' : BufferWire limits body' buffer')
    (descriptor : buffer.plan.wire = buffer'.plan.wire) :
    buffer.plan = buffer'.plan ∧ buffer.bytes ≈ buffer'.bytes :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Unique.bufferWire_unique hb hb' same wire wire'
    descriptor

/-- For fixed limits, declared body length and descriptors, two bodies with
the same bytes have expanded buffers with the same plans and logical bytes, in
order. -/
theorem BodyWire.unique {limits : Limits} {declared : Nat} {body body' : KBytes}
    {wires : List Buffer} {buffers buffers' : List Expanded}
    (wire : BodyWire limits declared body wires buffers)
    (wire' : BodyWire limits declared body' wires buffers') (same : body ≈ body') :
    SameExpanded buffers buffers' :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Unique.bodyWire_unique wire wire' same

/-- Completeness of the body reader. Every body of the relation is read
successfully, provided its rope passes the reader's representation guard
`Internal.compactSource 32` (bounded leaves and depth). The relation does not
mention that guard: it is a canonicality assumption about the `KBytes` tree,
not about the bytes. The reader's buffers have the same plans and logical
bytes as the witness's, in well-formed ropes. -/
theorem readBody_complete {limits : Limits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List Expanded}
    (wire : BodyWire limits declared body wires buffers)
    (compact : BodyCompression.Internal.compactSource 32 body = true) :
    ∃ out, readBody limits declared body wires = .ok out ∧
      out.map (·.plan) = buffers.map (·.plan) ∧
      out.map (·.bytes.toList) = buffers.map (·.bytes.toList) ∧
      ∀ buffer ∈ out, buffer.bytes.wf = true :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Complete.readBody_complete wire compact

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame
