import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Writer.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Writer.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer.Thms

open Silmaril.Formats.Arrow.RecursiveSchema

example : True := by
  fail_if_success have _ : IpcKind Binary.Kind := inferInstance
  trivial

#print axioms Binary.Stream.Writer.agrees_exact
#print axioms Binary.Stream.Writer.serializeBatch_wire
#print axioms Binary.Stream.Writer.serialize_wire
#print axioms Binary.Stream.Writer.emit_wire
#print axioms Batch.Writer.binary_offset_at
#print axioms Batch.Writer.binary_window
#print axioms Batch.Writer.binary_octets
#print axioms Batch.Writer.appendBinary_admitted
#print axioms Batch.Writer.encode_wire
#print axioms Writer.serializeFrameWith_extent
#print axioms Stream.Writer.writeRecordsWith_wire
