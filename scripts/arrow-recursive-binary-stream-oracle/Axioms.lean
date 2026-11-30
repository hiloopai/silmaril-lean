import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms

open Silmaril.Formats.Arrow.RecursiveSchema

example : True := by
  fail_if_success have _ : IpcKind Binary.Kind := inferInstance
  trivial

#print axioms Binary.Batch.SlotWire.absolute
#print axioms Binary.Rows.decode_wire
#print axioms Binary.Rows.binary_leaf
#print axioms Binary.Stream.readTrace_wire
#print axioms Binary.Stream.read_iff
#print axioms Binary.Stream.readTrace_eos
#print axioms Binary.Stream.readTrace_failure
#print axioms Binary.Stream.Events.read_wire
#print axioms Binary.Stream.Events.readProjected_wire
#print axioms Binary.Stream.Events.readProjected_open_error
#print axioms Binary.Stream.Events.ReadWire.batch_at
#print axioms Binary.Stream.Events.ReadWire.failure
#print axioms Binary.Stream.Events.ReadWire.eos
#print axioms Stream.Events.eraseBatchWith_projectColumns
