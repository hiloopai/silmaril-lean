import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Thms
import Silmaril.Formats.Arrow.Binary.Thms

open Silmaril.Formats.Arrow.RecursiveSchema

example : True := by
  fail_if_success have _ : IpcKind Binary.Kind := inferInstance
  trivial

example {K : Type} [IpcKind K] : BEq (Batch.Layout K) := inferInstance
example {K : Type} [IpcKind K] : Repr (Batch.Layout K) := inferInstance
example : BEq (Batch.Layout Binary.Kind) := inferInstance

#print axioms Binary.Batch.readFirst_wire
#print axioms Binary.Batch.readFrame_wire
#print axioms Binary.Batch.BinaryWire.value_at
#print axioms Binary.Batch.SlotWire.absolute
#print axioms Batch.First.wire
#print axioms Batch.FieldsWire.buffers
#print axioms Batch.Semantics.decodeWith_wire
#print axioms Batch.Semantics.PresenceWire.required_at
#print axioms Silmaril.Formats.Arrow.Binary.Offsets.readWindow_sound
