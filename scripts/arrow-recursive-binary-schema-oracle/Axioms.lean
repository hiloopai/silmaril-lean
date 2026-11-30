import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Thms

open Silmaril.Formats.Arrow.RecursiveSchema

#print axioms readMessageFor_wire
#print axioms readMessageFor_iff
#print axioms readFrameFor_wire
#print axioms Binary.header_tag
#print axioms Binary.field_tag
#print axioms Binary.readMessage_wire
#print axioms Binary.readMessage_iff
#print axioms Binary.readFrame_wire
#print axioms Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.readProjected_wire
