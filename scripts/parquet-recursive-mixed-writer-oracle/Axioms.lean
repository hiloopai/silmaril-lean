import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Writer.Schema.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Thms
import Silmaril.Formats.Parquet.Plain.Thms

open Silmaril.Formats.Parquet
open RecursiveSchema

#print axioms Tree.Mixed.Writer.emit_wire
#print axioms Tree.Mixed.Writer.GroupsReadback.group_at
#print axioms Tree.Mixed.Writer.GroupReadback.original_group
#print axioms Tree.Mixed.Writer.boolean_column
#print axioms Tree.Mixed.Rows.project_exact
#print axioms Tree.Writer.emit_wire
#print axioms Repeated.Writer.Schema.wrapFor_bytes
#print axioms Boolean.Chunk.SlotsWire.packed_bits
#print axioms Plain.encodeBoolean_bit
#print axioms Plain.decodeBoolean_encodeBoolean
