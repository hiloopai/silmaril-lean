module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.Thms
import Silmaril.Formats.Parquet.Plain.ByteArray.Thms

open Silmaril.Formats.Parquet

#print axioms RecursiveSchema.Tree.Physical.Writer.byteArray_column
#print axioms RecursiveSchema.Tree.Physical.Writer.GroupsReadback.group_at
#print axioms RecursiveSchema.Tree.Physical.Writer.GroupReadback.original_group
#print axioms RecursiveSchema.Tree.Physical.Writer.Readback.events
#print axioms RecursiveSchema.Tree.Physical.Writer.emit_wire
#print axioms Plain.ByteArray.encode_ok_iff
#print axioms Plain.ByteArray.decode_encode
#print axioms RecursiveSchema.Tree.Writer.GroupsReadbackFor.observations
