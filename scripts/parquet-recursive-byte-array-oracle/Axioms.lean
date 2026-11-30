import Silmaril.Formats.Parquet.RecursiveSchema.ByteArray.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Thms
import Silmaril.Formats.Parquet.Plain.ByteArray.Thms

open Silmaril.Formats.Parquet

#print axioms RecursiveSchema.Repeated.PlainLeaf.PathWire.leaf_at
#print axioms RecursiveSchema.Repeated.PlainLeaf.Chunk.Carrier.original_span
#print axioms RecursiveSchema.Repeated.PlainLeaf.Chunk.decodeV1_wire
#print axioms RecursiveSchema.Repeated.PlainLeaf.Chunk.decodeV2_wire
#print axioms RecursiveSchema.Repeated.PlainLeaf.Chunk.Wire.original_page
#print axioms RecursiveSchema.Repeated.PlainLeaf.Chunk.Wire.page_wire
#print axioms RecursiveSchema.ByteArray.read_wire
#print axioms RecursiveSchema.ByteArray.Wire.payload
#print axioms RecursiveSchema.ByteArray.PayloadWire.value_at
#print axioms RecursiveSchema.Boolean.Chunk.read_wire
#print axioms Plain.ByteArray.decode_ok_iff
