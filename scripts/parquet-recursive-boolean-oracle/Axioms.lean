module

import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Schema.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.ListPath.Chunk.Thms
import Silmaril.Formats.Parquet.Plain.Thms

open Silmaril.Formats.Parquet
open RecursiveSchema

#print axioms Boolean.PathWire.leaf_at
#print axioms Boolean.Chunk.decodeV1_wire
#print axioms Boolean.Chunk.decodeV2_wire
#print axioms Boolean.Chunk.SlotsWire.packed_bits
#print axioms Boolean.Chunk.Carrier.original_span
#print axioms Boolean.Chunk.read_wire
#print axioms Boolean.Chunk.Wire.original_page
#print axioms ListPath.Chunk.scan_wire
#print axioms ListPath.Chunk.sections_wire
#print axioms Plain.decodeBoolean_ok_iff
