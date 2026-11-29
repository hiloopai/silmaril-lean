import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Thms

open Silmaril.Formats.Parquet.RecursiveSchema.Tree

#print axioms Compiled.original_nodes
#print axioms Compiled.leaf_order
#print axioms Compiled.leaf_column
#print axioms Compiled.leaf_coverage
#print axioms Physical.BoundLeaf.declaration
#print axioms Physical.BoundLeaf.original_column
#print axioms Physical.GroupLeaves.column_at
#print axioms Physical.binary_levels
#print axioms Physical.Carrier.read_wire
#print axioms Physical.CheckedLeaf.wire
#print axioms Physical.Carrier.byteArray_payload
#print axioms Silmaril.Formats.Parquet.RecursiveSchema.ByteArray.PayloadWire.value_at
#print axioms Mixed.CheckedLeaf.wire
