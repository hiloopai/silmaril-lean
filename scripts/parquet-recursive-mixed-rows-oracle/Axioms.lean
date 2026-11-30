module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Thms

open Silmaril.Formats.Parquet.RecursiveSchema

#print axioms Tree.Mixed.Rows.project_exact
#print axioms Tree.Mixed.Rows.boolean_axes
#print axioms Tree.Mixed.Rows.boolean_page
#print axioms Tree.Mixed.Rows.Checked.order
#print axioms Tree.Mixed.Rows.Checked.bounded
#print axioms Tree.Mixed.Rows.join_failure
#print axioms Tree.Mixed.Rows.original_boundary
#print axioms Tree.Mixed.Rows.leaf_failure
#print axioms Tree.Mixed.CheckedLeaf.wire
#print axioms Boolean.Chunk.SlotsWire.packed_bits
#print axioms Boolean.Chunk.Wire.original_page
#print axioms Tree.Rows.joinFor_shared_failure
#print axioms Tree.Rows.project_exact
