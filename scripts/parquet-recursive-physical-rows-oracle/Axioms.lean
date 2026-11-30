import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Thms

open Silmaril.Formats.Parquet.RecursiveSchema.Tree

#print axioms Physical.Rows.project_exact
#print axioms Physical.Rows.readGroup_checked
#print axioms Physical.Rows.binary_axes
#print axioms Physical.Rows.Checked.order
#print axioms Physical.Rows.Checked.rows_exact
#print axioms Physical.Rows.Checked.bounded
#print axioms Physical.Rows.original_boundary
#print axioms Physical.Rows.leaf_failure
#print axioms Physical.Rows.join_failure
#print axioms Physical.CheckedLeaf.wire
#print axioms Physical.Carrier.byteArray_payload
#print axioms Mixed.Rows.project_exact
#print axioms Mixed.Rows.original_boundary
#print axioms Rows.project_exact
