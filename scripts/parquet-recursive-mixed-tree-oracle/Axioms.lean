module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.ListPath.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Thms

open Silmaril.Formats.Parquet.RecursiveSchema

#print axioms Tree.Compiled.original_nodes
#print axioms Tree.Compiled.leaf_order
#print axioms Tree.Compiled.leaf_coverage
#print axioms Tree.Compiled.shared_ancestor
#print axioms Tree.Mixed.BoundLeaf.declaration
#print axioms Tree.Mixed.signed_levels
#print axioms Tree.Mixed.boolean_levels
#print axioms Tree.Mixed.CheckedLeaf.wire
#print axioms Tree.LeafBinding.original_page
#print axioms Boolean.Chunk.Wire.original_page
