import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Schema.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms

open Silmaril.Formats.Parquet

#print axioms Reader.Recursive.GroupsFor.events_wire
#print axioms Reader.Recursive.Prefix.failure
#print axioms RecursiveSchema.Tree.Physical.Rows.Events.rows_typed
#print axioms RecursiveSchema.Tree.Physical.Rows.Events.readProjected_open_error
#print axioms RecursiveSchema.Tree.Physical.Rows.Events.readSource_wire
#print axioms RecursiveSchema.Tree.Physical.Rows.Events.SourceWire.failure
#print axioms RecursiveSchema.Tree.Physical.Rows.Events.read_wire
#print axioms RecursiveSchema.Tree.Physical.Rows.Events.readProjected_wire
#print axioms RecursiveSchema.Tree.Physical.Rows.Events.ProjectedWire.groups
#print axioms RecursiveSchema.Tree.Physical.Rows.Events.ProjectedWire.complete
#print axioms RecursiveSchema.Tree.Physical.Rows.Events.projected_failure
#print axioms RecursiveSchema.Tree.Physical.Rows.project_exact
#print axioms RecursiveSchema.Tree.Physical.Carrier.byteArray_payload
#print axioms RecursiveSchema.Tree.Mixed.Rows.Events.readProjected_wire
#print axioms Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.untype_projectRow
