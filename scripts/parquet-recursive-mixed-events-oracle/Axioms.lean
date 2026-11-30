module

import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Schema.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms

open Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows (CellFits)
open Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows

#print axioms CellFits.no_wire_boolean
#print axioms Events.rows_typed
#print axioms Events.readSource_wire
#print axioms Events.readSource_complete
#print axioms Events.SourceWire.failure
#print axioms Events.read_wire
#print axioms Events.readProjected_wire
#print axioms Events.ProjectedWire.groups
#print axioms Events.projected_failure
#print axioms Events.readProjected_open_error
#print axioms Events.readProjected_id
#print axioms Silmaril.Formats.Parquet.Reader.Recursive.Groups.events_eq_of_complete
#print axioms Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Events.projected_observations
#print axioms Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.projectTrace_comp
#print axioms project_exact
#print axioms original_boundary
