import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.ToIpc.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.Thms
import Silmaril.Formats.Parquet.Reader.Recursive.Thms

open Silmaril.Formats.Parquet

#print axioms RecursiveSchema.Tree.Mixed.RoundTrip.ipc_projected
#print axioms RecursiveSchema.Tree.Mixed.RoundTrip.ipc_identity
#print axioms RecursiveSchema.Tree.Mixed.RoundTrip.ipc_batch_at
#print axioms RecursiveSchema.Tree.Mixed.RoundTrip.parquet_projected
#print axioms RecursiveSchema.Tree.Mixed.RoundTrip.parquet_identity
#print axioms RecursiveSchema.Tree.Writer.GroupsReadbackFor.observations
#print axioms Reader.Recursive.Prefix.success
#print axioms RecursiveSchema.Tree.Mixed.Writer.FromIpc.convert_terminal_wire
#print axioms RecursiveSchema.Tree.Mixed.Writer.FromIpc.convert_writer_wire
#print axioms RecursiveSchema.Tree.Mixed.Rows.Events.ToIpc.convert_group_failure
#print axioms RecursiveSchema.Tree.Mixed.Rows.Events.ToIpc.convert_writer_error
