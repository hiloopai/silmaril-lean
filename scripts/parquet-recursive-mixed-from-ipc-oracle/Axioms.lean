import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Import.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.Thms

open Silmaril.Formats

#print axioms Arrow.RecursiveSchema.Stream.Import.admitFor_wire
#print axioms Arrow.RecursiveSchema.Stream.Import.admitFor_terminal_wire
#print axioms Arrow.RecursiveSchema.Stream.CursorChain.record_at
#print axioms Parquet.RecursiveSchema.Tree.Mixed.Writer.emit_wire
#print axioms Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.writerInput_schema
#print axioms Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.projected_batches
#print axioms Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.writerInput_counts
#print axioms Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.convert_open_error
#print axioms Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.convert_terminal_error
#print axioms Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.convert_terminal_wire
#print axioms Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.convert_of_strict
#print axioms Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.convert_writer_wire
#print axioms Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.convert_readback
#print axioms Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.batch_group
