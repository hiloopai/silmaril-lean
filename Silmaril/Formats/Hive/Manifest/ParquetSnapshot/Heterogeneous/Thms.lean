module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Defs
import Silmaril.Formats.Arrow.Events.Projection.Thms
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Scan

public section

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous

open Silmaril.Relational
open Parquet.FlatProjection.Events (Cell)

/-- The admitted literal path and parser assignments determine the exact virtual cells. -/
theorem prepareFileWithFileParser_binding {schema : Schema} {parse : FileParser}
    {options : PartitionPath.Options} {path : String} {file : File schema.partitions Cell}
    (accepted : prepareFileWithFileParser schema.partitions parse options path = .ok file) :
    file.path.declared = path ∧ ∃ directory leaf entries,
      splitFile path = .ok (directory, leaf) ∧ parse options directory leaf = .ok entries ∧
      TypedPartitions.decode schema.partitions convertCell entries = .ok file.cells :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.prepareFileWithFileParser_binding
    (schema := schema) accepted

/-- A successful profile binding uses the shared typed tuple for its chosen directory parser. -/
theorem prepareFileWith_exact {schema : Schema} {parse : DirectoryParser}
    {options : PartitionPath.Options} {path : String} {file : File schema.partitions Cell}
    (accepted : prepareFileWith schema.partitions parse options path = .ok file) :
    Manifest.prepareFileWith schema.partitions parse options convertCell path = .ok file :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.prepareFileWith_exact (schema := schema) accepted

/-- The directory profile supplies the tuple. The original selected reader supplies the bound physical source. -/
theorem bindFileWith_exact {schema : Schema} {prepare : String → Except FileError (File schema.partitions Cell)}
    {limits : Parquet.FlatProjection.Events.Limits} {entry : Entry} {bound : BoundFile schema}
    (accepted : bindFileWith schema prepare limits entry = .ok bound) :
    prepare entry.path = .ok bound.partition ∧
      Parquet.FlatProjection.Events.openFile limits entry.bytes schema.ordinals = .ok bound.physical ∧
      ∃ root leaves, bound.physical.snapshot.metadata.schema = root :: leaves ∧
        Parquet.Footer.ColumnOrder.isFlat root leaves = true ∧
        leaves.find? (fun leaf => schema.partitions.keys.contains leaf.name) = none :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.bindFileWith_exact accepted

/-- The checked file carries the shared Hive binding, direct Parquet open and full-leaf collision check. -/
theorem bindFile_exact {schema : Schema} {options : PartitionPath.Options}
    {limits : Parquet.FlatProjection.Events.Limits} {entry : Entry} {bound : BoundFile schema}
    (accepted : bindFile schema options limits entry = .ok bound) :
    Manifest.prepareFile schema.partitions options convertCell entry.path = .ok bound.partition ∧
      Parquet.FlatProjection.Events.openFile limits entry.bytes schema.ordinals = .ok bound.physical ∧
      ∃ root leaves, bound.physical.snapshot.metadata.schema = root :: leaves ∧
        Parquet.Footer.ColumnOrder.isFlat root leaves = true ∧
        leaves.find? (fun leaf => schema.partitions.keys.contains leaf.name) = none :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.bindFile_exact accepted

/-- Each original typed row is augmented with the literal path's one virtual tuple. -/
theorem extend_rows {schema : Schema} (entry : Entry × Nat)
    (cells : Scan.Row schema.partitions.toScan Cell) (physical : PhysicalTrace schema) :
    (extend entry cells physical).rows =
      physical.rows.map (fun row => TypedPartitions.extendRow row cells) :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.extend_rows entry cells physical

/-- Typed constants preserve each original group and its row count. -/
theorem extend_counts {schema : Schema} (entry : Entry × Nat) (cells : Scan.Row schema.partitions.toScan Cell)
    (physical : PhysicalTrace schema) :
    (extend entry cells physical).batches.map (·.rowCount) = physical.batches.map (·.rowCount) :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.extend_counts entry cells physical

/-- A bound file reads exactly the direct ordered Parquet Events plus its typed partition constants. -/
theorem readFile_direct {schema : Schema} {options : PartitionPath.Options}
    {limits : Parquet.FlatProjection.Events.Limits} {entry : Entry × Nat} {bound : BoundFile schema}
    (accepted : bindFile schema options limits entry.1 = .ok bound) :
    Parquet.FlatProjection.Events.readAll limits entry.1.bytes schema.ordinals =
        .ok ⟨bound.physical.schema, bound.physical.trace limits⟩ ∧
      readFile schema options limits entry = extend entry bound.partition.cells (bound.trace limits) :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.readFile_direct accepted

/-- The physical failure keeps its exact group/column cause and the earlier augmented batches. -/
theorem readFile_read_error {schema : Schema} {options : PartitionPath.Options}
    {limits : Parquet.FlatProjection.Events.Limits} {entry : Entry × Nat} {bound : BoundFile schema}
    {cause : Parquet.FlatProjection.Events.Error}
    (accepted : bindFile schema options limits entry.1 = .ok bound)
    (failed : (bound.physical.trace limits).termination = .readError cause) :
    readFile schema options limits entry =
      ⟨(extend entry bound.partition.cells (bound.trace limits)).batches,
        .readError (.file entry.2 entry.1.path (.readParquet cause))⟩ :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.readFile_read_error accepted failed

/-- Dataset EOS witnesses successful direct reads in manifest order and preserves every group boundary. -/
theorem read_eos {schema : Schema} {options : PartitionPath.Options}
    {limits : Parquet.FlatProjection.Events.Limits} {manifest : List Entry} {trace : Trace schema}
    (readOk : Heterogeneous.read schema options limits manifest = .ok trace) (eos : trace.termination = .eos) :
    ∃ files, List.Forall₂ (FileBatches schema options limits) manifest.zipIdx files ∧
      trace.batches = files.flatten :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.read_eos readOk eos

/-- The first failing file retains the complete earlier files and its own completed group prefix. -/
theorem read_first_error {schema : Schema} {options : PartitionPath.Options}
    {limits : Parquet.FlatProjection.Events.Limits} {manifest : List Entry}
    {before after : List (Entry × Nat)} {current : Entry × Nat} {cause : Error}
    (admitted : checkSchema schema = .ok ())
    (split : manifest.zipIdx = before ++ current :: after)
    (earlier : ∀ entry ∈ before, (readFile schema options limits entry).termination = .eos)
    (failed : (readFile schema options limits current).termination = .readError cause) :
    Heterogeneous.read schema options limits manifest = .ok
      ⟨before.flatMap (fun entry => (readFile schema options limits entry).batches) ++
        (readFile schema options limits current).batches, .readError cause⟩ :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.read_first_error admitted split earlier failed

/-- Logical per-file projection agrees exactly with projecting the ordered dataset trace. -/
theorem project_agrees (schema : Schema) (options : PartitionPath.Options)
    (limits : Parquet.FlatProjection.Events.Limits) (manifest : List Entry) (p : Scan.Projection schema.output) :
    project schema options limits manifest p =
      (Heterogeneous.read schema options limits manifest).map (fun trace => trace.scan p (fun _ => some true)) :=
  Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.project_agrees schema options limits manifest p

/-- The logical manifest projection retains any completed batch prefix
and the original terminal outcome, including a reached file's error. -/
theorem project_prefix {schema : Schema} {options : PartitionPath.Options}
    {limits : Parquet.FlatProjection.Events.Limits} {manifest : List Entry}
    {trace : Trace schema} {batches : List (Scan.Columns schema.output Cell)}
    (p : Scan.Projection schema.output) (readOk : Heterogeneous.read schema options limits manifest = .ok trace)
    (completed : List.IsPrefix batches trace.batches) :
    ∃ projected, project schema options limits manifest p = .ok projected ∧
      List.IsPrefix (batches.map p.projectColumns) projected.batches ∧
      projected.termination = trace.termination :=
  ⟨trace.scan p (fun _ => some true), by simp only [project_agrees, readOk, Except.map],
    trace.scan_true_prefix p completed, rfl⟩

/-- A projection keeps the original batch counts even at width zero. -/
theorem project_counts {schema : Schema} (p : Scan.Projection schema.output) (trace : Trace schema) :
    (trace.scan p (fun _ => some true)).batches.map (·.rowCount) = trace.batches.map (·.rowCount) :=
  trace.rowCounts_scan_true p

end Silmaril.Formats.Hive.Manifest.Heterogeneous
