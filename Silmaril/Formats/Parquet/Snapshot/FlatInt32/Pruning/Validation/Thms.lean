module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation

open Silmaril.Relational Silmaril.Formats.Arrow

variable {schema : Scan.Schema String Unit} {limits : Limits} {bytes : Bytes}
  {column : Fin schema.width}

/-- Admission establishes the original skipped-read premise for every comparison
and literal at the admitted column. -/
theorem Checked.inputSound (checked : Checked limits schema bytes column)
    (comparison : Comparison) (value : Int32) :
    (Query.mk column.val comparison value).InputSound limits.reader schema bytes :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.inputSound checked comparison value

/-- A successful check establishes full-reader EOF at the exact bytes,
schema and decoder limits. -/
theorem Checked.checkEOF_sound (checked : Checked limits schema bytes column)
    (exhausted : checked.checkEOF = true) :
    ((Snapshot.readAll limits.reader.snapshot
      (FlatInt32.bind (InputFailure := Unit) limits.reader schema) bytes).collect.map
        Events.Observation.termination) = .ok .eos :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.checkEOF_sound checked exhausted

/-- The cached source is the original query's pruned source at the same
checked snapshot and decoder. -/
theorem Checked.prunedSource_spec (checked : Checked limits schema bytes column)
    (comparison : Comparison) (value : Int32) :
    ∃ snapshot decode,
      Snapshot.check (Failure := FlatInt32.Error Unit) limits.reader.snapshot bytes = .ok snapshot ∧
      FlatInt32.bind limits.reader schema snapshot.metadata = .ok decode ∧
      checked.prunedSource comparison value =
        (Query.mk column.val comparison value).pruneSource limits.reader snapshot decode :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.prunedSource_spec checked comparison value

/-- The reused scan preserves the projected schema, ordered rows and terminal
outcome of the full byte reader under the admitted reader limits. -/
theorem Checked.scan_equivalent (checked : Checked limits schema bytes column)
    (comparison : Comparison) (value : Int32)
    (projection : (s : Scan.Schema String Unit) → Scan.Projection s) :
    Events.EventStream.Equivalent (checked.scan comparison value projection)
      ((FlatInt32.readAll limits.reader schema bytes).scan projection
        (Query.mk column.val comparison value).predicate) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation.scan_equivalent checked comparison
    value projection

end Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Validation
