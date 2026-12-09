module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning

open Silmaril.Relational Silmaril.Formats.Arrow
open Footer.Statistics.Int32 (Bounds)

variable {schema : Scan.Schema String Unit} {Failure : Type}

/-- A contained signed value cannot satisfy a comparison excluded by its bounds. -/
theorem Query.test_false_of_contains (query : Query) (bounds : Bounds) (value : Int32)
    (within : bounds.Contains value) (excluded : query.excludes bounds = true) :
    query.comparison.test value query.value = false :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning.test_false_of_contains query bounds value within excluded

/-- Every row covered by an excluding bound is discarded by the relational
predicate, with null comparison results treated as unknown. -/
theorem Query.predicate_rejected (query : Query) (bounds : Bounds) (rows : Scan.Table schema Cell)
    (covers : query.Covers bounds rows) (excluded : query.excludes bounds = true) :
    ∀ row ∈ rows, (query.predicate schema row).getD false = false :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning.predicate_rejected query bounds rows covers excluded

/-- A full scan after ordinal pruning preserves the projected ordered rows,
schema and terminal outcome of the same checked snapshot and decoder. -/
theorem Query.scanPruned_equivalent (query : Query) (limits : Limits) (snapshot : Snapshot.Checked)
    (decode : Snapshot.DecodeGroup schema Cell Failure)
    (projection : (s : Scan.Schema String Unit) → Scan.Projection s)
    (sound : query.Sound (query.bounds limits snapshot) (snapshot.source decode)) :
    Events.EventStream.Equivalent (query.scanPruned limits snapshot decode projection)
      ((snapshot.readAll decode).scan projection query.predicate) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning.scanPruned_equivalent
    query limits snapshot decode projection sound

/-- The byte reader preserves the full Arrow query observation, including
open errors and the ordered prefix before the first read error. -/
theorem Query.readAllPruned_equivalent (query : Query) (limits : Limits)
    (schema : Scan.Schema String Unit) (bytes : Bytes)
    (projection : (s : Scan.Schema String Unit) → Scan.Projection s)
    (sound : query.InputSound limits schema bytes) :
    Events.EventStream.Equivalent (query.readAllPruned limits schema bytes projection)
      ((Snapshot.FlatInt32.readAll limits schema bytes).scan projection query.predicate) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32.Pruning.readAllPruned_equivalent
    query limits schema bytes projection sound

end Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning
