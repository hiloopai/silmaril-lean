module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32.Pruning.Defs

/-! An existing nullable Int32 comparison on the shared logical Events schema. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.Logical

open Silmaril.Relational
open Arrow.Dictionary.Stream.Mixed
open Snapshot.FlatInt32.Pruning (Query)

namespace Internal

/-- The existing comparison needs the same positional width and a view of the
nullable Int32 cells at those positions. -/
abbrev int32Schema (schema : Schema) : Scan.Schema String Unit :=
  ⟨schema.width, fun i => ((schema.kind i).1, ())⟩

def int32Row {schema : Schema} (row : Scan.Row schema Values.Events.Cell) :
    Scan.Row (int32Schema schema) Snapshot.FlatInt32.Cell :=
  fun i =>
    match row i, (schema.kind i).2 with
    | some (.int32 value), .int32 => some value
    | _, _ => none

end Internal

/-- Evaluate the existing nullable comparison at the ordinal of the opened
logical schema. Missing positions, null cells and non-Int32 kinds yield unknown. -/
def int32Predicate (query : Query) (schema : Schema) : Scan.Predicate schema Values.Events.Cell :=
  fun row => query.predicate (Internal.int32Schema schema) (Internal.int32Row row)

/-- Test the full logical row before selecting columns. The ordered projection
may omit the predicate column. The shared Events scan carries the source outcome. -/
def scanInt32 {Cause : Type} (source : Stream Cause) (query : Query)
    (selection : (schema : Schema) → Scan.Projection schema) : Stream Cause :=
  source.scan selection (int32Predicate query)

end Silmaril.Formats.Parquet.FlatProjection.Events.Logical
