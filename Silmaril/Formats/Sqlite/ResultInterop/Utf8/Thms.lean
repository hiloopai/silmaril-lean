module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Defs
import Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Table

public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8

open Silmaril.SQLite.Relational
open Silmaril.Formats.Arrow.Events (EventStream.collect)

/-- The two conversions recover the exact ordered typed rows and SQLite storage values. -/
theorem toTable_ok_iff (descriptor : Descriptor) (source : List (List SqlValue)) (table : Table descriptor) :
    toTable descriptor source = .ok table ↔ fromTable descriptor table = .ok source :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.toTable_ok_iff descriptor source table

/-- A matching typed observation imports the original ordered storage values. -/
theorem fromObservation_exact (descriptor : Descriptor) (source : List (List SqlValue))
    (table : Table descriptor) (converted : toTable descriptor source = .ok table) :
    fromObservation descriptor ⟨descriptor.schema, table⟩ = .ok source :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.fromObservation_exact descriptor source table converted

/-- The completed Arrow event observation has the exact descriptor and ordered typed table. -/
theorem collect_toArrow {descriptor : Descriptor} {source : List (List SqlValue)}
    {table : Table descriptor} (converted : toTable descriptor source = .ok table) :
    (toArrow descriptor source).collect = .ok ⟨⟨descriptor.schema, table⟩, .eos⟩ :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.collect_toArrow converted

/-- Arrow event export and readback recover the original ordered SQLite result. -/
theorem fromArrow_toArrow {descriptor : Descriptor} {source : List (List SqlValue)}
    {table : Table descriptor} (converted : toTable descriptor source = .ok table) :
    fromArrow descriptor (toArrow descriptor source) = .ok source :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.fromArrow_toArrow converted

/-- Every successful Arrow import has the matching ordered schema at EOS,
and re-encoding its SQLite rows recovers that complete typed observation. -/
theorem fromArrow_observation {SourceError : Type} {descriptor : Descriptor} {stream : Stream SourceError}
    {source : List (List SqlValue)} (read : fromArrow descriptor stream = .ok source) :
    ∃ table : Table descriptor, stream.collect = .ok ⟨⟨descriptor.schema, table⟩, .eos⟩ ∧
      toTable descriptor source = .ok table :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.fromArrow_observation read

end Silmaril.Formats.Sqlite.ResultInterop.Utf8
