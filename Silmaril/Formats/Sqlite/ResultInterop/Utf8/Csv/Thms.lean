module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Defs
import Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv

public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv

open Silmaril.SQLite.Relational
open Silmaril.Formats.Csv.Utf8 (Dialect)

/-- For successful wire export, bounded readback with the same descriptor,
limits and dialect recovers both exact ordered observations. -/
theorem decode_encode {limits : Limits} {descriptor : Descriptor} {source : List (List SqlValue)}
    {wire : Silmaril.Formats.Csv.Bytes} {dialect : Dialect}
    (written : encode limits descriptor source dialect = .ok wire) :
    ∃ table : Table descriptor,
      toTable descriptor source = .ok table ∧
      decode limits descriptor wire dialect = .ok ⟨table, source⟩ :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.decode_encode written

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv
