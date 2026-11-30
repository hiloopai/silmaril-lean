module

public import Silmaril.Formats.Sqlite.ResultInterop.Csv.Defs
import Silmaril.Proofs.Formats.Sqlite.ResultInterop.Csv

public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Csv

open Silmaril.Relational Silmaril.SQLite.Relational
open Silmaril.Formats.Csv.Utf8 (Dialect)
open Silmaril.Formats.Relational.NamedTable.MixedIpc (Descriptor Cell)

/-- After successful export, the same limits, descriptor and dialect recover
both the exact typed table and the original ordered SQLite storage rows. -/
theorem decode_encode {limits : Limits} {descriptor : Descriptor} {source : List (List SqlValue)}
    {wire : Silmaril.Formats.Csv.Bytes} {dialect : Dialect} (written : encode limits descriptor source dialect = .ok wire) :
    ∃ table : Scan.Table descriptor.schema Cell,
      toTable descriptor source = .ok table ∧
      decode limits descriptor wire dialect = .ok ⟨table, source⟩ :=
  Proofs.Formats.Sqlite.ResultInterop.Csv.decode_encode written

end Silmaril.Formats.Sqlite.ResultInterop.Csv
