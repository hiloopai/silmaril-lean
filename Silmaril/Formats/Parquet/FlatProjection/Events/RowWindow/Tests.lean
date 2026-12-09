module

import Batteries.Data.Except
import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Defs

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Tests

open Silmaril.Relational
open Snapshot.FlatInt32.Pruning (Query)

private def fixture : Bytes :=
  ⟨include_bytes "../../../../../../data/parquet-mixed-row-window/mixed-v1.parquet"⟩

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def logical (checked : Events.Checked) (batches : List (Scan.Columns checked.schema Cell)) :
    Logical.Stream Unit :=
  Logical.ofParquet (.ok ⟨checked.schema, ⟨batches, .eos⟩⟩)

private def textOnly (schema : Logical.Schema) : Scan.Projection schema :=
  if h : 0 < schema.width then Scan.Projection.ofArray #[⟨0, h⟩] else Scan.Projection.ofArray #[]

private def expect {α : Type} (result : Except Error α) (error : Error) : IO Unit :=
  match result with
  | .error actual => require s!"wanted {repr error}, got {repr actual}" (actual == error)
  | .ok _ => throw (IO.userError s!"unexpected assembly success for {repr error}")

public def run : IO Unit := do
  let limits : Limits := { maxWindows := 1, maxAssemblyWork := 32 }
  let .ok checked := Events.openFile limits.reader fixture #[1, 0]
    | throw (IO.userError "mixed row window: open")
  let .ok binding := FlatColumn.bindColumn checked.snapshot ⟨"number", .int32, .optional⟩
    | throw (IO.userError "mixed row window: bind predicate")
  let .ok predicate := ColumnIndex.Signed.Pruning.prepare {} binding 0
    | throw (IO.userError "mixed row window: admit predicate")
  let coordinates := (predicate.retainedPages .gt 0).map fun (_, page) =>
    (page.location.firstRow, page.rowStop)
  require "exclude the lower and all-null pages" (coordinates == [(4, 8)])
  let cuts := (List.finRange checked.width).map (frameCuts checked limits.reader 0)
  require "UTF-8 and Int32 retain their distinct physical cuts"
    (decide (cuts = [.ok [2, 4, 2, 4], .ok [4, 4, 4]]))

  let .ok assembled := readRetained checked limits predicate .gt 0
    | throw (IO.userError "mixed row window: assemble at exact work cap")
  let snow := String.ofList (List.replicate 20 '雪')
  let last := String.ofList (List.replicate 12 ['l', 'a', 's', 't']).flatten
  let values : List Arrow.Row :=
    [[none, some (.int32 3)], [some (.utf8 "later"), none],
     [some (.utf8 snow), some (.int32 7)], [some (.utf8 last), some (.int32 8)]]
  let source := logical checked assembled
  require "two page-local UTF-8 clips preserve group row order and both nullable columns"
    (decide (Logical.collectRows source = .ok ([("text", .utf8), ("number", .int32)], values, .eos)))

  let query : Query := ⟨1, .gt, 0⟩
  let actual := Logical.collectRows (Logical.scanInt32 source query textOnly)
  let reference := Logical.collectRows
    (Logical.scanInt32 (Logical.readParquet limits.reader fixture #[1, 0]) query textOnly)
  require "shared filter then projection agrees with the unpruned oracle" (decide (actual = reference))
  require "null predicate is discarded and a null output value survives"
    (decide (actual = .ok ([("text", .utf8)], [[none], [some (.utf8 snow)], [some (.utf8 last)]], .eos)))

  expect (readRetained checked { limits with maxAssemblyWork := 31 } predicate .gt 0)
    (.assemblyLimit 31 32)
  expect (readRetained checked { limits with maxWindows := 0 } predicate .gt 0) (.windowLimit 0 1)
  expect (readWindows checked limits 0 [⟨11, 2⟩]) (.bounds 0 11 13 12)
  let refused : Limits := { limits with reader.primitive.column.maxValueBytes := 0 }
  let .error original := checked.readGroup refused.reader 0
    | throw (IO.userError "mixed row window: expected original UTF-8 source error")
  expect (readRetained checked refused predicate .gt 0) (.source original)
  IO.println "Mixed Parquet row windows: independent page cuts, nullable query and admission refusals passed"

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Tests
