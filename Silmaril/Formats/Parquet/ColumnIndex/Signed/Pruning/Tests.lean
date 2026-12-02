module

import Batteries.Data.Except
import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Defs

namespace Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Tests

open Silmaril.Relational
open FlatProjection.Events.Logical (collectRows)

private def v1 : Bytes := ⟨include_bytes "../../../../../../data/parquet-column-index/column-index.parquet"⟩
private def v2 : Bytes := ⟨include_bytes "../../../../../../data/parquet-column-index/column-index-v2.parquet"⟩
private def absent : Bytes := ⟨include_bytes "../../../../../../data/parquet-offset-index/v1-no-index.parquet"⟩

private def changed (source : Bytes) (offset : Nat) (byte : UInt8) : Bytes :=
  Bytes.ofList (source.toList.set offset byte)

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def openNumber (source : Bytes) :
    IO (Σ snapshot, FlatColumn.Binding snapshot ⟨"number", .int32, .optional⟩) := do
  let .ok snapshot := Snapshot.check (Failure := Unit) {} source
    | throw (IO.userError "signed pruning fixture snapshot")
  let .ok binding := FlatColumn.bindColumn snapshot ⟨"number", .int32, .optional⟩
    | throw (IO.userError "signed pruning fixture binding")
  return ⟨snapshot, binding⟩

private def checkIndexed (source : Bytes) : IO Unit := do
  let ⟨_, binding⟩ ← openNumber source
  let limits : Limits := { column.maxRows := 12 }
  let .ok checked := prepare limits binding 0 | throw (IO.userError "signed pruning admission")
  let coordinates := fun (pages : List (Nat × OffsetIndex.Entry)) =>
    pages.map fun (ordinal, page) => (ordinal, page.location.firstRow, page.rowStop)
  require "bound-excluded and all-null pages omitted; original third window retained"
    (coordinates (checked.retainedPages .gt 10) == [(2, 8, 12)])
  require "second query retains the first and third original windows"
    (coordinates (checked.retainedPages .gt 2) == [(0, 0, 4), (2, 8, 12)])
  let selected := collectRows (checked.scan .gt 2 Scan.Projection.id)
  let unpruned := collectRows (reference limits binding 0 .gt 2 Scan.Projection.id)
  let expected : List Arrow.Row := [[some (.int32 3)], [some (.int32 7)], [some (.int32 2147483647)]]
  require "shared nullable query matches the full column reader" (decide (selected = unpruned))
  require "the result preserves row order and reaches EOS"
    (decide (selected = .ok ([("number", .int32)], expected, .eos)))
  let dropped := collectRows (checked.scan .gt 10 fun _ => Scan.Projection.ofArray #[])
  require "projection can omit the predicate column after filtering"
    (decide (dropped = .ok ([], [[]], .eos)))

private def expectRefusal (source : Bytes) (limits : Limits) (error : Error) : IO Unit := do
  let ⟨_, binding⟩ ← openNumber source
  match prepare limits binding 0 with
  | .ok _ => throw (IO.userError s!"unexpected signed pruning admission for {repr error}")
  | .error cause => require s!"signed pruning refusal: {repr cause}" (cause == error)

public def run : IO Unit := do
  checkIndexed v1
  checkIndexed v2
  expectRefusal absent {} .missingIndex
  expectRefusal (changed v1 312 2) {} (.diagnostic (.page 0 .containment))
  expectRefusal v1 { index.maxIndexBytes := 0 } (.diagnostic (.index .indexByteLimit))
  expectRefusal v1 { column.maxRows := 11 } (.read (.column 0 0 "number" (.rowLimit 11 12)))

  -- This is the existing late definition-level corruption. Admission pays
  -- the original full read, including the last page, before certifying skips.
  let damaged := changed v1 79 17
  let ⟨_, binding⟩ ← openNumber damaged
  let .error original := readFull {} binding 0 | throw (IO.userError "expected a late physical read error")
  match original with
  | .page 0 0 "number" 2 62 (.decode (.scalar _)) => expectRefusal damaged {} (.read original)
  | _ => throw (IO.userError s!"unexpected late physical error: {repr original}")
  IO.println "Signed page pruning: ordered original windows, nullable query, and admission refusals passed"

end Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Tests
