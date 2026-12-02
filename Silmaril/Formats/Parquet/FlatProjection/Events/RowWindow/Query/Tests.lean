module

import Batteries.Data.Except
import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Defs

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Tests

open Silmaril.Relational

private def fixture : Bytes :=
  ⟨include_bytes "../../../../../../../data/parquet-mixed-row-window/mixed-v1.parquet"⟩

private def accepted {α : Type} (label : String) (result : Except Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError s!"{label}: {repr cause}")

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def textOnly (schema : Logical.Schema) : Scan.Projection schema :=
  if valid : 1 < schema.width then Scan.Projection.ofArray #[⟨1, valid⟩]
  else Scan.Projection.ofArray #[]

private def refused {α : Type} (label : String) (result : Except Error α) (wanted : Error) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: unexpected success")
  | .error cause => require s!"{label}: {repr cause}" (cause == wanted)

public def run : IO Unit := do
  let prepared ← accepted "prepare both columns" (prepare {} fixture 0 0 1)
  let windows := (prepared.windows .gt 0).map fun window => (window.offset, window.length)
  require "certified original retained window" (windows == [(4, 4)])
  let output ← accepted "exact cumulative work" (prepared.run { maxWork := 508 } .gt 0 textOnly)
  require "actual callback ordinals for both independent columns" (output.decodedPages == [([1], [1, 2])])
  let selected := Logical.collectRows output.stream
  let snow := String.ofList (List.replicate 20 '雪')
  let last := String.ofList (List.replicate 12 ['l', 'a', 's', 't']).flatten
  let expected : List Arrow.Row := [[none], [some (.utf8 snow)], [some (.utf8 last)]]
  require "signed predicate sees nullable input before text-only projection"
    (decide (selected = .ok ([("text", .utf8)], expected, .eos)))
  require "nullable ordered rows and EOS agree with the full mixed group"
    (decide (selected = Logical.collectRows (prepared.reference .gt 0 textOnly)))
  refused "one under aggregate work" (prepared.run { maxWork := 507 } .gt 0 textOnly) (.workLimit 507 508)
  refused "window budget" (prepared.run { maxWindows := 0 } .gt 0 textOnly) (.windowLimit 0 1)

  let empty ← accepted "certified empty result" (prepared.run { maxWork := 3 } .gt 8 textOnly)
  require "no bodies for a fully excluded group" (empty.decodedPages == [])
  require "empty result keeps schema and EOS"
    (decide (Logical.collectRows empty.stream = .ok ([("text", .utf8)], [], .eos)))

  -- First value in the omitted UTF-8 page [8,12), at original logical slot 8.
  let damaged := Bytes.ofList (fixture.toList.set 482 0xff)
  refused "invalid input in an otherwise skipped page" (prepare {} damaged 0 0 1)
    (.source (.column 0 1 1 (.utf8 (.invalidText 0 8))))
  IO.println "Mixed Parquet selective query: original bodies, ordered nullable projection, EOS and admission passed"

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Tests
