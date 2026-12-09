module

import Batteries.Data.Except
import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Defs

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Tests

open Silmaril.Relational

private def fixture : Bytes :=
  ⟨include_bytes "../../../../../../../../data/parquet-mixed-selective-groups/mixed-v1.parquet"⟩

private def accepted {α : Type} (label : String) (result : Except Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError s!"{label}: {repr cause}")

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def refused {α : Type} (label : String) (result : Except Error α) (wanted : Error) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: unexpected success")
  | .error cause => require s!"{label}: {repr cause}" (cause == wanted)

private def textOnly (schema : Logical.Schema) : Scan.Projection schema :=
  if valid : 1 < schema.width then Scan.Projection.ofArray #[⟨1, valid⟩]
  else Scan.Projection.ofArray #[]

private def expected : List Arrow.Row :=
  let snow := String.ofList (List.replicate 20 '雪')
  let rain := String.ofList (List.replicate 20 '雨')
  let last := String.ofList (List.replicate 12 ['l', 'a', 's', 't']).flatten
  let tail := String.ofList (List.replicate 12 ['t', 'a', 'i', 'l']).flatten
  [[none], [some (.utf8 snow)], [some (.utf8 last)], [none], [some (.utf8 rain)], [some (.utf8 tail)]]

public def run : IO Unit := do
  let measured ← accepted "prepare all original groups" (prepare {} fixture 0 1)
  let cap := measured.preparationWork
  let prepared ← accepted "exact aggregate preparation limit"
    (prepare { maxPreparationWork := cap } fixture 0 1)
  refused "preparation never resets between groups"
    (prepare { maxPreparationWork := cap - 1 } fixture 0 1) (.preparationLimit (cap - 1) cap)
  let result ← accepted "exact aggregate repeat limits" (prepared.run { maxWindows := 2, maxWork := 1024 } .gt 0 textOnly)
  require "the query spends exactly both shared allowances" (result.work == 1024 && result.windows == 2)
  require "footer order includes the excluded middle group"
    (result.groups.map Visit.ordinal == [0, 1, 2])
  require "window offsets are absolute within each group"
    ((result.groups.map fun group => group.windows.map fun window => (window.offset, window.length)) ==
      [[(4, 4)], [], [(4, 4)]])
  require "callback ordinals from both independently cut columns"
    (result.groups.map Visit.decodedPages == [[([1], [1, 2])], [], [([1], [1, 2])]])
  let rows := Logical.collectRows result.stream
  require "ordered nullable payload rows and EOS with predicate column omitted"
    (decide (rows = .ok ([("text", .utf8)], expected, .eos)))
  require "admitted query agrees with the entire unpruned file"
    (decide (rows = Logical.collectRows (prepared.reference .gt 0 textOnly)))
  refused "later group cannot reuse a previous work allowance"
    (prepared.run { maxWork := 1023 } .gt 0 textOnly) (.queryGroup 2 (.workLimit 507 508))
  refused "later group cannot reuse a previous window allowance"
    (prepared.run { maxWindows := 1 } .gt 0 textOnly) (.queryGroup 2 (.windowLimit 0 1))
  let damaged := Bytes.ofList (fixture.toList.set 1112 0xff)
  refused "corruption in the excluded middle group fails preparation" (prepare {} damaged 0 1)
    (.prepareGroup 1 (.source (.column 1 1 1 (.utf8 (.invalidText 1 8)))))
  IO.println s!"Mixed Parquet selective groups: [0, 1, 2], six body callbacks, EOS, {cap} preparation and 1024 query units"

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Groups.Tests
