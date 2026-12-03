module

import Batteries.Data.Except
import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves.Defs

namespace Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves.Tests

open Silmaril.Relational

private def fixture : Bytes :=
  ⟨include_bytes "../../../../../../../../data/parquet-mixed-selective-leaves/mixed-v1.parquet"⟩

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

private def permuted (schema : Logical.Schema) : Scan.Projection schema :=
  if valid : 2 < schema.width then
    Scan.Projection.ofArray #[⟨2, valid⟩, ⟨1, Nat.lt_trans (by decide) valid⟩]
  else Scan.Projection.ofArray #[]

private def textRows : List Arrow.Row :=
  let e := String.ofList (List.replicate 36 'é')
  let snow := String.ofList (List.replicate 20 '雪')
  let last := String.ofList (List.replicate 12 ['l', 'a', 's', 't']).flatten
  let word := String.ofList (List.replicate 30 '語')
  let rain := String.ofList (List.replicate 20 '雨')
  let tail := String.ofList (List.replicate 12 ['t', 'a', 'i', 'l']).flatten
  [[some (.utf8 e), none], [none, some (.utf8 snow)], [some (.utf8 "g"), some (.utf8 last)],
   [some (.utf8 word), none], [none, some (.utf8 rain)], [some (.utf8 "z"), some (.utf8 tail)]]

public def run : IO Unit := do
  let ordinals := #[0, 1, 2]
  refused "ambiguous repeated physical leaf" (prepare {} fixture #[0, 1, 1]) .duplicateOrdinal
  refused "first selected field must be the signed predicate" (prepare {} fixture #[1, 0, 2]) .predicateKind
  let measured ← accepted "all groups and leaves" (prepare {} fixture ordinals)
  let prep := measured.preparationWork
  refused "aggregate preparation cap stops before selected body reads"
    (prepare { maxPreparationWork := prep - 1 } fixture ordinals) (.preparationLimit (prep - 1) prep)
  let prepared ← accepted "exact aggregate preparation cap"
    (prepare { maxPreparationWork := prep } fixture ordinals)
  let uncapped ← accepted "measure ordered selective read" (prepared.run {} .gt 0 permuted)
  let work := uncapped.work
  let result ← accepted "exact aggregate work and leaf-window caps"
    (prepared.run { maxWork := work, maxWindows := 6 } .gt 0 permuted)
  require "every selected schedule spends its own window allowance"
    (result.work == work && result.windows == 6)
  require "original footer group order" (result.groups.map Visit.ordinal == [0, 1, 2])
  require "retained windows are group-relative absolute row intervals"
    ((result.groups.map fun group => group.windows.map fun window => (window.offset, window.length)) ==
      [[(4, 4)], [], [(4, 4)]])
  require "actual body callbacks follow each leaf's original cuts"
    (result.groups.map Visit.decodedPages == [[[[1], [1, 2], [1, 2]]], [], [[[1], [1, 2], [1, 2]]]])
  let rows := Logical.collectRows result.stream
  require "permuted output excludes predicate and retains both kinds of nullable cells"
    (decide (rows = .ok ([("extra", .utf8), ("text", .utf8)], textRows, .eos)))
  require "rows and EOS agree with the ordinary checked whole-file query"
    (decide (rows = Logical.collectRows (prepared.reference .gt 0 permuted)))
  refused "no reset across footer groups or selected leaves"
    (prepared.run { maxWork := work - 1, maxWindows := 6 } .gt 0 permuted) (.queryLimit (work - 1) work)
  refused "window cap charges all leaves before reads"
    (prepared.run { maxWork := work, maxWindows := 5 } .gt 0 permuted) (.windowLimit 5 6)
  let damaged := Bytes.ofList (fixture.toList.set 1640 0xff)
  refused "corruption in added leaf of the excluded group fails preparation"
    (prepare {} damaged #[0, 2, 1]) (.source (.column 1 1 2 (.utf8 (.invalidText 1 7))))
  IO.println s!"Mixed Parquet selective leaves: ten body callbacks, EOS, {prep} preparation and {work} query units"

end Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Query.Leaves.Tests
