module

import Batteries.Data.Except
import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Parquet.FlatProjection.Events.RowWindow.Defs
import Silmaril.Formats.Parquet.Plain.ByteArray.Utf8.Window.Defs

namespace Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Tests

open Arrow.RowSlice (Window)
open Silmaril.Formats.Parquet.Plain.ByteArray

private def fixture : Bytes :=
  ⟨include_bytes "../../../../../../data/parquet-mixed-row-window/mixed-v1.parquet"⟩

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def accepted {ε α : Type} [Repr ε] (label : String) (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError s!"{label}: {repr cause}")

private def refused {ε α : Type} [Repr ε] [DecidableEq ε] (label : String) (result : Except ε α)
    (expected : ε) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: unexpected success")
  | .error cause => require s!"{label}: {repr cause}" (decide (cause = expected))

public def run : IO Unit := do
  let text ← accepted "annotated UTF-8" (Utf8.openFile {} fixture "text" .optional)
  let number ← accepted "predicate column"
    (bindColumn text.physical.snapshot ⟨"number", .int32, .optional⟩)
  let predicate ← accepted "signed predicate certificate" (ColumnIndex.Signed.Pruning.prepare {} number 0)
  let windows := FlatProjection.Events.RowWindow.retainedWindows predicate .gt 0
  let [window] := windows | throw (IO.userError "expected exactly one retained window")
  require "retained original coordinates" (window.offset == 4 && window.length == 4)

  let plan ← accepted "strict UTF-8 preparation" (Utf8.Window.prepare text {} 0)
  let ints ← accepted "Int32 preparation"
    (prepare number {} Plain.ByteArray.File.policy (ColumnIndex.Signed.decodePage ({} : ColumnIndex.Signed.Limits).scalar .optional) 0)
  let starts := fun (pages : List OffsetIndex.Entry) => pages.map (·.location.firstRow)
  require "independent physical page cuts" (starts plan.pages == [0, 2, 6, 8] && starts ints.pages == [0, 4, 8])
  let [output] ← accepted "UTF-8 at exact work cap" (plan.read { maxWork := 391 } windows)
    | throw (IO.userError "expected one UTF-8 window")
  let [input] ← accepted "Int32 selective window" (ints.read {} windows)
    | throw (IO.userError "expected one Int32 window")
  require "two original UTF-8 bodies decoded out of four" (output.decodedPages == [1, 2])
  require "one original Int32 body decoded out of three" (input.decodedPages == [1])

  let texts ← accepted "ordinary UTF-8 reader" (text.readGroup {} 0)
  let numbers ← accepted "ordinary Int32 reader" (ColumnIndex.Signed.readFull {} number 0)
  require "ordered nullable slots match the complete readers"
    (output.slots == window.select texts && input.slots == window.select numbers)
  require "present, absent, and Unicode values survive the crossed cut"
    (output.slots.take 3 == [none, some "later", some (String.ofList (List.replicate 20 '雪'))] &&
      input.slots == [some 3, none, some 7, some 8])

  refused "one under the cumulative cap" (plan.read { maxWork := 781 } (windows ++ windows))
    (.workLimit 781 782)
  let repeated ← accepted "same windows at the exact cumulative cap"
    (plan.read { maxWork := 782 } (windows ++ windows))
  require "repeated windows pay for both runs of the callback" (decide (repeated = [output, output]))
  let empty ← accepted "empty interval at group end" (plan.read { maxWork := 5 } [⟨12, 0⟩])
  require "empty window schedules zero body decodes" (decide (empty = [⟨[], []⟩]))
  refused "window boundary" (plan.read {} [⟨12, 1⟩]) (.bounds 0 12 13 12)

  -- This byte starts the first PLAIN string in the omitted UTF-8 page [8,12).
  let damaged := Bytes.ofList (fixture.toList.set 482 0xff)
  let invalid ← accepted "snapshot with one corrupt body" (Utf8.openFile {} damaged "text" .optional)
  refused "ordinary UTF-8 still rejects the original slot" (invalid.readGroup {} 0) (.invalidText 0 8)
  refused "preparation refuses an invalid string on an omitted page" (Utf8.Window.prepare invalid {} 0)
    (.source (.page 0 1 "text" 3 453 (.decode (.invalidText 0))))
  IO.println "Selective Parquet windows: original Int32 and UTF-8 body counts, nullable slices and full admission passed"

end Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Tests
