module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Int32.Pruning.Defs

namespace Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Tests

open Silmaril.Formats Silmaril.Relational
open Arrow.Dictionary.Stream.Mixed

private abbrev Cause := Values.Replacement.Error

private def original : ByteArray :=
  include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-value-replacements-advertised.arrows"

private def companion : Bytes :=
  ⟨include_bytes "../../../../../../tests/formats/arrow-ipc/dictionary/mixed-dictionary-logical-events.parquet"⟩

private def ipc (input : ByteArray) : Stream Cause :=
  let wire := (KBytes.leaf input.size (KBytes.leVal input.data.toList)).canon 4096
  ofIpc (Values.Events.ofReplacement (Values.Replacement.read {} wire))

private def parquet (limits : FlatProjection.Events.Limits := {}) : Stream Cause :=
  readParquet limits companion #[0, 1, 2, 3]

private def reordered (schema : Schema) : Scan.Projection schema :=
  if within : 3 < schema.width then
    Scan.Projection.ofArray #[⟨3, within⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨3, within⟩]
  else Scan.Projection.id schema

private def withoutAmount (schema : Schema) : Scan.Projection schema :=
  if within : 3 < schema.width then
    Scan.Projection.ofArray #[⟨3, within⟩, ⟨0, by omega⟩, ⟨3, within⟩]
  else Scan.Projection.id schema

private def require (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def batches (source : Stream Cause) : IO (List Nat) :=
  match source with
  | .ok ⟨_, trace⟩ => pure (trace.batches.map (·.rowCount))
  | .error cause => throw (IO.userError s!"opening logical events: {repr cause}")

private def observe (source : Stream Cause) :
    IO (List (String × Arrow.FieldType) × List Arrow.Row × Arrow.Events.Termination (Error Cause)) := do
  match collectRows source with
  | .ok result => pure result
  | .error cause => throw (IO.userError s!"collecting logical events: {repr cause}")

private def pruningSelection (schema : Schema) : Scan.Projection schema :=
  if within : 1 < schema.width then
    Scan.Projection.ofArray #[⟨1, within⟩, ⟨0, by omega⟩, ⟨1, within⟩]
  else Scan.Projection.id schema

private def admitted (limits : FlatProjection.Events.Limits) (input : Bytes) (ordinals : Array Nat) :
    IO (Int32Pruning.Checked limits input ordinals 2) :=
  match Int32Pruning.validate limits input ordinals 2 with
  | .ok checked => pure checked
  | .error cause => throw (IO.userError s!"validating mixed INT32 bounds: {repr cause}")

private def pruningRegression : IO Unit := do
  -- Amount is physical leaf 1 and logical predicate position 2.
  let ordinals := #[0, 3, 1, 2]
  let checked ← admitted {} companion ordinals
  require "validation decodes all groups with usable amount bounds"
    (checked.validatedGroups == [0, 1, 2])
  require "the negative-amount query omits group zero and keeps footer order"
    (checked.retainedGroups .lt 0 == [1, 2])
  let pruned : Stream Cause := checked.scan .lt 0 pruningSelection
  let reference : Stream Cause := scanInt32 (readParquet {} companion ordinals) ⟨2, .lt, 0⟩ pruningSelection
  let prunedCuts ← batches pruned
  let fullCuts ← batches reference
  let narrow ← observe pruned
  let wide ← observe reference
  let kept : List Arrow.Row := [[none, some (.utf8 "old"), none], [none, some (.utf8 "next"), none]]
  require "two retained groups decode during the query, after three admission reads"
    (prunedCuts == [1, 1] && fullCuts == [0, 1, 1])
  require "certified skipping preserves nullable ordered rows while dropping the predicate column"
    (narrow == wide && narrow == ([("name", .utf8), ("label", .utf8), ("name", .utf8)], kept, .eos))

  -- The synthetic footer edit marks the last group's upper amount bound inexact.
  let ignored : Bytes := ⟨companion.data.set! 1473 0x12⟩
  let constrained : FlatProjection.Events.Limits := { primitive.column.column.maxRows := 3 }
  let missing ← admitted constrained ignored ordinals
  require "ineligible bounds bypass admission but never authorize a skip"
    (checked.retainedGroups .lt (-10) == [1] && missing.validatedGroups == [0, 1] &&
      missing.retainedGroups .lt (-10) == [1, 2])
  let refused ← observe (missing.scan .lt (-10) pruningSelection)
  let original ← observe (scanInt32 (readParquet constrained ignored ordinals) ⟨2, .lt, -10⟩ pruningSelection)
  require "a retained group error keeps its footer ordinal and original completed prefix"
    (refused == original && refused == (wide.1, kept.take 1, .readError (.parquet (.groupRowLimit 2 3 5))))

  let lying : Bytes := ⟨(companion.data.set! 872 8).set! 878 8⟩
  require "admission refuses a falsely excluding amount interval"
    (match Int32Pruning.validate {} lying ordinals 2 with
     | .error (.boundsViolation 0 bounds) => bounds.lower == 8 && bounds.upper == 8
     | _ => false)
  let broken : Bytes := ⟨companion.data.set! 4 0⟩
  require "admission checks the selected UTF-8 page even when the predicate would skip it"
    (match Int32Pruning.validate {} broken ordinals 2 with
     | .error (.source (.column 0 0 0 _)) => true
     | _ => false)
  IO.println "Arrow and Parquet Events: checked mixed INT32 bounds, skipped groups and retained failure passed"

public def run : IO Unit := do
  let source := ipc original
  let other := parquet
  let ipcCuts ← batches source
  let parquetCuts ← batches other
  require "original IPC batches and Parquet groups have different cuts"
    (ipcCuts == [4, 2, 2, 2, 1] && parquetCuts == [3, 3, 5])
  let full ← observe source
  let converted ← observe other
  require "checked readers agree on logical names, tagged nullable rows and EOS"
    (full == converted && full.2.1.length == 11 && full.2.2 == .eos)
  require "null base lookup and null index produce equal amount cells"
    ((full.2.1[1]?.map (·[1]?)) == some (some none) &&
     (full.2.1[2]?.map (·[1]?)) == some (some none))

  let selectedIpc ← observe (project source reordered)
  let selectedParquet ← observe (project other reordered)
  let projectedRows := full.2.1.map fun row =>
    [row[3]?.join, row[1]?.join, row[0]?.join, row[3]?.join]
  require "reordered and repeated selection agrees with projecting collected rows"
    (selectedIpc == selectedParquet && selectedIpc.1 ==
      [("name", .utf8), ("amount", .int32), ("label", .utf8), ("name", .utf8)] &&
      selectedIpc.2.1 == projectedRows && selectedIpc.2.2 == .eos)
  let zero ← observe (project other (fun _ => Scan.Projection.ofArray #[]))
  require "zero columns retain all eleven rows" (zero == ([], List.replicate 11 [], .eos))

  -- A labeled test mutation changes the UInt8 slot in the record after a shrink.
  let retired := ipc { data := original.data.set! 1728 2 }
  let shortGroups := parquet { primitive.column.column.maxRows := 3 }
  let failedIpc ← observe (project retired reordered)
  let failedParquet ← observe (project shortGroups reordered)
  require "projected IPC prefix preserves the retired slot error and original frame location"
    (failedIpc.2.1 == projectedRows.take 4 &&
      failedIpc.2.2 == .readError (.ipc (.reading 4 1392 (.mixed (.index 1 0 (.outOfBounds 0 2 2))))))
  require "projected Parquet prefix preserves its own group error after six rows"
    (failedParquet.2.1 == projectedRows.take 6 &&
      failedParquet.2.2 == .readError (.parquet (.groupRowLimit 2 3 5)))
  let refused := parquet { primitive.column.maxFileBytes := 0 }
  require "projection preserves an opening error without a schema"
    (match collectRows (project refused reordered) with
     | .error (.parquet (.fileByteLimit 0 actual)) => actual == companion.length
     | _ => false)
  let positive : Snapshot.FlatInt32.Pruning.Query := ⟨1, .gt, 0⟩
  let filteredIpc ← observe (scanInt32 source positive withoutAmount)
  let filteredParquet ← observe (scanInt32 other positive withoutAmount)
  let kept : List Arrow.Row :=
    [[none, some (.utf8 "α"), none],
     [some (.utf8 "old"), none, some (.utf8 "old")],
     [none, some (.utf8 ""), none]]
  require "signed Int32 filter drops negative amounts and both routes to null before projection"
    (filteredIpc == filteredParquet &&
     filteredIpc == ([("name", .utf8), ("label", .utf8), ("name", .utf8)], kept, .eos))
  let countOnly ← observe (scanInt32 other positive (fun _ => Scan.Projection.ofArray #[]))
  require "filter still sees amount with no output columns" (countOnly == ([], [[], [], []], .eos))

  let filteredRetired ← observe (scanInt32 retired positive withoutAmount)
  let filteredShort ← observe (scanInt32 shortGroups positive withoutAmount)
  require "filter preserves the IPC first refusal with its filtered completed prefix"
    (filteredRetired == (filteredIpc.1, kept.take 1, failedIpc.2.2))
  require "filter preserves the Parquet first refusal with its filtered completed prefix"
    (filteredShort == (filteredIpc.1, kept.take 2, failedParquet.2.2))
  let onUtf8 ← observe (scanInt32 other { positive with column := 0 } withoutAmount)
  require "an Int32 comparison at a UTF-8 position is unknown" (onUtf8 == (filteredIpc.1, [], .eos))
  require "filter preserves the opening error"
    (match collectRows (scanInt32 refused positive withoutAmount) with
     | .error (.parquet (.fileByteLimit 0 actual)) => actual == companion.length
     | _ => false)
  IO.println "Arrow dictionary IPC and Parquet Events: nullable Int32 filter, projection and source outcomes passed"
  IO.println "Arrow dictionary IPC and Parquet Events: reordered nullable rows, distinct cuts and errors passed"
  pruningRegression

end Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Tests
