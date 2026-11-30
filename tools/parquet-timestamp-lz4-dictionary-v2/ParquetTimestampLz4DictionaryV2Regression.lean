module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Defs

open Silmaril Silmaril.Formats
open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary
open Silmaril.Numeric.Timestamp (TickUnit Ticks)

private def literalRows : List (List (Option Int)) :=
  let low := -(2^63)
  let high := 2^63 - 1
  [(List.replicate 3 [some low, none, some (-1), some high, some (-1), none, some 0, some 1]).flatten,
   (List.replicate 3 [some high, some 5, none, some low, some 5, none, some 8, some (-7)]).flatten]

private def input (directory : System.FilePath) (name : String) : IO Bytes :=
  (IO.FS.readBinFile (directory / (name ++ ".parquet"))).map (⟨·⟩)

private def rows (directory : System.FilePath) (name : String) : IO (List (List (Option Int))) := do
  let text ← IO.FS.readFile (directory / (name ++ ".rows"))
  if text.isEmpty then return []
  else
    (text.splitOn "\n").mapM fun line => (line.splitOn ",").mapM fun word =>
      if word == "null" then pure none
      else match word.toInt? with
      | some value => pure (some value)
      | none => throw (IO.userError s!"invalid independent tick {word}")

private def require {α ε : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError s!"{repr cause}")

private def assertThat (label : String) (test : Bool) : IO Unit :=
  unless test do throw (IO.userError label)

private def reject {α ε : Type} [Repr ε] [DecidableEq ε]
    (label : String) (wanted : ε) (result : Except ε α) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: unexpected success")
  | .error actual =>
    assertThat s!"{label}: expected {repr wanted}, got {repr actual}" (decide (wanted = actual))

private def checkBinding (name : String) (unit : TickUnit) (zone : Option String)
    (binding : Arrow.TimestampBatch.Binding) : IO Unit :=
  assertThat s!"{name}: selected descriptor differed"
    (binding.name == "ticks" && binding.nullable && binding.metadata.unit == unit &&
      binding.metadata.timezone == zone)

private def observations (pages : List Leaf.Dictionary.DataPage) : List (Int × Bool) :=
  pages.filterMap fun page =>
    match page.frame.value.kind with
    | .dataV2 header => some (header.encoding, header.isCompressed)
    | _ => none

private def checkSuccess (directory : System.FilePath) (name : String) (unit : TickUnit)
    (zone : Option String) (groups : List (List (Option Int)))
    (profiles : List (List (Int × Bool))) (save : Bool) : IO Unit := do
  let wire ← input directory name
  let selection ← require (V2.openLeaf {} wire 2)
  let bound := selection.val
  assertThat s!"{name}: selected snapshot, leaf or group count differed"
    (decide (bound.snapshot.bytes = wire) && bound.ordinal == 2 && bound.snapshot.groupCount == groups.length)
  for ((ticks, profile), index) in (groups.zip profiles).zipIdx do
    let checked ← require (V2.checkGroup {} {} selection index)
    assertThat s!"{name}: group {index} did not retain original V2 tags and flags"
      (checked.chunk.column.metadata.codec == 7 && observations checked.data == profile)
    let slots ← require (V2.readGroup {} {} selection index)
    assertThat s!"{name}: group {index} ticks or nulls differed" (slots.map (Option.map Ticks.ticks) == ticks)
  let ⟨schema, trace⟩ ← require (V2.readAll {} {} {} wire 2)
  if present : 0 < schema.width then
    let column := ⟨0, present⟩
    checkBinding name unit zone (Leaf.Events.ToIpc.bindingAt schema column)
    assertThat s!"{name}: Events observations or EOS differed"
      (schema.width == 1 && decide (trace.termination = .eos) &&
        (Leaf.Events.ToIpc.batchesAt trace column).map Arrow.TimestampBatch.Writer.tickCounts == groups)
  else throw (IO.userError s!"{name}: missing Events field")
  let stream ← require (V2.convert {} {} {} wire 2)
  let readback ← require (Arrow.TimestampStream.read {} stream)
  checkBinding name unit zone readback.binding
  assertThat s!"{name}: IPC observations differed"
    (readback.batches.map Arrow.TimestampBatch.Writer.tickCounts == groups)
  if save then IO.FS.writeBinFile (directory / (name ++ ".arrows")) stream.toByteArray

private def checkLate (directory : System.FilePath) (name : String) (earlier : List (List (Option Int)))
    (cause : Leaf.Error) (limits : V2.Limits := {}) : IO Unit := do
  let wire ← input directory name
  let selection ← require (V2.openLeaf {} wire 2)
  reject name cause (V2.readGroup limits {} selection 1)
  let expectedError : Leaf.Events.Error := .groupFailure 1 cause
  let ⟨schema, trace⟩ ← require (V2.readAll {} limits {} wire 2)
  if present : 0 < schema.width then
    assertThat s!"{name}: original failure or complete prefix differed"
      (decide (trace.termination = .readError expectedError) &&
        (Leaf.Events.ToIpc.batchesAt trace ⟨0, present⟩).map Arrow.TimestampBatch.Writer.tickCounts == earlier)
  else throw (IO.userError s!"{name}: missing Events field")
  reject name (.source expectedError) (V2.convert limits {} {ipc.batches := 0} wire 2)

private def indexError (offset : Nat) (cause : Parquet.DictionaryIndex.Error) : Leaf.Error :=
  .dictionaryPage 1 offset (.references cause)

private def framingError (offset : Nat) (cause : Parquet.Page.HeaderError) : Leaf.Error :=
  .framingPage 1 offset (.header cause)

private def literalProfile : List (List (Int × Bool)) := [[(8, false)], [(8, false)]]

private def checkFull (directory : System.FilePath) (evidence : List String) : IO Unit := do
  let [some literal, some compressed, some second, some fallback, some declared, some computed, some entries,
       some dictionary, some dictionaryBytes, some expanded, some indexBytes, some indexCount,
       some v1Offset, some v2Offset] :=
    evidence.map String.toNat? | throw (IO.userError "invalid independent V2 frame observations")
  let literalTicks ← rows directory "literal"
  let compressedTicks ← rows directory "compressed"
  let fallbackTicks ← rows directory "fallback"
  let first := literalTicks.take 1
  let compressedPrefix := compressedTicks.take 1
  let compressedProfile := [[(8, true)], [(8, true), (8, true), (8, true)]]
  assertThat "literal producer changed signed or nullable observations" (literalTicks == literalRows)
  checkSuccess directory "literal" .microsecond (some "UTC") literalTicks literalProfile true
  checkSuccess directory "compressed" .nanosecond none compressedTicks compressedProfile true
  checkSuccess directory "header_omitted_true" .nanosecond none compressedTicks compressedProfile true
  checkSuccess directory "fallback" .millisecond (some "UTC") fallbackTicks
    [[(8, true), (0, true), (0, false)], [(8, true), (0, false), (0, true)]] true
  checkSuccess directory "schema_only" .microsecond (some "UTC") [] [] true
  checkLate directory "header_nulls_invalid" first (framingError literal .invalidV2Counts)
  checkLate directory "header_nulls_mismatch" first (indexError literal (.page (.levels .presentCountMismatch)))
  checkLate directory "header_rows_mismatch" first (indexError literal (.page .invalidRowCount))
  checkLate directory "header_level_extent" first (framingError literal .invalidV2Lengths)
  checkLate directory "header_repetition" first (indexError literal (.page (.levels .unexpectedRepetitionSection)))
  checkLate directory "header_flag_type" first (framingError literal (.fieldType 7 (.payload .i32)))
  checkLate directory "header_false_on_compressed" compressedPrefix (framingError compressed .invalidV2Lengths)
  checkLate directory "header_true_on_literal" first (indexError literal (.page (.payload .outputSizeMismatch)))
  checkLate directory "header_expanded_extent" compressedPrefix (indexError compressed (.page (.payload .outputSizeMismatch)))
  checkLate directory "body_bad_definition_run" first (indexError literal (.page (.levels (.hybrid .invalidRunLength))))
  checkLate directory "body_definition_crc" first (.dictionaryPage 1 literal (.checksumFailure
    (.mismatch declared.toUInt32 computed.toUInt32)))
  checkLate directory "body_index_oob" first (indexError literal (.outOfBounds entries))
  checkLate directory "page_return_to_dictionary" (fallbackTicks.take 1)
    (.dictionaryPage 3 fallback .dictionaryAfterFallback)
  checkLate directory "compressed" compressedPrefix (.dictionaryExpandedChunkLimit (expanded - 1) expanded)
    {maxExpandedChunkBytes := expanded - 1}
  checkLate directory "compressed" compressedPrefix (.dictionaryPage 2 second
    (.indexChunkByteLimit (indexBytes - 1) indexBytes)) {indexBudget := ⟨indexCount * 3, indexBytes * 2 - 1⟩}
  checkLate directory "compressed" compressedPrefix (.dictionaryPage 2 second
    (.indexChunkValueLimit (indexCount - 1) indexCount)) {indexBudget := ⟨indexCount * 2 - 1, indexBytes * 3⟩}
  let source ← require (V2.openLeaf {} (← input directory "compressed") 2)
  discard (require (V2.readGroup {maxExpandedChunkBytes := expanded, indexBudget := ⟨indexCount * 3, indexBytes * 3⟩}
    {} source 1))
  let literalBound ← require (V2.openLeaf {} (← input directory "literal") 2)
  reject "dictionary entry cap" (.dictionaryPage 0 dictionary .entryLimit)
    (V2.readGroup {dictionary.maxEntries := entries - 1} {} literalBound 1)
  reject "dictionary expanded byte cap" (.dictionaryPage 0 dictionary (.payload .outputLimit))
    (V2.readGroup {dictionary.maxDictionaryBytes := dictionaryBytes - 1} {} literalBound 1)
  let v1 ← input directory "v1"
  let v1IPC ← require (V1.convert {} {} {} v1 2)
  let v1Read ← require (Arrow.TimestampStream.read {} v1IPC)
  assertThat "V1 lost original nullable ticks"
    (v1Read.batches.map Arrow.TimestampBatch.Writer.tickCounts == literalTicks)
  reject "V1 refused by V2" (.source (.groupFailure 0 (.dictionaryPage 1 v1Offset (.parameters .unsupportedPage))))
    (V2.convert {} {} {} v1 2)
  reject "V2 refused by V1" (.source (.groupFailure 0 (.dictionaryPage 1 v2Offset (.parameters .unsupportedPage))))
    (V1.convert {} {} {} (← input directory "literal") 2)
  reject "required" (.source (.openFailure .schemaLevels)) (V2.convert {} {} {} (← input directory "required") 2)
  let legacy ← input directory "converted_only"
  discard (require (Leaf.openLeafWith .allowConvertedOnly {} legacy 2))
  reject "converted-only" (.source (.openFailure (.annotation (.missingField 10))))
    (V2.convert {} {} {} legacy 2)
  IO.println "3 genuine V2 carriers, omitted-flag and schema-only positives, 17 typed source refusals and 5 bounds passed"

public def main (args : List String) : IO Unit := do
  match args with
  | directory :: evidence => checkFull directory evidence
  | [] =>
    let directory : System.FilePath := "tools/parquet-timestamp-lz4-dictionary-v2"
    checkSuccess directory "literal" .microsecond (some "UTC") literalRows literalProfile false
    checkLate directory "header_nulls_invalid" (literalRows.take 1) (framingError 393 .invalidV2Counts)
    IO.println "Nullable TIMESTAMP LZ4_RAW V2 dictionary native regression passed"
