module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Defs

open Silmaril Silmaril.Formats
open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1
open Silmaril.Numeric.Timestamp (TickUnit Ticks)

private def expected : List (List (Option Int)) :=
  let low := -(2^63)
  let high := 2^63 - 1
  [(List.replicate 3 [some low, none, some (-1), some high, some (-1), none, some 0, some 1]).flatten,
   (List.replicate 3 [some high, some 5, none, some low, some 5, none, some 8, some (-7)]).flatten]

private def input (directory : System.FilePath) (name : String) : IO Bytes :=
  (IO.FS.readBinFile (directory / (name ++ ".parquet"))).map (⟨·⟩)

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

private def checkSuccess (directory : System.FilePath) (name : String) (unit : TickUnit)
    (zone : Option String) (groups : List (List (Option Int))) (tags : List Int) (save : Bool) : IO Unit := do
  let wire ← input directory name
  let selection ← require (openLeaf {} wire 2)
  let bound := selection.val
  assertThat s!"{name}: selected snapshot, leaf or group count differed"
    (decide (bound.snapshot.bytes = wire) && bound.ordinal == 2 && bound.snapshot.groupCount == groups.length)
  for (ticks, index) in groups.zipIdx do
    let checked ← require (checkGroup {} {} selection index)
    assertThat s!"{name}: group {index} did not select the original codec and encoding sequence"
      (checked.chunk.column.metadata.codec == 7 && checked.data.map (·.params.encoding) == tags)
    let slots ← require (readGroup {} {} selection index)
    assertThat s!"{name}: group {index} ticks or nulls differed" (slots.map (Option.map Ticks.ticks) == ticks)
  let ⟨schema, trace⟩ ← require (readAll {} {} {} wire 2)
  if present : 0 < schema.width then
    let column := ⟨0, present⟩
    checkBinding name unit zone (Leaf.Events.ToIpc.bindingAt schema column)
    assertThat s!"{name}: Events observations or EOS differed"
      (schema.width == 1 && decide (trace.termination = .eos) &&
        (Leaf.Events.ToIpc.batchesAt trace column).map Arrow.TimestampBatch.Writer.tickCounts == groups)
  else throw (IO.userError s!"{name}: missing Events field")
  let stream ← require (convert {} {} {} wire 2)
  let readback ← require (Arrow.TimestampStream.read {} stream)
  checkBinding name unit zone readback.binding
  assertThat s!"{name}: IPC observations differed"
    (readback.batches.map Arrow.TimestampBatch.Writer.tickCounts == groups)
  if save then IO.FS.writeBinFile (directory / (name ++ ".arrows")) stream.toByteArray

private def checkLate (directory : System.FilePath) (name : String) (cause : Leaf.Error)
    (limits : Limits := {}) : IO Unit := do
  let wire ← input directory name
  let selection ← require (openLeaf {} wire 2)
  reject name cause (readGroup limits {} selection 1)
  let expectedError : Leaf.Events.Error := .groupFailure 1 cause
  let ⟨schema, trace⟩ ← require (readAll {} limits {} wire 2)
  if present : 0 < schema.width then
    assertThat s!"{name}: original failure or complete prefix differed"
      (decide (trace.termination = .readError expectedError) &&
        (Leaf.Events.ToIpc.batchesAt trace ⟨0, present⟩).map Arrow.TimestampBatch.Writer.tickCounts == expected.take 1)
  else throw (IO.userError s!"{name}: missing Events field")
  reject name (.source expectedError) (convert limits {} {ipc.batches := 0} wire 2)

private def indexError (offset : Nat) (cause : Parquet.DictionaryIndex.Error) : Leaf.Error :=
  .dictionaryPage 1 offset (.references cause)

private def checkFull (directory : System.FilePath) (evidence : List String) : IO Unit := do
  let [some dictionary, some references, some secondDictionary, some returning, some entries,
       some declared, some computed, some expanded, some dictionaryBytes, some firstV2] :=
    evidence.map String.toNat? | throw (IO.userError "invalid independent dictionary evidence")
  for (suffix, unit) in [("ms", TickUnit.millisecond), ("us", .microsecond), ("ns", .nanosecond)] do
    for zone in [none, some "UTC"] do
      checkSuccess directory s!"dictionary_{suffix}_{zone.getD "local"}" unit zone expected [8] true
  checkSuccess directory "fallback" .microsecond (some "UTC") expected [8, 0, 0] true
  checkSuccess directory "schema_only" .microsecond (some "UTC") [] [] true
  checkLate directory "index_oob" (indexError references (.outOfBounds entries))
  checkLate directory "index_width" (indexError references (.hybrid .invalidWidth))
  checkLate directory "dictionary_crc" (.dictionaryPage 0 dictionary (.checksumFailure
    (.mismatch declared.toUInt32 computed.toUInt32)))
  checkLate directory "dictionary_legacy_tag" (.dictionaryPage 0 dictionary (.encoding 2))
  checkLate directory "second_dictionary" (.dictionaryPage 2 secondDictionary .misplacedDictionary)
  checkLate directory "return_to_dictionary" (.dictionaryPage 3 returning .dictionaryAfterFallback)
  checkLate directory "undeclared_plain" .chunkEncoding
  let wire ← input directory "fallback"
  let selection ← require (openLeaf {} wire 2)
  reject "cumulative expansion" (.dictionaryExpandedChunkLimit (expanded - 1) expanded)
    (readGroup {maxExpandedChunkBytes := expanded - 1} {} selection 1)
  discard (require (readGroup {maxExpandedChunkBytes := expanded} {} selection 1))
  reject "dictionary entry cap" (.dictionaryPage 0 dictionary .entryLimit)
    (readGroup {dictionary.maxEntries := entries - 1} {} selection 1)
  reject "dictionary expanded byte cap" (.dictionaryPage 0 dictionary (.payload .outputLimit))
    (readGroup {dictionary.maxDictionaryBytes := dictionaryBytes - 1} {} selection 1)
  reject "codec 7 PLAIN-only predecessor" .chunkEncoding (Leaf.Lz4Raw.readGroup {} selection 1)
  reject "Snappy predecessor" (.chunkCodec 7)
    (Leaf.Fallback.Snappy.readGroup {} {} selection.val 1)
  reject "V2" (.source (.groupFailure 0 (.dictionaryPage 1 firstV2 (.parameters .unsupportedPage))))
    (convert {} {} {} (← input directory "v2") 2)
  reject "other codec" (.source (.groupFailure 0 (.chunkCodec 1)))
    (convert {} {} {} (← input directory "snappy") 2)
  reject "required" (.source (.openFailure .schemaLevels))
    (convert {} {} {} (← input directory "required") 2)
  let legacyWire ← input directory "converted_only"
  discard (require (Leaf.openLeafWith .allowConvertedOnly {} legacyWire 2))
  reject "converted-only" (.source (.openFailure (.annotation (.missingField 10))))
    (convert {} {} {} legacyWire 2)
  IO.println "7 native codec-7 V1 carriers, schema-only IPC, 11 typed source refusals and 3 bound controls passed"

public def main (args : List String) : IO Unit := do
  match args with
  | directory :: evidence => checkFull directory evidence
  | [] =>
    let directory : System.FilePath := "tools/parquet-timestamp-lz4-dictionary"
    checkSuccess directory "fallback" .microsecond (some "UTC") expected [8, 0, 0] false
    checkLate directory "index_oob" (indexError 597 (.outOfBounds 5))
    IO.println "Nullable TIMESTAMP LZ4_RAW dictionary and fallback native regression passed"
