module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.Defs

open Silmaril Silmaril.Formats
open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required
open Silmaril.Numeric.Timestamp (TickUnit Ticks)

private def expected : List (List (Option Int)) :=
  let low := -(2^63)
  let high := 2^63 - 1
  [(List.replicate 3 [some low, some (-1), some high, some 0, some (-1), some 1, some 0, some 1]).flatten,
   (List.replicate 3 [some high, some 5, some low, some (-7), some 5, some 8, some 8, some (-7)]).flatten]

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
    (binding.name == "ticks" && !binding.nullable && binding.metadata.unit == unit &&
      binding.metadata.timezone == zone)

private def checkSuccess (directory : System.FilePath) (name : String) (unit : TickUnit)
    (zone : Option String) (groups : List (List (Option Int))) (tags : List Int) (save : Bool) : IO Unit := do
  let wire ← input directory name
  let selection ← require (openLeaf {} wire 2)
  let bound := selection.val
  assertThat s!"{name}: selected snapshot, leaf or group count differed"
    (decide (bound.snapshot.bytes = wire) && bound.ordinal == 2 && bound.snapshot.groupCount == groups.length &&
      decide (bound.levels = ⟨0, 0⟩) && decide (bound.binding.leaf.repetition = some .required))
  for (ticks, index) in groups.zipIdx do
    let checked ← require (checkGroup {} {} selection index)
    assertThat s!"{name}: group {index} did not select the original codec and encoding sequence"
      (checked.chunk.column.metadata.codec == 7 && checked.data.map (·.params.encoding) == tags)
    let slots ← require (readGroup {} {} selection index)
    assertThat s!"{name}: group {index} signed ticks differed" (slots.map (Option.map Ticks.ticks) == ticks)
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

private def checkFull (directory : System.FilePath) (evidence : List String) : IO Unit := do
  let [some dictionary, some references, some firstPlain, some finalPlain,
       some entries, some dictionaryBytes, some stored, some expanded,
       some referenceCRC, some referenceActual, some dictionaryCRC, some dictionaryActual,
       some firstV2, some secondReference, some firstBytes, some secondBytes,
       some firstCount, some secondCount, some totalIndexBytes] :=
    evidence.map String.toNat? | throw (IO.userError "invalid independent dictionary evidence")
  for (suffix, unit) in [("ms", TickUnit.millisecond), ("us", .microsecond), ("ns", .nanosecond)] do
    for zone in [none, some "UTC"] do
      checkSuccess directory s!"dictionary_{suffix}_{zone.getD "local"}" unit zone expected [8] true
  checkSuccess directory "fallback" .microsecond (some "UTC") expected [8, 0, 0] true
  checkSuccess directory "multiple_references" .microsecond (some "UTC") expected [8, 8, 8] true
  checkSuccess directory "schema_only" .microsecond (some "UTC") [] [] true
  let referenceError := Leaf.Error.dictionaryPage 1 references
  let dictionaryError := Leaf.Error.dictionaryPage 0 dictionary
  let badIndex := referenceError (.references (.outOfBounds entries))
  let badLevelTag := referenceError (.parameters (.scalar .unsupportedLevelEncoding))
  checkLate directory "index_oob" badIndex
  checkLate directory "two_payload_failures" badIndex
  checkLate directory "reference_count" (referenceError (.references (.hybrid .countMismatch)))
  checkLate directory "reference_levels" (referenceError (.references (.hybrid .invalidRunLength)))
  checkLate directory "plain_levels" (.dictionaryPage 2 firstPlain (.plain (.plain .trailingBytes)))
  checkLate directory "definition_tag" badLevelTag
  checkLate directory "repetition_tag" badLevelTag
  checkLate directory "reference_crc"
    (referenceError (.checksumFailure (.mismatch referenceCRC.toUInt32 referenceActual.toUInt32)))
  checkLate directory "dictionary_crc"
    (dictionaryError (.checksumFailure (.mismatch dictionaryCRC.toUInt32 dictionaryActual.toUInt32)))
  checkLate directory "row_count" (.rowCount 24 25)
  checkLate directory "chunk_count" (.chunkCount 24 25)
  checkLate directory "return_to_dictionary" (.dictionaryPage 3 finalPlain .dictionaryAfterFallback)
  checkLate directory "raw_tail" (referenceError (.references (.page (.payload (.malformed .lz4Raw)))))
  checkLate directory "bad_header" (.framingPage 2 firstPlain (.header (.negativeField 2)))
  let wire ← input directory "fallback"
  let selection ← require (openLeaf {} wire 2)
  reject "cumulative expansion" (.dictionaryExpandedChunkLimit (expanded - 1) expanded)
    (readGroup {maxExpandedChunkBytes := expanded - 1} {} selection 1)
  discard (require (readGroup {maxExpandedChunkBytes := expanded} {} selection 1))
  reject "stored chunk cap" .dictionaryChunkLimit
    (readGroup {dictionary.maxChunkBytes := stored - 1} {} selection 1)
  reject "dictionary entry cap" (dictionaryError .entryLimit)
    (readGroup {dictionary.maxEntries := entries - 1} {} selection 1)
  reject "dictionary expanded byte cap" (dictionaryError (.payload .outputLimit))
    (readGroup {dictionary.maxDictionaryBytes := dictionaryBytes - 1} {} selection 1)
  reject "per-page index byte cap" (referenceError (.references .indexByteLimit))
    (readGroup {dictionary.indices := ⟨1024 * 1024, firstBytes - 1⟩} {} selection 1)
  let multiple ← require (openLeaf {} (← input directory "multiple_references") 2)
  let secondError := Leaf.Error.dictionaryPage 2 secondReference
  reject "cumulative index byte cap" (secondError (.indexChunkByteLimit (secondBytes - 1) secondBytes))
    (readGroup {indexBudget := ⟨1024 * 1024, firstBytes + secondBytes - 1⟩} {} multiple 1)
  reject "cumulative index count cap" (secondError (.indexChunkValueLimit (secondCount - 1) secondCount))
    (readGroup {indexBudget := ⟨firstCount + secondCount - 1, 16 * 1024 * 1024⟩} {} multiple 1)
  discard (require (readGroup {indexBudget := ⟨24, totalIndexBytes⟩} {} multiple 1))
  reject "required PLAIN profile on dictionary" .chunkEncoding
    (Leaf.Lz4Raw.Required.readGroup {} selection 1)
  let plain ← require (openLeaf {} (← input directory "plain") 2)
  reject "required dictionary profile on PLAIN" .chunkEncoding (readGroup {} {} plain 1)
  let plainSlots ← require (Leaf.Lz4Raw.Required.readGroup {} plain 1)
  assertThat "required PLAIN predecessor ticks differed" (plainSlots.map (Option.map Ticks.ticks) == expected[1]!)
  reject "V2" (.source (.groupFailure 0 (.dictionaryPage 1 firstV2 (.parameters .unsupportedPage))))
    (convert {} {} {} (← input directory "v2") 2)
  reject "other codec" (.source (.groupFailure 0 (.chunkCodec 1)))
    (convert {} {} {} (← input directory "snappy") 2)
  let optionalWire ← input directory "optional"
  reject "optional" (.source (.openFailure .schemaLevels)) (convert {} {} {} optionalWire 2)
  let optional ← require (Leaf.Lz4Raw.Dictionary.V1.openLeaf {} optionalWire 2)
  discard (require (Leaf.Lz4Raw.Dictionary.V1.readGroup {} {} optional 1))
  let legacyWire ← input directory "converted_only"
  discard (require (Leaf.openLeafWith .allowConvertedOnly {} legacyWire 2))
  reject "converted-only" (.source (.openFailure (.annotation (.missingField 10))))
    (convert {} {} {} legacyWire 2)
  reject "decoy ordinal" (.source (.openFailure (.annotation .notInt64Leaf)))
    (convert {} {} {} wire 1)
  IO.println "Eight required V1 dictionary carriers, schema-only IPC, indexed refusals and exact budget controls passed"

public def main (args : List String) : IO Unit := do
  match args with
  | directory :: evidence => checkFull directory evidence
  | [] =>
    let directory : System.FilePath := "tools/parquet-timestamp-required-lz4-dictionary-v1"
    checkSuccess directory "fallback" .microsecond (some "UTC") expected [8, 0, 0] false
    checkLate directory "index_oob" (.dictionaryPage 1 596 (.references (.outOfBounds 5)))
    IO.println "Required TIMESTAMP LZ4_RAW V1 dictionary and fallback native regression passed"
