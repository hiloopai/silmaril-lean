module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.Defs

open Silmaril Silmaril.Formats
open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required
open Silmaril.Numeric.Timestamp (TickUnit Ticks)

private def expected : List (List (Option Int)) :=
  let low := -(2^63)
  let high := 2^63 - 1
  [(List.replicate 3 [some low, some (-1), some high, some 0, some (-1), some 1, some 0, some 1]).flatten,
   (List.replicate 3 [some high, some 5, some low, some (-7), some 5, some 8, some 8, some (-7)]).flatten]

private def input (directory : System.FilePath) (name : String) : IO Bytes :=
  (IO.FS.readBinFile (directory / (name ++ ".parquet"))).map (⟨·⟩)

private def rows (directory : System.FilePath) (name : String) : IO (List (List (Option Int))) := do
  let text ← IO.FS.readFile (directory / (name ++ ".rows"))
  if text.isEmpty then return []
  else
    (text.splitOn "\n").mapM fun line => (line.splitOn ",").mapM fun word =>
      match word.toInt? with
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
    (binding.name == "ticks" && !binding.nullable && binding.metadata.unit == unit &&
      binding.metadata.timezone == zone)

private def observations (pages : List Leaf.Dictionary.DataPage) : List (Int × Bool) :=
  pages.filterMap fun page =>
    match page.frame.value.kind with
    | .dataV2 header =>
      if header.numRows == header.numValues && header.numNulls == 0 &&
          header.definitionBytes == 0 && header.repetitionBytes == 0 then
        some (header.encoding, header.isCompressed)
      else none
    | _ => none

private def checkSuccess (directory : System.FilePath) (name : String) (unit : TickUnit)
    (zone : Option String) (groups : List (List (Option Int)))
    (profiles : List (List (Int × Bool))) (save : Bool) : IO Unit := do
  let wire ← input directory name
  let selection ← require (openLeaf {} wire 2)
  let bound := selection.val
  assertThat s!"{name}: selected snapshot, leaf or group count differed"
    (decide (bound.snapshot.bytes = wire) && bound.ordinal == 2 && bound.snapshot.groupCount == groups.length &&
      decide (bound.levels = ⟨0, 0⟩) && decide (bound.binding.leaf.repetition = some .required))
  assertThat s!"{name}: profile count differed" (groups.length == profiles.length)
  for ((ticks, profile), index) in (groups.zip profiles).zipIdx do
    let checked ← require (checkGroup {} {} selection index)
    assertThat s!"{name}: group {index} did not retain original V2 tags and flags"
      (checked.chunk.column.metadata.codec == 7 && observations checked.data == profile)
    let slots ← require (readGroup {} {} selection index)
    assertThat s!"{name}: group {index} signed required ticks differed" (slots.map (Option.map Ticks.ticks) == ticks)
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

private def checkLate (directory : System.FilePath) (name : String) (earlier : List (List (Option Int)))
    (cause : Leaf.Error) (limits : Limits := {}) : IO Unit := do
  let wire ← input directory name
  let selection ← require (openLeaf {} wire 2)
  reject name cause (readGroup limits {} selection 1)
  let expectedError : Leaf.Events.Error := .groupFailure 1 cause
  let ⟨schema, trace⟩ ← require (readAll {} limits {} wire 2)
  if present : 0 < schema.width then
    assertThat s!"{name}: original failure or complete prefix differed"
      (decide (trace.termination = .readError expectedError) &&
        (Leaf.Events.ToIpc.batchesAt trace ⟨0, present⟩).map Arrow.TimestampBatch.Writer.tickCounts == earlier)
  else throw (IO.userError s!"{name}: missing Events field")
  reject name (.source expectedError) (convert limits {} {ipc.batches := 0} wire 2)

private def smallProfile : List (List (Int × Bool)) := List.replicate 2 [(8, false), (0, true), (0, true)]

private def checkFull (directory : System.FilePath) (evidence : List String) : IO Unit := do
  let [some literal, some small, some compressed, some second, some dictionary, some entries,
       some dictionaryBytes, some stored, some dataCRC, some dataActual, some dictCRC,
       some dictActual, some plain, some returning, some expanded, some indexBytes,
       some indexCount, some v1Offset, some v2Offset, some literalBytes] :=
    evidence.map String.toNat? | throw (IO.userError "invalid independent required V2 evidence")
  for (suffix, unit) in [("ms", TickUnit.millisecond), ("us", .microsecond), ("ns", .nanosecond)] do
    for zone in [none, some "UTC"] do
      let name := s!"literal_{suffix}_{zone.getD "local"}"
      let ticks ← rows directory name
      assertThat s!"{name}: independent signed rows changed" (ticks == expected)
      checkSuccess directory name unit zone ticks [[(8, false)], [(8, false)]] true
  let compressedTicks ← rows directory "compressed"
  let fallbackTicks ← rows directory "fallback"
  let compressedProfile := [[(8, true)], [(8, true), (8, true), (8, true)]]
  checkSuccess directory "compressed" .nanosecond none compressedTicks compressedProfile true
  checkSuccess directory "header_omitted_true" .nanosecond none compressedTicks compressedProfile true
  checkSuccess directory "small_fallback" .microsecond (some "UTC") expected smallProfile true
  checkSuccess directory "fallback" .millisecond (some "UTC") fallbackTicks
    [[(8, true), (0, true), (0, false)], [(8, true), (0, false), (0, true)]] true
  checkSuccess directory "schema_only" .nanosecond none [] [] true

  let first := expected.take 1
  let compPrefix := compressedTicks.take 1
  let litError := Leaf.Error.dictionaryPage 1 literal
  let compError := Leaf.Error.dictionaryPage 1 compressed
  let litFrame := fun cause => Leaf.Error.framingPage 1 literal (.header cause)
  checkLate directory "header_nulls_present" first
    (.dictionaryPage 1 small (.parameters (.scalar .invalidNullCount)))
  checkLate directory "header_nulls_over_values" first (litFrame .invalidV2Counts)
  checkLate directory "header_rows_short" first (litError (.parameters (.scalar .invalidRowCount)))
  checkLate directory "header_rows_over_values" first (litFrame .invalidV2Counts)
  checkLate directory "header_repetition" first
    (litError (.parameters (.scalar (.levels .unexpectedRepetitionSection))))
  checkLate directory "header_definition_extent" first (litFrame .invalidV2Lengths)
  checkLate directory "optional_definition_body" first
    (litError (.parameters (.scalar (.levels .unexpectedDefinitionSection))))
  checkLate directory "header_flag_type" first (litFrame (.fieldType 7 (.payload .i32)))
  checkLate directory "header_literal_on_compressed" compPrefix
    (.framingPage 1 compressed (.header .invalidV2Lengths))
  checkLate directory "header_compressed_on_literal" first
    (litError (.references (.page (.payload .outputSizeMismatch))))
  checkLate directory "header_expanded_size" compPrefix
    (compError (.references (.page (.payload .outputSizeMismatch))))
  checkLate directory "body_raw_tail" compPrefix
    (compError (.references (.page (.payload (.malformed .lz4Raw)))))
  checkLate directory "body_index_oob" first (litError (.references (.outOfBounds entries)))
  checkLate directory "body_index_count" first (litError (.references (.hybrid .countMismatch)))
  let badCRC := compError (.checksumFailure (.mismatch dataCRC.toUInt32 dataActual.toUInt32))
  checkLate directory "body_reference_crc" compPrefix badCRC
  checkLate directory "two_payload_failures" compPrefix badCRC
  checkLate directory "body_dictionary_crc" first
    (.dictionaryPage 0 dictionary (.checksumFailure (.mismatch dictCRC.toUInt32 dictActual.toUInt32)))
  checkLate directory "body_plain_tail" (fallbackTicks.take 1)
    (.dictionaryPage 2 plain (.plain (.plain .trailingBytes)))
  checkLate directory "page_return_to_dictionary" first (.dictionaryPage 3 returning .dictionaryAfterFallback)
  checkLate directory "group_count" first (.rowCount 24 25)

  let comp ← require (openLeaf {} (← input directory "compressed") 2)
  let litWire ← input directory "literal_us_UTC"
  let lit ← require (openLeaf {} litWire 2)
  reject "stored chunk cap" .dictionaryChunkLimit (readGroup {dictionary.maxChunkBytes := stored - 1} {} lit 1)
  reject "expanded chunk cap" (.dictionaryExpandedChunkLimit (expanded - 1) expanded)
    (readGroup {maxExpandedChunkBytes := expanded - 1} {} comp 1)
  reject "dictionary entries cap" (.dictionaryPage 0 dictionary .entryLimit)
    (readGroup {dictionary.maxEntries := entries - 1} {} lit 1)
  reject "dictionary expanded cap" (.dictionaryPage 0 dictionary (.payload .outputLimit))
    (readGroup {dictionary.maxDictionaryBytes := dictionaryBytes - 1} {} lit 1)
  reject "compressed index per-page cap" (compError (.references .indexByteLimit))
    (readGroup {dictionary.indices := ⟨1024 * 1024, indexBytes - 1⟩} {} comp 1)
  reject "expanded index chunk byte cap" (.dictionaryPage 2 second (.indexChunkByteLimit (indexBytes - 1) indexBytes))
    (readGroup {indexBudget := ⟨1024 * 1024, 2 * indexBytes - 1⟩} {} comp 1)
  reject "reference slot chunk cap" (.dictionaryPage 2 second (.indexChunkValueLimit (indexCount - 1) indexCount))
    (readGroup {indexBudget := ⟨2 * indexCount - 1, 16 * 1024 * 1024⟩} {} comp 1)
  reject "literal reference byte cap" (litError (.indexChunkByteLimit (literalBytes - 1) literalBytes))
    (readGroup {indexBudget := ⟨24, literalBytes - 1⟩} {} lit 1)
  let exactCompressed : Limits :=
    { maxExpandedChunkBytes := expanded, indexBudget := ⟨3 * indexCount, 3 * indexBytes⟩ }
  let exactLiteral : Limits :=
    { dictionary.maxChunkBytes := stored, dictionary.maxEntries := entries
      dictionary.maxDictionaryBytes := dictionaryBytes, indexBudget := ⟨24, literalBytes⟩ }
  discard (require (readGroup exactCompressed {} comp 1))
  discard (require (readGroup exactLiteral {} lit 1))

  let optionalWire ← input directory "optional"
  reject "optional" (.source (.openFailure .schemaLevels)) (convert {} {} {} optionalWire 2)
  let optional ← require (Leaf.Lz4Raw.Dictionary.V2.openLeaf {} optionalWire 2)
  discard (require (Leaf.Lz4Raw.Dictionary.V2.readGroup {} {} optional 1))
  reject "required input to nullable V2" .schemaLevels (Leaf.Lz4Raw.Dictionary.V2.openLeaf {} litWire 2)
  let v1Wire ← input directory "v1"
  reject "V1 input to required V2" (.source (.groupFailure 0 (.dictionaryPage 1 v1Offset (.parameters .unsupportedPage))))
    (convert {} {} {} v1Wire 2)
  let v1 ← require (openLeaf {} v1Wire 2)
  discard (require (Leaf.Lz4Raw.Dictionary.V1.Required.readGroup {} {} v1 1))
  reject "V2 input to required V1" (.source (.groupFailure 0 (.dictionaryPage 1 v2Offset (.parameters .unsupportedPage))))
    (Leaf.Lz4Raw.Dictionary.V1.Required.convert {} {} {} litWire 2)
  let plainLeaf ← require (openLeaf {} (← input directory "plain") 2)
  reject "PLAIN-only" .chunkEncoding (readGroup {} {} plainLeaf 1)
  discard (require (Leaf.Lz4Raw.Required.readGroup {} plainLeaf 1))
  reject "other codec" (.source (.groupFailure 0 (.chunkCodec 1))) (convert {} {} {} (← input directory "other_codec") 2)
  let legacyWire ← input directory "converted_only"
  discard (require (Leaf.openLeafWith .allowConvertedOnly {} legacyWire 2))
  reject "converted-only" (.source (.openFailure (.annotation (.missingField 10)))) (convert {} {} {} legacyWire 2)
  reject "decoy ordinal" (.source (.openFailure (.annotation .notInt64Leaf))) (convert {} {} {} litWire 1)
  IO.println "Nine genuine required V2 carriers, omitted flag, schema-only IPC, indexed refusals and bounds passed"

public def main (args : List String) : IO Unit := do
  match args with
  | directory :: evidence => checkFull directory evidence
  | [] =>
    let directory : System.FilePath := "tools/parquet-timestamp-required-lz4-dictionary-v2"
    checkSuccess directory "small_fallback" .microsecond (some "UTC") expected smallProfile false
    checkLate directory "header_nulls_present" (expected.take 1)
      (.dictionaryPage 1 630 (.parameters (.scalar .invalidNullCount)))
    IO.println "Required TIMESTAMP LZ4_RAW V2 dictionary and fallback native regression passed"
