module

import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.Defs

open Silmaril Silmaril.Formats
open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw
open Silmaril.Numeric.Timestamp (TickUnit Ticks)

private def requiredRows : List (List (Option Int)) :=
  let low := -(2^63)
  let high := 2^63 - 1
  let first := (List.replicate 3 [some low, some (-1), some high, some 0, some (-1), some 1, some 0, some 1]).flatten
  let second := (List.replicate 3 [some high, some 5, some low, some (-7), some 5, some 8, some 8, some (-7)]).flatten
  [first.reverse, second, second.reverse]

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

private def observations (directory : System.FilePath) (name : String) : IO (List (Int × List (Option Int))) := do
  let text ← IO.FS.readFile (directory / (name ++ ".rows"))
  (text.splitOn "\n").mapM fun line => do
    let codec :: words := line.splitOn "," | throw (IO.userError "missing independent codec and ticks")
    let some codec := codec.toInt? | throw (IO.userError "invalid independent codec")
    let ticks ← words.mapM fun word =>
      if word == "null" then pure none else
        match word.toInt? with
        | some value => pure (some value)
        | none => throw (IO.userError s!"invalid independent tick {word}")
    return (codec, ticks)

private def batchTicks {bound : Leaf.Bound}
    (source : Arrow.Events.Trace (Leaf.Events.schema bound) Leaf.Events.Cell SourceError) :
    List (List (Option Int)) :=
  source.batches.map fun batch =>
    Arrow.TimestampBatch.Writer.tickCounts (binding := Leaf.Events.ToIpc.selectedBinding bound)
      (batch.values ⟨0, Nat.zero_lt_one⟩)

private def checkBinding (name : String) (nullable : Bool) (unit : TickUnit) (zone : Option String)
    (binding : Arrow.TimestampBatch.Binding) : IO Unit :=
  assertThat s!"{name}: selected descriptor differed"
    (binding.name == "ticks" && binding.nullable == nullable && binding.metadata.unit == unit &&
      binding.metadata.timezone == zone)

private def checkSuccess (directory : System.FilePath) (name : String) (nullable : Bool)
    (unit : TickUnit) (zone : Option String) (groups : List (Int × List (Option Int))) (save : Bool) : IO Unit := do
  let wire ← input directory name
  let selection ← require (openLeaf {} wire 2)
  let bound := selection.val
  assertThat s!"{name}: selected snapshot, leaf or group count differed"
    (decide (bound.snapshot.bytes = wire) && bound.ordinal == 2 && bound.snapshot.groupCount == groups.length)
  checkBinding name nullable unit zone (Leaf.Events.ToIpc.selectedBinding bound)
  for ((codec, expected), index) in groups.zipIdx do
    let actualCodec ← require (Leaf.MixedCodec.V2.selectedCodec bound index)
    assertThat s!"{name}: original selected codec differed" (actualCodec == codec)
    let slots ← require (readGroup {} {} selection index)
    assertThat s!"{name}: group {index} signed ticks differed" (slots.map (Option.map Ticks.ticks) == expected)
  let expected := groups.map Prod.snd
  let source := trace {} {} selection
  assertThat s!"{name}: ordered Events or EOS differed"
    (decide (source.termination = .eos) && batchTicks source == expected)
  let stream ← require (convert {} {} {} wire 2)
  let result ← require (Arrow.TimestampStream.read {} stream)
  checkBinding name nullable unit zone result.binding
  assertThat s!"{name}: IPC group cuts or signed ticks differed"
    (result.batches.map Arrow.TimestampBatch.Writer.tickCounts == expected)
  if save then IO.FS.writeBinFile (directory / (name ++ ".arrows")) stream.toByteArray

private def checkFailure (directory : System.FilePath) (name : String) (index : Nat)
    (earlier : List (List (Option Int))) (wanted : GroupError) (limits : Limits := {}) : IO Unit := do
  let wire ← input directory name
  let selection ← require (openLeaf {} wire 2)
  reject name wanted (readGroup limits {} selection index)
  let error := SourceError.groupFailure index wanted
  let source := trace limits {} selection
  assertThat s!"{name}: original error or complete prefix differed"
    (decide (source.termination = .readError error) && batchTicks source == earlier)
  reject name (.source error) (convert limits {} {ipc.batches := 0} wire 2)

private def wrongCodec (offset : Nat) : GroupError :=
  .lz4Raw (.dictionaryPage 0 offset (.payload .outputSizeMismatch))

private def checkFull (directory : System.FilePath) (evidence : List String) : IO Unit := do
  let [some page, some announced, some actual, some wrong, some v1Offset, some expandedRequired,
       some expandedNullable] :=
    evidence.map String.toNat? | throw (IO.userError "invalid independent mixed-codec observations")
  let required ← observations directory "assembled_required"
  let nullable ← observations directory "assembled_nullable"
  assertThat "required fixture input observations differed" (required.map Prod.snd == requiredRows)
  assertThat "independent selected codec order differed" (required.map Prod.fst == [0, 7, 0] &&
    nullable.map Prod.fst == [0, 7, 0])
  checkSuccess directory "assembled_required" false .microsecond none required true
  checkSuccess directory "assembled_nullable" true .nanosecond (some "UTC") nullable true

  let crc := GroupError.lz4Raw (.dictionaryPage 1 page
    (.checksumFailure (.mismatch announced.toUInt32 actual.toUInt32)))
  checkFailure directory "mutated_lz4_crc" 1 (requiredRows.take 1) crc
  checkFailure directory "mutated_competing_lz4_crc" 1 (requiredRows.take 1) crc
  checkFailure directory "mutated_wrong_codec" 2 (requiredRows.take 2) (wrongCodec wrong)
  checkFailure directory "assembled_late_v1" 1 (requiredRows.take 1)
    (.lz4Raw (.dictionaryPage 1 v1Offset (.parameters .unsupportedPage)))

  let requiredCap := GroupError.lz4Raw (.dictionaryExpandedChunkLimit 0 expandedRequired)
  checkFailure directory "assembled_required" 1 (requiredRows.take 1) requiredCap
    {requiredLz4Raw.maxExpandedChunkBytes := 0}
  let nullableCap := GroupError.lz4Raw (.dictionaryExpandedChunkLimit 0 expandedNullable)
  checkFailure directory "assembled_nullable" 1 ((nullable.map Prod.snd).take 1) nullableCap
    {optionalLz4Raw.maxExpandedChunkBytes := 0}
  let wire ← input directory "assembled_required"
  let selection ← require (openLeaf {} wire 2)
  let nullableSelection ← require (openLeaf {} (← input directory "assembled_nullable") 2)
  discard (require (readGroup {optionalLz4Raw.maxExpandedChunkBytes := 0} {} selection 1))
  discard (require (readGroup {requiredLz4Raw.maxExpandedChunkBytes := 0} {} nullableSelection 1))
  let zeroCap : Limits := {base.uncompressed.maxChunkBytes := 0}
  reject "uncompressed cap" (.base (.uncompressed .dictionaryChunkLimit)) (readGroup zeroCap {} selection 0)
  discard (require (readGroup zeroCap {} selection 1))
  reject "strict LZ4_RAW reader on the original codec-0 group" (.chunkCodec 0)
    (readLz4RawGroup {} {} selection 0)
  reject "absent original group" (.selection (.groupIndex 3)) (readGroup {} {} selection 3)
  reject "strict four-codec predecessor on codec 7" (.threeCodec (.twoCodec (.unsupportedCodec 7)))
    (Leaf.MixedCodec.V2.WithUncompressed.readGroup {} {} selection.val 1)

  let zero ← input directory "zero_required"
  let new ← require (convert {} {} {} zero 2)
  let prior ← require (Leaf.MixedCodec.V2.WithUncompressed.convert {} {} {} zero 2)
  assertThat "codec-0-only IPC differed from the original entry point" (new.toByteArray == prior.toByteArray)
  IO.println "Mixed codec 0/7 required and nullable Events, IPC, original failures and independent limits passed"

public def main (args : List String) : IO Unit := do
  match args with
  | directory :: evidence => checkFull directory evidence
  | [] =>
    let directory : System.FilePath := "tools/parquet-timestamp-mixed-codec-v2-lz4"
    checkSuccess directory "assembled_required" false .microsecond none ([0, 7, 0].zip requiredRows) false
    checkFailure directory "mutated_wrong_codec" 2 (requiredRows.take 2) (wrongCodec 1061)
    IO.println "Mixed V2 TIMESTAMP LZ4_RAW native regression passed"
