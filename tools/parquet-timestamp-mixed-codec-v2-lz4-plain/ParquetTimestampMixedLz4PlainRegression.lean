module

import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.Defs

open Silmaril Silmaril.Formats
open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw (GroupError SourceError Error)
open Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain
open Silmaril.Numeric.Timestamp (TickUnit Ticks)

private def requiredRows : List (List (Option Int)) :=
  let low := -(2^63)
  let high := 2^63 - 1
  [[some 19, some (-5), some low, some high],
   [some 0x12345678ABCDEF03, some (-0x112233445566778)],
   [some low, some high, some (-1), some 0] ++ List.replicate 380 (some 7),
   (List.replicate 3 [some low, some (-1), some high, some 0, some (-1), some 1, some 0, some 1]).flatten,
   [some (-0x12345678ABCDEF03), some 1, some (-3)]]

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

private def crcError (offset advertised actual : Nat) : GroupError :=
  .lz4Raw (.pageChecksum 1 offset (.mismatch advertised.toUInt32 actual.toUInt32))

private def checkFull (directory : System.FilePath) (evidence : List String) : IO Unit := do
  let [some page, some announced, some actual, some tail, some framing, some v1Offset,
       some literalOffset, some literalBytes, some dictionaryOffset] :=
    evidence.map String.toNat? | throw (IO.userError "invalid independent mixed-codec observations")
  let required ← observations directory "assembled_required"
  let nullable ← observations directory "assembled_nullable"
  assertThat "independent required rows differed" (required.map Prod.snd == requiredRows)
  assertThat "independent selected codec order differed" (required.map Prod.fst == [0, 7, 7, 7, 0] &&
    nullable.map Prod.fst == [0, 7, 7, 7, 0])
  checkSuccess directory "assembled_required" false .microsecond none required true
  checkSuccess directory "assembled_nullable" true .nanosecond (some "UTC") nullable true

  checkFailure directory "mutated_required_crc" 2 (requiredRows.take 2) (crcError page announced actual)
  checkFailure directory "mutated_competing_crc" 2 (requiredRows.take 2) (crcError page announced actual)
  checkFailure directory "mutated_raw_tail" 2 (requiredRows.take 2)
    (.lz4Raw (.scalarDispatchPage 1 tail (.plain (.scalar (.payload (.malformed .lz4Raw))))))
  checkFailure directory "mutated_negative_size" 2 (requiredRows.take 2)
    (.lz4Raw (.framingPage 1 framing (.header (.negativeField 2))))
  checkFailure directory "assembled_late_v1" 1 (requiredRows.take 1)
    (.lz4Raw (.scalarDispatchPage 0 v1Offset .unsupportedPage))
  checkFailure directory "assembled_late_delta" 1 (requiredRows.take 1) (.lz4Raw .chunkEncoding)

  let expandedError := GroupError.lz4Raw
    (.scalarDispatchPage 0 literalOffset (.plain (.scalar (.payload .outputLimit))))
  checkFailure directory "assembled_required" 1 (requiredRows.take 1) expandedError
    {maxExpandedPageBytes := literalBytes - 1}
  checkFailure directory "assembled_required" 1 (requiredRows.take 1)
    (.lz4Raw (.pageChecksum 0 literalOffset .byteLimit)) {maxStoredPageBytes := literalBytes - 1}
  let selection ← require (openLeaf {} (← input directory "assembled_required") 2)
  discard (require (readGroup {maxExpandedPageBytes := literalBytes, maxStoredPageBytes := literalBytes} {} selection 1))
  let stock : Leaf.Limits := {}
  let tighter := {stock with page := {stock.page with uncompressedBytes := literalBytes - 1}}
  reject "common page budget" expandedError (readGroup {} tighter selection 1)
  for index in [0, 3, 4] do
    discard (require (readGroup {maxExpandedPageBytes := 0, maxStoredPageBytes := 0} {} selection index))
  let dictionaryCap : Limits := {existing.requiredLz4Raw.dictionary.maxEntries := 0}
  discard (require (readGroup dictionaryCap {} selection 2))
  checkFailure directory "assembled_required" 3 (requiredRows.take 3)
    (.lz4Raw (.dictionaryPage 0 dictionaryOffset .entryLimit)) dictionaryCap
  reject "dictionary-only predecessor on scalar codec 7" (.lz4Raw .chunkEncoding)
    (Leaf.MixedCodec.V2.WithLz4Raw.readGroup {} {} selection 1)
  reject "strict PLAIN branch on dictionary codec 7" .chunkEncoding
    (readPlainGroup {} {} selection 3)

  let predecessor ← input directory "assembled_predecessor"
  let new ← require (convert {} {} {} predecessor 2)
  let prior ← require (Leaf.MixedCodec.V2.WithLz4Raw.convert {} {} {} predecessor 2)
  assertThat "original mixed route IPC bytes differed" (new.toByteArray == prior.toByteArray)
  IO.println "Mixed V2 LZ4_RAW PLAIN required and nullable IPC, indexed refusals and independent limits passed"

public def main (args : List String) : IO Unit := do
  match args with
  | directory :: evidence => checkFull directory evidence
  | [] =>
    let directory : System.FilePath := "tools/parquet-timestamp-mixed-codec-v2-lz4-plain"
    checkSuccess directory "assembled_required" false .microsecond none ([0, 7, 7, 7, 0].zip requiredRows) false
    checkFailure directory "mutated_competing_crc" 2 (requiredRows.take 2) (crcError 1904 924414290 3628844979)
    IO.println "Mixed V2 TIMESTAMP LZ4_RAW PLAIN native regression passed"
