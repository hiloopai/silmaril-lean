module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.Defs
import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Defs

open Silmaril Silmaril.Formats
open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Numeric.Timestamp (TickUnit Ticks)

private def groupTicks : List (List (Option Int)) :=
  [[some (-(2^63)), some (2^63 - 1), some (-1), some 0, some 1],
   [some (-0x12345678ABCDEF03)], List.replicate 400 (some 7)]

private def input (directory : System.FilePath) (name : String) : IO Bytes := do
  return ⟨← IO.FS.readBinFile (directory / (name ++ ".parquet"))⟩

private def require {α ε : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError s!"{repr cause}")

private def insist (label : String) (test : Bool) : IO Unit :=
  unless test do throw (IO.userError label)

private def reject {α ε : Type} [Repr ε] [DecidableEq ε]
    (label : String) (error : ε) (result : Except ε α) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: unexpected success")
  | .error actual => insist s!"{label}: expected {repr error}, got {repr actual}" (decide (actual = error))

private def checkBinding (name : String) (unit : TickUnit) (zone : Option String)
    (binding : Arrow.TimestampBatch.Binding) : IO Unit :=
  insist s!"{name}: wrong required TIMESTAMP descriptor"
    (binding.name == "ticks" && !binding.nullable && binding.metadata.unit == unit &&
      binding.metadata.timezone == zone)

private def checkSuccess (directory : System.FilePath) (name : String) (unit : TickUnit)
    (zone : Option String) (groups : List (List (Option Int))) (save : Bool) : IO Unit := do
  let wire ← input directory name
  let selection ← require (Leaf.Lz4Raw.Required.openLeaf {} wire 2)
  let bound := selection.val
  insist s!"{name}: original snapshot, leaf or group count differed"
    (decide (bound.snapshot.bytes = wire) && bound.ordinal == 2 &&
      bound.snapshot.groupCount == groups.length)
  for (ticks, index) in groups.zipIdx do
    let slots ← require (Leaf.Lz4Raw.Required.readGroup {} selection index)
    insist s!"{name}: group {index} signed ticks differed" (slots.map (Option.map Ticks.ticks) == ticks)
  let ⟨schema, trace⟩ ← require (Leaf.Lz4Raw.Required.readAll {} {} wire 2)
  if present : 0 < schema.width then
    let column := ⟨0, present⟩
    checkBinding name unit zone (Leaf.Events.ToIpc.bindingAt schema column)
    insist s!"{name}: Events group observations or terminal EOS differed"
      (schema.width == 1 && decide (trace.termination = .eos) &&
        (Leaf.Events.ToIpc.batchesAt trace column).map Arrow.TimestampBatch.Writer.tickCounts == groups)
  else throw (IO.userError s!"{name}: missing Events field")
  let output ← require (Leaf.Lz4Raw.Required.convert {} {} wire 2)
  let readback ← require (Arrow.TimestampStream.read {} output)
  checkBinding name unit zone readback.binding
  insist s!"{name}: IPC batch boundaries or signed ticks differed"
    (readback.batches.map Arrow.TimestampBatch.Writer.tickCounts == groups)
  if save then IO.FS.writeBinFile (directory / (name ++ ".arrows")) output.toByteArray

private def checkLate (directory : System.FilePath) (name : String) (cause : Leaf.Error) : IO Unit := do
  let wire ← input directory name
  let selection ← require (Leaf.Lz4Raw.Required.openLeaf {} wire 2)
  reject name cause (Leaf.Lz4Raw.Required.readGroup {} selection 2)
  let expected : Leaf.Events.Error := .groupFailure 2 cause
  let ⟨schema, trace⟩ ← require (Leaf.Lz4Raw.Required.readAll {} {} wire 2)
  if present : 0 < schema.width then
    insist s!"{name}: original error or completed group prefix differed"
      (decide (trace.termination = .readError expected) &&
        (Leaf.Events.ToIpc.batchesAt trace ⟨0, present⟩).map Arrow.TimestampBatch.Writer.tickCounts ==
          groupTicks.take 2)
  else throw (IO.userError s!"{name}: missing Events field")
  reject name (.source expected) (Leaf.Lz4Raw.Required.convert {} {ipc.batches := 0} wire 2)

private def atPage (offset : Nat) (error : Parquet.ScalarPage.Error) : Leaf.Error :=
  .scalarDispatchPage 1 offset (.plain (.scalar error))

private def checkOpener (directory : System.FilePath) (name : String) (error : Leaf.Error) : IO Unit := do
  let wire ← input directory name
  reject name error (Leaf.Lz4Raw.Required.openLeaf {} wire 2)
  reject name (.openFailure error) (Leaf.Lz4Raw.Required.readAll {} {} wire 2)
  reject name (.source (.openFailure error)) (Leaf.Lz4Raw.Required.convert {} {} wire 2)

private def checkFull (directory : System.FilePath) (evidence : List String) : IO Unit := do
  let [some v1Extent, some v1Tail, some v1Optional, some v2Extent, some v2Nulls, some v2Definitions,
       some v2LiteralShort, some v2Crc, some declared, some computed] :=
    evidence.map String.toNat? | throw (IO.userError "invalid independent page evidence")
  for version in ["v1", "v2"] do
    for (suffix, unit) in [("ms", TickUnit.millisecond), ("us", .microsecond), ("ns", .nanosecond)] do
      for zone in [none, some "UTC"] do
        checkSuccess directory s!"{version}_{suffix}_{zone.getD "local"}" unit zone groupTicks true
  checkSuccess directory "schema_only" .nanosecond none [] true
  checkLate directory "v1_extent" (atPage v1Extent (.payload .outputSizeMismatch))
  checkLate directory "v1_tail" (atPage v1Tail (.payload (.malformed .lz4Raw)))
  checkLate directory "v1_optional_levels" (atPage v1Optional (.plain .trailingBytes))
  checkLate directory "v2_extent" (atPage v2Extent (.payload .outputSizeMismatch))
  checkLate directory "v2_nulls" (atPage v2Nulls (.levels .presentCountMismatch))
  checkLate directory "v2_definitions" (atPage v2Definitions (.levels .unexpectedDefinitionSection))
  checkLate directory "v2_level_extent" (.framing (.header .invalidV2Lengths))
  checkLate directory "v2_literal_extent" (.framing (.header .invalidV2Lengths))
  checkLate directory "v2_literal_short" (atPage v2LiteralShort (.plain .truncated))
  checkLate directory "v2_crc" (.pageChecksum 1 v2Crc (.mismatch declared.toUInt32 computed.toUInt32))
  checkOpener directory "optional" .schemaLevels
  checkOpener directory "optional_schema_only" .schemaLevels
  checkOpener directory "converted_only" (.annotation (.missingField 10))
  let legacy ← require (Leaf.openLeafWith .allowConvertedOnly {} (← input directory "converted_only") 2)
  insist "converted-only control did not select the required legacy leaf"
    (decide (legacy.binding.leaf.repetition = some .required))
  reject "ordinary scalar dispatch remains codec-scoped" (.chunkCodec 7)
    (Leaf.ScalarDispatch.readGroup {} {} legacy 0)
  reject "nullable LZ4_RAW reader remains schema-scoped" .schemaLevels
    (Leaf.Lz4Raw.openLeaf {} (← input directory "v1_us_UTC") 2)
  let wire ← input directory "v1_us_UTC"
  reject "IPC group cap" (.groupLimit 2 3) (Leaf.Lz4Raw.Required.convert {maxGroups := 2} {} wire 2)
  reject "IPC row cap" (.rowLimit 405 406) (Leaf.Lz4Raw.Required.convert {maxTotalRows := 405} {} wire 2)
  reject "IPC file cap" (.fileByteLimit 0 wire.length) (Leaf.Lz4Raw.Required.convert {maxFileBytes := 0} {} wire 2)
  IO.println "12 required V1/V2 carriers, schema-only IPC, 13 typed source refusals and 3 IPC bounds passed"

public def main (args : List String) : IO Unit := do
  match args with
  | directory :: evidence => checkFull directory evidence
  | [] =>
    let directory : System.FilePath := "tools/parquet-timestamp-required-lz4"
    checkSuccess directory "v1_us_UTC" .microsecond (some "UTC") groupTicks false
    checkSuccess directory "v2_ns_local" .nanosecond none groupTicks false
    checkLate directory "v2_nulls" (atPage 1970 (.levels .presentCountMismatch))
    IO.println "Required TIMESTAMP LZ4_RAW native regression passed"
