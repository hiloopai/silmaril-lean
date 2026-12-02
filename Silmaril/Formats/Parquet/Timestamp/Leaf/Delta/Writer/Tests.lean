module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Defs

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Tests

open Silmaril.Numeric.Timestamp (Ticks)

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def checked {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

private def sample : Input := ⟨"témp", ⟨.micros, true⟩, true, [some (-17), none, none, some 3, some (-2)]⟩

private def readback (limits : Limits) (input : Input) (wire : Bytes) : IO Delta.CheckedGroup := do
  let bound ← checked (Leaf.openLeaf limits.snapshot wire 1)
  let group ← checked (Delta.checkGroup limits.leaf bound 0)
  let slots ← checked (Delta.readGroup limits.packed limits.leaf bound 0)
  check "timestamp metadata, order and null gaps"
    (bound.binding.leaf.name == input.name &&
      bound.binding.leaf.repetition == some (if input.nullable then .optional else .required) &&
      bound.binding.descriptor.unit == input.descriptor.unit &&
      bound.binding.descriptor.isAdjustedToUTC == input.descriptor.isAdjustedToUTC &&
      slots.map (Option.map Ticks.ticks) == input.slots.map (Option.map Int64.toInt))
  let [frame] := group.frames | throw (IO.userError "expected exactly one page")
  check "page tags and original frame extent"
    (frame.value.kind == .dataV1 ⟨input.slots.length, 5, 3, 3⟩ &&
      frame.header.start == 4 && frame.header.stop == frame.payload.start &&
      frame.payload.stop == bound.snapshot.footer.start &&
      bound.snapshot.footer.stop + 8 == wire.length &&
      group.chunk.column.metadata.encodings == [5, 3] &&
      group.chunk.column.metadata.codec == 0 && group.chunk.column.metadata.dictionaryPageOffset.isNone)
  return group

public def run : IO Unit := do
  for unit in [ColumnarTimestamp.Parquet.TimeUnit.millis, .micros, .nanos] do
    for utc in [false, true] do
      let input := { sample with
        descriptor := ⟨unit, utc⟩
        nullable := utc
        slots := if utc then sample.slots else [some (-17), some 3, some (-2)] }
      let wire ← checked (emit {} input)
      discard (readback {} input wire)

  let allNull := { sample with slots := [none, none] }
  let _ ← readback {} allNull (← checked (emit {} allNull))
  let lowest := Int64.ofInt (-(2 ^ 63))
  check "overflow is at the second present scalar, across a null row"
    (emit {} { sample with slots := [some lowest, none, some 0] } == .error (.scalar (.deltaOverflow 1)))
  check "required leaf rejects nulls" (emit {} { sample with nullable := false } == .error .requiredNull)
  check "empty group is outside the one-page profile" (emit {} { sample with slots := [] } == .error .emptyGroup)

  let wire ← checked (emit {} sample)
  let group ← readback {} sample wire
  let [frame] := group.frames | throw (IO.userError "expected exactly one measured page")
  let body := frame.value.compressedSize
  let header := frame.header.stop - frame.header.start
  let scalars := body - (4 + 2 * sample.slots.length)
  let exact : Limits := {
    maxFileBytes := wire.length
    leaf.maxRows := sample.slots.length
    leaf.page := ⟨body, body, ⟨sample.slots.length, 2 * sample.slots.length⟩, 0⟩
    leaf.framing.maxHeaderBytes := header
    leaf.framing.maxPages := 1
    packed := ⟨scalars, 3, 128, 4, 1⟩ }
  check "identical bytes at the exact file, page, row, level and scalar caps" (emit exact sample == .ok wire)
  check "one-under file extent" (emit { exact with maxFileBytes := wire.length - 1 } sample ==
    .error (.footer .byteLimit))
  check "one-under row count" (emit { exact with leaf.maxRows := sample.slots.length - 1 } sample ==
    .error .rowLimit)
  check "one-under hybrid section cap" (emit { exact with leaf.page.levels.bytes := 9 } sample ==
    .error .levelBytes)
  check "one-under page bytes" (emit { exact with leaf.page.compressedBytes := body - 1 } sample ==
    .error .pageBytes)
  check "one-under header bytes" (emit { exact with leaf.framing.maxHeaderBytes := header - 1 } sample ==
    .error .headerLimit)
  check "one-under scalar bytes" (emit { exact with packed.bytes := scalars - 1 } sample ==
    .error (.scalar .byteLimit))
  IO.println "Parquet TIMESTAMP delta V1 writer: original spans, signed ticks, null gaps and exact limits passed"

end Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Tests
