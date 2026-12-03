module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.Defs

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.Tests

open Silmaril.Numeric.Timestamp (Ticks)

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def accepted {ε α : Type} [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error cause => throw (IO.userError (reprStr cause))

public def run : IO Unit := do
  let lowest := Int64.ofInt (-(2 ^ 63))
  let highest := Int64.ofInt (2 ^ 63 - 1)
  let input : Input := ⟨"ticks", ⟨.nanos, true⟩, true,
    [[some lowest, none, some (lowest + 1)], [some highest], [none, none], [some (-19), some 7]]⟩
  let wire ← accepted (emit {} input)
  let bound ← accepted (Leaf.openLeaf {} wire 1)
  require "ordered timestamp footer counts and annotation"
    (bound.snapshot.groupCount == 4 && bound.snapshot.metadata.numRows == 8 &&
      bound.binding.descriptor.unit == .nanos && bound.binding.descriptor.isAdjustedToUTC)
  let mut offset := 4
  for (slots, ordinal) in input.groups.zipIdx do
    let group ← accepted (Delta.checkGroup {} bound ordinal)
    let [frame] := group.frames | throw (IO.userError "expected exactly one original page")
    require "adjoining wire spans and delta V1 header"
      (frame.header.start == offset && frame.header.stop == frame.payload.start &&
        frame.payload.stop == group.chunk.span.stop &&
        frame.value.kind == .dataV1 ⟨slots.length, 5, 3, 3⟩)
    offset := frame.payload.stop
    let recovered ← accepted (Delta.readGroup Delta.defaultLimits {} bound ordinal)
    require "timestamp group retains exact optional signed ticks"
      (recovered.map (Option.map Ticks.ticks) == slots.map (Option.map Int64.toInt))
  require "final group ends at the bounded Compact footer" (offset == bound.snapshot.footer.start)
  let footerBytes := bound.snapshot.footer.stop - bound.snapshot.footer.start
  let exact : Limits := {
    maxGroups := 4
    maxTotalRows := 8
    writer.maxFileBytes := wire.length
    writer.snapshot.footer.maxFooterBytes := footerBytes }
  require "exact cumulative group, row, file and footer caps" (emit exact input == .ok wire)
  require "one-under group cap" (emit {exact with maxGroups := 3} input == .error .groupLimit)
  require "one-under total row cap" (emit {exact with maxTotalRows := 7} input == .error .totalRows)
  require "one-under file cap"
    (emit {exact with writer.maxFileBytes := wire.length - 1} input == .error (.footer .byteLimit))
  require "one-under footer cap"
    (emit {exact with writer.snapshot.footer.maxFooterBytes := footerBytes - 1} input ==
      .error (.footer .byteLimit))
  require "in-group signed overflow after a null reports group and present scalar ordinal"
    (emit {} {input with groups := [[some highest], [some lowest, none, some 0]]} ==
      .error (.group 1 (.scalar (.deltaOverflow 1))))
  require "a zero-row group retains a distinct refusal"
    (emit {} {input with groups := [[some highest], []]} == .error (.group 1 .emptyGroup))
  require "an empty file plan is refused" (emit {} {input with groups := []} == .error .emptyFile)
  require "required groups refuse null slots"
    (emit {} {input with nullable := false} == .error (.group 0 .requiredNull))
  IO.println "Parquet TIMESTAMP delta V1 groups: adjoining spans, independent signed deltas and exact file quotas passed"

end Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups.Tests
