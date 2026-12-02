module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.Tests

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer.TestFixture

open Signed.Writer (RecordColumn)
open Values.Replacement.Writer (Input Step)
open Values.Replacement (Event)

private def cycles {α : Type} (pattern : List α) : List α := (List.replicate 8 pattern).flatten

private def first : List RecordColumn := Values.Lz4.Writer.Tests.input.records.headD []

def afterAppend := first.set 1 (.indices (cycles [some 4, some 35, none, some 1]))

private def afterInt := first.set 1 (.indices (cycles [some 0, some 31, none, some 1]))

private def afterText :=
  (afterInt.set 0 (.utf8 (List.replicate 32 (some "")))).set 3 (.indices (cycles [some 1, some 0, some 0, some 1]))

def append : Step := .dictionary 0 .append (.int32 (List.replicate 32 (some (-1))))

private def replaceInt : Step := .dictionary 0 .replace (.int32 (List.replicate 32 (some (-1))))

private def replaceText : Step :=
  .dictionary 1 .replace (.utf8 [some (String.ofList (List.replicate 64 'q')), none])

def input : Input :=
  let shared := Values.Lz4.Writer.Tests.input
  ⟨shared.columns, shared.baseOrder,
    [.record first, append, .record afterAppend, replaceInt, .record afterInt, replaceText, .record afterText]⟩

def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

def checkTrace {κ : Type} [DecidableEq κ] [Repr κ]
    (trace : Compressed.Replacement.Trace κ) (wire : KBytes) : IO Unit := do
  check "both schema features, ordered bases and exact modern EOS"
    (trace.advertised && trace.compressedBody && trace.fields == input.fields &&
      trace.bases.map Prod.fst == [1, 0] && trace.termination == .eos (wire.len - 8))
  let [Event.record firstTags [_, .dictionary slots ints, _, .dictionary required names],
      .dictionary 0 .append appended, .record appendTags _, .dictionary 0 .replace numbers,
      .record intTags [_, .dictionary newSlots newInts, _, .dictionary oldNameSlots oldNames],
      .dictionary 1 .replace strings, .record textTags [_, _, _, .dictionary textSlots text]] := trace.events
    | throw (IO.userError s!"expected typed replacement and record sequence: {repr trace.termination}")
  check "only a full update advances its own generation"
    ([firstTags, appendTags, intTags, textTags] ==
      [[(0, 0), (1, 0)], [(0, 0), (1, 0)], [(0, 1), (1, 0)], [(0, 1), (1, 1)]])
  check "original optional indices distinguish null slots from live null references"
    (slots.take 3 == [some 0, some 1, none] &&
      ints.cells.take 3 == [some (.int32 (-2147483648)), none, none] &&
      required[0]? == some (some 1) && names.cells[0]? == some none)
  check "the Int32 shrink leaves the UTF-8 dictionary and its slots unchanged"
    (appended == numbers && numbers.cells.length == 32 &&
      newSlots.take 4 == [some 0, some 31, none, some 1] &&
      newInts.cells.take 4 == [some (.int32 (-1)), some (.int32 (-1)), none, some (.int32 (-1))] &&
      oldNameSlots == required && oldNames == names)
  check "the UTF-8 shrink replaces only its own slots"
    (strings.cells.length == 2 && textSlots.take 4 == [some 1, some 0, some 0, some 1] &&
      text.cells.take 2 == strings.cells.reverse)

/-- Generate and check the uncompressed reference during explicit fixture export. -/
def plainReference {κ : Type} (trace : Compressed.Replacement.Trace κ) : IO KBytes := do
  let .ok plain := Values.Replacement.Writer.emit {} input
    | throw (IO.userError "write uncompressed typed replacement reference")
  let .ok reference := Values.Replacement.read {} plain
    | throw (IO.userError "read uncompressed typed replacement reference")
  check "the uncompressed reader agrees on every typed event through EOS"
    (reference.advertised && trace.fields == reference.fields && trace.bases == reference.bases &&
      trace.events == reference.events && reference.termination == .eos (plain.len - 8))
  return plain

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Writer.TestFixture
