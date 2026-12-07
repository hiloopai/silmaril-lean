module

import Silmaril.Formats.Feather.V2.Defs
import Silmaril.Formats.Feather.V2.Thms
public meta import Silmaril.Formats.Arrow.FileReader.Defs
import Silmaril.Formats.Arrow.MixedFlat.File.Fixture
meta import Silmaril.Formats.Arrow.MixedFlat.File.Fixture
import Silmaril.Formats.Feather.V2.Fixture
meta import Silmaril.Formats.Feather.V2.Fixture

open Silmaril Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Arrow.MixedFlat.File.Fixture
open Silmaril.Formats.Feather.V2.Fixture

namespace Silmaril.Formats.Feather.V2

private def feather : KBytes :=
  let raw := flatUncompressed
  .leaf raw.size (KBytes.leVal raw.data.toList)

private def patch (bytes : KBytes) (offset width value : Nat) : KBytes :=
  bytes.slice 0 offset ++ .leaf width value ++ bytes.slice (offset + width) (bytes.len - (offset + width))

private def expectedFields : List Field :=
  [⟨"n", true, .int32⟩, ⟨"text", true, .utf8⟩]

private def expectedBatches : List (List Row) :=
  [[
    [some (.int32 1), some (.utf8 "one")],
    [none, some (.utf8 "")],
    [some (.int32 (-7)), none],
    [some (.int32 2147483647), some (.utf8 "é")]
  ]]

private def fixtureObservation : Option (List Field × List (List Row)) := do
  let observed ← (FileReader.readRows {} feather).toOption
  return (observed.fields, observed.batches)

/- The existing pinned Arrow IPC V5 file is a valid carrier for this first
   uncompressed Feather-local framing profile. -/
#guard (readFooterSpan {} multi).isOk
#guard (readFooterSpan {} feather).isOk
#guard (FileReader.readRows {} feather).isOk
#guard (FileReader.readIndex {} feather).isOk
#guard fixtureObservation = some (expectedFields, expectedBatches)
#guard match FileReader.readRows {} (patch feather 448 1 255) with
  | .error (.malformed .invalidUtf8) => true
  | _ => false


/- Referenced footer and record payload corruption are rejected by the framing
   layer before a whole-file witness can be assembled. -/
#guard match readFooterSpan {} (patch multi (multi.len - 10) 4 (2^31)) with
  | .error (.malformed .metadataLength) => true
  | _ => false
#guard match readFooterSpan {} (patch multi 0 6 0) with
  | .error (.malformed .source) => true
  | _ => false

end Silmaril.Formats.Feather.V2
