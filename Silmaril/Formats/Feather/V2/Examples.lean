module

import Silmaril.Formats.Feather.V2.Defs
import Silmaril.Formats.Feather.V2.Thms
public meta import Silmaril.Formats.Arrow.FileReader.Defs
import Silmaril.Formats.Arrow.MixedFlat.File.Fixture
meta import Silmaril.Formats.Arrow.MixedFlat.File.Fixture
import Silmaril.Formats.Feather.V2.Fixture
meta import Silmaril.Formats.Feather.V2.Fixture
import Silmaril.Formats.Feather.V2.Uncompressed
meta import Silmaril.Formats.Feather.V2.Uncompressed
import Silmaril.Proofs.Formats.Feather.V2.Uncompressed

open Silmaril Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Arrow.MixedFlat.File.Fixture
open Silmaril.Formats.Feather.V2.Fixture
open Silmaril.Formats.Feather.V2.Uncompressed

namespace Silmaril.Formats.Feather.V2


private def patch (bytes : KBytes) (offset width value : Nat) : KBytes :=
  bytes.slice 0 offset ++ .leaf width value ++ bytes.slice (offset + width) (bytes.len - (offset + width))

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

/-! Kernel theorems for the uncompressed fixture. The `#guard` lines above are
compiled tests. -/

/-- The reader returns exactly the expected ordered fields, batches and cells,
evaluated by the kernel. -/
theorem feather_readRows :
    FileReader.readRows {} feather = .ok ⟨expectedFields, expectedBatches⟩ :=
  Proofs.Formats.Feather.V2.Uncompressed.feather_readRows

/-- The exact fixture bytes are in the uncompressed whole-file relation with the
expected table, by reader soundness. -/
theorem feather_rel : Rel {} feather expected :=
  readRows_sound feather_readRows

theorem feather_flat : flattenRel {} feather expected.flatten :=
  ⟨expected, feather_rel, rfl⟩

end Silmaril.Formats.Feather.V2
