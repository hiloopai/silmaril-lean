module

import Silmaril.Formats.Feather.V1.Defs

@[expose] public section

namespace Silmaril.Formats.Feather.V1

open Silmaril

/- A 17-byte structural control with one metadata byte. The metadata is not
   interpreted as a CTable in this framing-only slice. -/
private def tiny : KBytes :=
  .leaf 17 0x3141454600000001aa0000000031414546

example : framing tiny := by
  refine ⟨{
    metadataStart := 8
    metadataLength := 1
    metadataBytes := .leaf 1 0xaa
    minimumSize := by decide
    inputWf := by rfl
    metadataPositive := by decide
    metadataStartBound := by decide
    metadataBounds := by decide
    metadataDisjoint := by decide
    metadataWf := by rfl
    metadataExact := by decide
    metadataLengthWord := by decide
    header := by decide
    footer := by decide }⟩

end Silmaril.Formats.Feather.V1
