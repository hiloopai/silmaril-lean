module

public import Silmaril.Formats.Feather.Lattice.Lossless.Defs
public import Silmaril.Semantics.Relational.LosslessBridge.Thms

/-! Feather V1 bridge laws. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice

open Silmaril
open Silmaril.Relational
open Silmaril.Formats.Compression

/-- The KBytes point adapter has exactly the lawful shared-byte relation. -/
theorem toLosslessPoint_roundtrip {T : Type} (point : KBytes → T → Prop)
    (lawful : FormatRelation.Lawful (onOctets point)) :
    FormatRelation.ofLossless (toLosslessPoint point lawful) = onOctets point := by
  exact FormatRelation.ofLossless_toLossless (onOctets point) lawful

/-- The V1 adapter is intentionally conditional on whole-byte lawfulness. -/
theorem v1Point_lossless_of_lawful
    (lawful : FormatRelation.Lawful (onOctets V1Point)) :
    Lossless Table :=
  toLosslessPoint V1Point lawful

end Silmaril.Formats.Feather.Lattice
