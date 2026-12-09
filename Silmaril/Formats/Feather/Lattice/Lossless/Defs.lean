module

public import Silmaril.Formats.Feather.Lattice.Shared
public import Silmaril.Semantics.Relational.LosslessBridge.Defs

/-! Feather V1's KBytes-to-octets bridge.

The existing V1 points are stated over `KBytes`, because framing and physical
wire witnesses need the source tree and its cached bounds.  `onOctets` embeds
those points into the shared `Formats.Bytes` relation by existentially retaining
the exact KBytes source and its `kbytesOctets` equality.  No structural KBytes
equality is inferred from equal octets.
-/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice

open Silmaril
open Silmaril.Relational
open Silmaril.Formats.Compression

/-- A lawful KBytes point can be packaged as a Lossless table encoding after its
content-congruence proof is supplied. -/
def toLosslessPoint {T : Type} (point : KBytes → T → Prop)
    (lawful : FormatRelation.Lawful (onOctets point)) :
    Lossless T :=
  FormatRelation.toLossless (onOctets point) lawful

/-- The bridge retains the KBytes witness and its fixed octet embedding. -/
theorem toLosslessPoint_spec {T : Type} {point : KBytes → T → Prop}
    {lawful : FormatRelation.Lawful (onOctets point)}
    {stored : List UInt8} {table : T} :
    (toLosslessPoint point lawful).rel stored table ↔
      ∃ input : KBytes, input.toList = stored ∧ point input table := by
  simp only [toLosslessPoint, FormatRelation.toLossless, onOctets]
  constructor
  · rintro ⟨input, equal, point⟩
    refine ⟨input, ?_, point⟩
    have lists := congrArg Silmaril.Formats.Bytes.toList equal
    simpa [kbytesOctets, octets_toList] using lists
  · rintro ⟨input, equal, point⟩
    refine ⟨input, ?_, point⟩
    apply Silmaril.Formats.Bytes.ext
    simpa [kbytesOctets, octets_toList] using equal

/-- A V1 point witness remains an explicit physical source witness after the
shared byte conversion. Metadata, physical cells and the logical table are
kept in the underlying `V1.Category.Wire` judgment. -/
theorem v1Point_witness {input : KBytes} {table : Table}
    (valid : V1Point input table) :
    ∃ framing : V1.LegacyFraming input, ∃ metadata : V1.Table,
      ∃ kinds : List V1.Category.Kind,
      ∃ columns,
        V1.Category.Wire framing metadata kinds columns table := by
  exact valid

end Silmaril.Formats.Feather.Lattice
