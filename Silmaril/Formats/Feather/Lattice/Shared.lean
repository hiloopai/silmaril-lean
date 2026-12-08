module

public import Silmaril.Formats.Feather.Lattice.Thms
public import Silmaril.Semantics.Relational.FormatRelation.Defs
public import Silmaril.Formats.Feather.V2.Uncompressed
import Silmaril.Formats.Feather.V2.Thms
import Silmaril.Formats.Feather.V2.Mixed.Thms
import Silmaril.Proofs.Formats.Feather.V2.Uncompressed

/-! # The Feather version lattice on the shared octet carrier

Each point of `Lattice/Defs.lean` becomes a `FormatRelation Table` over
`Silmaril.Formats.Bytes`, through `kbytesOctets`:

* `v1Relation`, `v2Relation limits` and `v2HomogeneousRelation limits` are
  the points themselves;
* `eitherRelation limits := v1Relation ⊔ v2Relation limits`;
* `v1Magic` and `v2Magic` restrict to byte strings that start with `FEA1` or
  `ARROW1`. They are used only as restrictions; the lattice laws derive them
  from the wire judgments.

These are current profiles, not full Feather coverage. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice

open Silmaril Silmaril.Relational

def onOctets {T : Type} (point : KBytes → T → Prop) : FormatRelation T :=
  fun bytes table => ∃ input : KBytes, kbytesOctets input = bytes ∧ point input table

def v1Relation : FormatRelation Table := onOctets V1Point

def v1Int32Relation : FormatRelation Table := onOctets V1Int32Point

def v1PlainRelation : FormatRelation Table := onOctets V1PlainPoint

def v2Relation (limits : V2.Mixed.Limits) : FormatRelation Table := onOctets (V2Point limits)

def v2HomogeneousRelation (limits : V2.Mixed.Limits) : FormatRelation Table :=
  onOctets (V2HomogeneousPoint limits)

def eitherRelation (limits : V2.Mixed.Limits) : FormatRelation Table :=
  v1Relation ⊔ v2Relation limits

def v1Magic : FormatRelation Table := fun bytes _ => bytes.toList.take 4 = v1MagicBytes

def v2Magic : FormatRelation Table := fun bytes _ => bytes.toList.take 6 = v2MagicBytes

theorem octets_toList (input : KBytes) : (kbytesOctets input).toList = input.toList := by
  simp [kbytesOctets]

theorem v1Relation_magic {bytes : Silmaril.Formats.Bytes} {table : Table}
    (valid : v1Relation bytes table) : v1Magic bytes table := by
  obtain ⟨input, rfl, point⟩ := valid
  have := v1_magic point
  simpa [v1Magic, V1Magic, octets_toList] using this

theorem v2Relation_magic {limits : V2.Mixed.Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Table} (valid : v2Relation limits bytes table) : v2Magic bytes table := by
  obtain ⟨input, rfl, point⟩ := valid
  have := v2_magic point
  simpa [v2Magic, V2Magic, octets_toList] using this

theorem magic_exclusive {bytes : Silmaril.Formats.Bytes} {left right : Table}
    (v1 : v1Magic bytes left) (v2 : v2Magic bytes right) : False := by
  have shorter : (bytes.toList.take 6).take 4 = bytes.toList.take 4 := by simp [List.take_take]
  simp only [v1Magic, v2Magic] at v1 v2
  rw [v2, v1] at shorter
  exact absurd shorter (by decide)

/-- The union, read pointwise. -/
theorem either_apply {limits : V2.Mixed.Limits} {bytes : Silmaril.Formats.Bytes}
    {table : Table} :
    eitherRelation limits bytes table ↔ v1Relation bytes table ∨ v2Relation limits bytes table :=
  Iff.rfl

theorem v1_le_either {limits : V2.Mixed.Limits} : v1Relation ≤ eitherRelation limits :=
  FormatRelation.le_iff.mpr fun _ _ valid => either_apply.mpr (Or.inl valid)

theorem v2_le_either {limits : V2.Mixed.Limits} : v2Relation limits ≤ eitherRelation limits :=
  FormatRelation.le_iff.mpr fun _ _ valid => either_apply.mpr (Or.inr valid)

/-- No byte string is in both version points. -/
theorem v1_v2_exclusive {limits : V2.Mixed.Limits} {bytes : Silmaril.Formats.Bytes}
    {left right : Table} (v1 : v1Relation bytes left) (v2 : v2Relation limits bytes right) :
    False :=
  magic_exclusive (v1Relation_magic v1) (v2Relation_magic v2)

/-- Restricting the union to the V1 magic gives the V1 point. -/
theorem either_inf_v1 {limits : V2.Mixed.Limits} :
    eitherRelation limits ⊓ v1Magic = v1Relation := by
  funext bytes table
  apply propext
  rw [FormatRelation.inf_apply, either_apply]
  constructor
  · rintro ⟨valid | valid, magic⟩
    · exact valid
    · exact (magic_exclusive magic (v2Relation_magic valid)).elim
  · intro valid
    exact ⟨Or.inl valid, v1Relation_magic valid⟩

/-- Restricting the union to the V2 magic gives the V2 point. -/
theorem either_inf_v2 {limits : V2.Mixed.Limits} :
    eitherRelation limits ⊓ v2Magic = v2Relation limits := by
  funext bytes table
  apply propext
  rw [FormatRelation.inf_apply, either_apply]
  constructor
  · rintro ⟨valid | valid, magic⟩
    · exact (magic_exclusive (v1Relation_magic valid) magic).elim
    · exact valid
  · intro valid
    exact ⟨Or.inr valid, v2Relation_magic valid⟩

/-- The V1 INT32 subprofile is inside the PLAIN subprofile. -/
theorem v1Int32_le_plain : v1Int32Relation ≤ v1PlainRelation :=
  FormatRelation.le_iff.mpr fun _ _ ⟨input, octets, point⟩ =>
    ⟨input, octets, int32_le_plain point⟩

/-- The V1 PLAIN subprofile is inside the V1 point. -/
theorem v1Plain_le_v1 : v1PlainRelation ≤ v1Relation :=
  FormatRelation.le_iff.mpr fun _ _ ⟨input, octets, point⟩ => ⟨input, octets, plain_le_v1 point⟩

/-- The V1 INT32 subprofile is inside the V1 point. -/
theorem v1Int32_le_v1 : v1Int32Relation ≤ v1Relation :=
  FormatRelation.le_iff.mpr fun _ _ ⟨input, octets, point⟩ => ⟨input, octets, int32_le_v1 point⟩

theorem homogeneous_le_v2 {limits : V2.Mixed.Limits} :
    v2HomogeneousRelation limits ≤ v2Relation limits :=
  FormatRelation.le_iff.mpr fun _ _ ⟨input, octets, point⟩ => ⟨input, octets, homogeneous_le point⟩

/-- The PyArrow uncompressed V2 fixture is in the V2 point, through reader
soundness and the per-record policy. -/
theorem v2_uncompressed_fixture :
    v2Relation {} (kbytesOctets V2.Uncompressed.feather) V2.Uncompressed.expected.flatten :=
  ⟨_, rfl, _, V2.Mixed.join_le (.inl (V2.readRows_sound
    Proofs.Formats.Feather.V2.Uncompressed.feather_readRows)), rfl⟩

end Silmaril.Formats.Feather.Lattice
