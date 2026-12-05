module

public import Silmaril.Formats.Feather.V2.Defs
public import Silmaril.Semantics.Relational.FormatRelation.Defs

@[expose] public section

namespace Silmaril.Formats.Feather.V2

open Silmaril.Relational Silmaril.Formats.Arrow

/- The shared carrier bridge uses the repository's proved `KBytes` octet
   normalization. The Feather relation remains indexed by the kernel-readable
   carrier until reader soundness supplies a witness. -/
def sharedRelation (limits : ObservationLimits) : FormatRelation AbstractTable :=
  fun bytes table => ∃ input : KBytes, kbytesOctets input = bytes ∧ Rel limits input table

theorem sharedRelation_of_rel {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (valid : Rel limits input table) :
    sharedRelation limits (kbytesOctets input) table :=
  ⟨input, rfl, valid⟩

theorem sharedRelation_of_wire {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table) :
    sharedRelation limits (kbytesOctets input) table :=
  sharedRelation_of_rel (Rel.intro wire)

def defaultRowsRelation (limits : ObservationLimits) : FormatRelation FlatTable :=
  FormatRelation.image AbstractTable.flatten (sharedRelation limits)

def defaultRowsHom (limits : ObservationLimits) :
    FormatObject.Hom ⟨AbstractTable, sharedRelation limits⟩
      ⟨FlatTable, defaultRowsRelation limits⟩ :=
  FormatRelation.imageHom AbstractTable.flatten (sharedRelation limits)

def transportedFlattenRelation (limits : ObservationLimits) : FormatRelation FlatTable :=
  fun bytes table => ∃ input : KBytes, kbytesOctets input = bytes ∧ flattenRel limits input table

theorem defaultRowsRelation_iff_transport {limits : ObservationLimits}
    {bytes : Silmaril.Formats.Bytes} {table : FlatTable} :
    defaultRowsRelation limits bytes table ↔ transportedFlattenRelation limits bytes table := by
  constructor
  · rintro ⟨source, rfl, input, octets, valid⟩
    exact ⟨input, octets, source, valid, rfl⟩
  · rintro ⟨input, octets, source, valid, rfl⟩
    exact ⟨source, rfl, input, octets, valid⟩

end Silmaril.Formats.Feather.V2
