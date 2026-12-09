module

public import Silmaril.Formats.Feather.V2.Lz4.Thms
public import Silmaril.Semantics.Relational.FormatRelation.Defs

/-! The BUFFER/LZ4_FRAME point over the shared octet carrier. It has the same
type as `V2.sharedRelation`, `FormatRelation AbstractTable`. It is a separate
point and does not extend the uncompressed relation. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Lz4

open Silmaril.Relational

def sharedRelation (limits : Limits) : FormatRelation AbstractTable :=
  fun bytes table => ∃ input : KBytes, kbytesOctets input = bytes ∧ Rel limits input table

theorem sharedRelation_of_rel {limits : Limits} {input : KBytes} {table : AbstractTable}
    (valid : Rel limits input table) : sharedRelation limits (kbytesOctets input) table :=
  ⟨input, rfl, valid⟩

theorem sharedRelation_of_readFile {limits : Limits} {input : KBytes} {table : AbstractTable}
    (read : readFile limits input = .ok table) :
    sharedRelation limits (kbytesOctets input) table :=
  sharedRelation_of_rel (readFile_sound read)

/-- The default row view: record-batch cuts forgotten, schema, nulls and row
order kept. -/
def defaultRowsRelation (limits : Limits) : FormatRelation FlatTable :=
  FormatRelation.image AbstractTable.flatten (sharedRelation limits)

def defaultRowsHom (limits : Limits) :
    FormatObject.Hom ⟨AbstractTable, sharedRelation limits⟩
      ⟨FlatTable, defaultRowsRelation limits⟩ :=
  FormatRelation.imageHom AbstractTable.flatten (sharedRelation limits)

end Silmaril.Formats.Feather.V2.Lz4
