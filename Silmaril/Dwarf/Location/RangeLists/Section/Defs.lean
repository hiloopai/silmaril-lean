module

public import Silmaril.Dwarf.Location.RangeLists.Directory.Defs
public import Silmaril.Dwarf.Tables.Defs

/-! # Find a list contribution in relocated, section-relative input -/

@[expose] public section

namespace Silmaril.Dwarf.Location.RangeLists

/-- Direct references point into the payload. Indexed references identify
the contribution by the first byte of its offset array. -/
def coordinate : ListRef → Wire.Offset
  | .direct off => off
  | .indexed base _ => base

abbrev Sections := Wire.Section → Option ByteArray

/-- Select only the section for this kind and version. V5 requires a
complete sequence of initial-length fields and the CU's format. -/
def sectionCursor (sections : Sections) (kind : ListKind) (v : Version)
    (fmt : Wire.Format) (ref : ListRef) : Except Tables.SelectionError Wire.Cursor :=
  let off := coordinate ref
  if off.sectionId ≠ kind.sectionId v then .error .unsupportedSection
  else match v with
  | .v4 =>
    match sections off.sectionId with
    | none => .error (.field .missingSection)
    | some data => .ok (.ofBytes data)
  | .v5 => do return (← Tables.locate .little sections .body off fmt).whole

def Origin (sections : Sections) (kind : ListKind) (v : Version) (fmt : Wire.Format)
    (ref : ListRef) (c : Wire.Cursor) : Prop :=
  let off := coordinate ref
  off.sectionId = kind.sectionId v ∧ ∃ data, sections off.sectionId = some data ∧
    match v with
    | .v4 => c = .ofBytes data
    | .v5 => ∃ blocks b, Tables.Blocks .little (.ofBytes data) blocks ∧ b ∈ blocks ∧
        b.body.pos ≤ off.value ∧ off.value < b.body.limit ∧ b.format = fmt ∧ c = b.whole

end Silmaril.Dwarf.Location.RangeLists
