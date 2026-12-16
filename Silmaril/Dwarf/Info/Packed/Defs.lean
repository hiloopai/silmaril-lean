module

public import Silmaril.Dwarf.Info.Packed.Payload
public import Silmaril.Dwarf.Info.Packed.Header

/-! # DWARF framing from packed pages -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Packed

/-- A reusable section view. Only the abbreviation section is expanded
during initialization. The Info image is needed only in statements. -/
structure Machine where
  info : View
  objectId : Nat
  space : Space
  tables : List Traversal.Table

def sections (info abbr : View) (sp : Space) : Sections :=
  fun k => if k == .abbrev then some abbr.image
    else if k == sp.sectionId then some info.image else none

def tables (p : Profile) (abbr : View) : Except Error (List Traversal.Table) :=
  match Traversal.scan p abbr.image with
  | .ok ts => .ok ts
  | .error _ => Traversal.scanWith true p abbr.image

def start (p : Profile) (info abbr : View) (obj : Nat) (sp : Space) : Except Error Machine :=
  (tables p abbr).map fun ts => ⟨info, obj, sp, ts⟩

/-- Interpretation in the original little-endian framing API. -/
def Machine.session (m : Machine) : Framing.Session :=
  ⟨.little, m.objectId, m.space, m.info.image, m.tables⟩

end Silmaril.Dwarf.Info.Packed
