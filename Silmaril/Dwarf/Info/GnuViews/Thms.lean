module

public import Silmaril.Dwarf.Info.GnuViews.Defs
import Silmaril.Proofs.Dwarf.Info.GnuViews.Forms

/-! # Exact forms and scope of the GNU view profile -/

public section
namespace Silmaril.Dwarf.Info.GnuViews

variable {p : Profile} {v : Version} {n f : Nat} {c : Class}

theorem baseline (old : p ≠ .gnuViews) :
    attributeClass p v n f = (baselineClasses p v n).find? (formClasses v f).contains :=
  Proofs.Dwarf.Info.GnuViews.baseline old

theorem unchanged (loc : n ≠ 0x2137) (entry : n ≠ 0x2138) :
    attributeClass .gnuViews v n f = attributeClass .gnuFlags v n f :=
  Proofs.Dwarf.Info.GnuViews.unchanged loc entry

theorem locviews_iff : attributeClass p v 0x2137 f = some c ↔
    p = .gnuViews ∧ v = .v5 ∧ f = 0x17 ∧ c = .loclistsptr :=
  Proofs.Dwarf.Info.GnuViews.locviews_iff

theorem entry_view_iff : attributeClass p v 0x2138 f = some c ↔
    p = .gnuViews ∧ v = .v5 ∧ f = 0x0b ∧ c = .constant :=
  Proofs.Dwarf.Info.GnuViews.entry_view_iff

variable {e : Wire.Endian} {src : Sections} {obj : Nat} {sp : Space}
variable {idx : Traversal.Index} {u : DebugUnit} {d : Die} {a : Attribute}

/-- On every DIE in a full interpretation, either name implies the new
profile, DWARF 5, exact unsigned payload and absence of a DIE reference. -/
theorem raw (trace : Traversal.Complete p e src obj sp idx) (hu : u ∈ idx.units)
    (hd : d ∈ u.entries) (ha : a ∈ d.attrs) (name : a.name = 0x2137 ∨ a.name = 0x2138) :
    p = .gnuViews ∧ u.header.version = .v5 ∧ a.reference? = none ∧
      ∃ n, a = ⟨0x2137, 0x17, .unsigned n⟩ ∨ a = ⟨0x2138, 0x0b, .unsigned n⟩ :=
  Proofs.Dwarf.Info.GnuViews.raw trace hu hd ha name

end Silmaril.Dwarf.Info.GnuViews
