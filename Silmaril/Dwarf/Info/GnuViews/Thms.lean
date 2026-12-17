module

public import Silmaril.Dwarf.Info.GnuViews.Defs
public import Silmaril.Dwarf.Info.GnuViews.Wide.Thms
import Silmaril.Proofs.Dwarf.Info.GnuViews.Forms
import Silmaril.Proofs.Dwarf.Info.GnuViews.Pairs
import Silmaril.Proofs.Dwarf.Info.GnuViews.Widths

/-! # Exact forms and scope of the GNU view profile -/

public section
namespace Silmaril.Dwarf.Info.GnuViews

variable {p : Profile} {v : Version} {n f : Nat} {c : Class}

theorem baseline [Original p] (old : p ≠ .gnuViews) :
    attributeClass p v n f = (baselineClasses p v n).find? (formClasses v f).contains :=
  Proofs.Dwarf.Info.GnuViews.baseline old

theorem unchanged (loc : n ≠ 0x2137) (entry : n ≠ 0x2138) :
    attributeClass .gnuViews v n f = attributeClass .gnuFlags v n f :=
  Proofs.Dwarf.Info.GnuViews.unchanged loc entry

theorem locviews_iff [Original p] : attributeClass p v 0x2137 f = some c ↔
    p = .gnuViews ∧ v = .v5 ∧ f = 0x17 ∧ c = .loclistsptr :=
  Proofs.Dwarf.Info.GnuViews.locviews_iff

theorem entry_view_iff [Original p] : attributeClass p v 0x2138 f = some c ↔
    p = .gnuViews ∧ v = .v5 ∧ f = 0x0b ∧ c = .constant :=
  Proofs.Dwarf.Info.GnuViews.entry_view_iff

variable {e : Wire.Endian} {src : Sections} {obj : Nat} {sp : Space}
variable {idx : Traversal.Index} {u : DebugUnit} {d : Die} {a : Attribute}

/-- On every DIE in a full interpretation, either name implies the new
profile, DWARF 5, exact unsigned payload and absence of a DIE reference. -/
theorem raw [Original p] (trace : Traversal.Complete p e src obj sp idx) (hu : u ∈ idx.units)
    (hd : d ∈ u.entries) (ha : a ∈ d.attrs) (name : a.name = 0x2137 ∨ a.name = 0x2138) :
    p = .gnuViews ∧ u.header.version = .v5 ∧ a.reference? = none ∧
      ∃ n, a = ⟨0x2137, 0x17, .unsigned n⟩ ∨ a = ⟨0x2138, 0x0b, .unsigned n⟩ :=
  Proofs.Dwarf.Info.GnuViews.raw trace hu hd ha name

variable {h : Header} {x : Pair} {us : List DebugUnit}

theorem project_iff : project h d a = some x ↔ Applies h d a x :=
  Proofs.Dwarf.Info.GnuViews.project_iff

theorem pair_members (ok : Applies h d a x) :
    x.source ∈ d.attrs ∧ x.companion ∈ d.attrs ∧
      x.source.reference? = none ∧ x.companion.reference? = none :=
  Proofs.Dwarf.Info.GnuViews.pair_members ok

theorem check_iff : check us ↔ Applicable us :=
  Proofs.Dwarf.Info.GnuViews.check_iff

theorem decode_iff : GnuViews.decode e src obj sp = .ok idx ↔
    Traversal.decode .gnuViews e src obj sp = .ok idx ∧ Applicable idx.units :=
  Proofs.Dwarf.Info.GnuViews.decode_iff

/-- Covers all DIEs, even in a separately obtained complete interpretation. -/
theorem complete (ok : GnuViews.decode e src obj sp = .ok idx) :
    Traversal.Complete .gnuViews e src obj sp idx ∧
      ∀ alt, Traversal.Complete .gnuViews e src obj sp alt → Applicable alt.units :=
  Proofs.Dwarf.Info.GnuViews.complete ok

/-! ## Form classification across all profiles -/

variable {w : Width}

theorem ofForm_iff : Width.ofForm f = some w ↔ f = w.form :=
  Proofs.Dwarf.Info.GnuViews.ofForm_iff

theorem other_names (other : n ≠ 0x2138) :
    attributeClass .gnuViewsWide v n f = attributeClass .gnuViews v n f :=
  Proofs.Dwarf.Info.GnuViews.other_names other

theorem locviews_all : attributeClass p v 0x2137 f = some c ↔
    (p = .gnuViews ∨ p = .gnuViewsWide) ∧ v = .v5 ∧ f = 0x17 ∧ c = .loclistsptr :=
  Proofs.Dwarf.Info.GnuViews.locviews_all

theorem entry_view_all : attributeClass p v 0x2138 f = some c ↔
    v = .v5 ∧ c = .constant ∧ ((p = .gnuViews ∧ f = 0x0b) ∨
      (p = .gnuViewsWide ∧ ∃ w : Width, f = w.form)) :=
  Proofs.Dwarf.Info.GnuViews.entry_view_all

theorem raw_all (trace : Traversal.Complete p e src obj sp idx) (hu : u ∈ idx.units)
    (hd : d ∈ u.entries) (ha : a ∈ d.attrs) (name : a.name = 0x2137 ∨ a.name = 0x2138) :
    (p = .gnuViews ∨ p = .gnuViewsWide) ∧ u.header.version = .v5 ∧ a.reference? = none ∧
      ∃ n, a = ⟨0x2137, 0x17, .unsigned n⟩ ∨
        ∃ w : Width, a = ⟨0x2138, w.form, .unsigned n⟩ ∧ (p = .gnuViews → w = .data1) :=
  Proofs.Dwarf.Info.GnuViews.raw_all trace hu hd ha name

end Silmaril.Dwarf.Info.GnuViews
