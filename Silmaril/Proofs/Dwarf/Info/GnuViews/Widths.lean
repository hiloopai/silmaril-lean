module

public import Silmaril.Dwarf.Info.GnuViews.Defs
import Silmaril.Proofs.Dwarf.Info.GnuViews.Forms

public section
namespace Silmaril.Proofs.Dwarf.Info.GnuViews

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.GnuViews

variable {p : Profile} {v : Version} {n f : Nat} {c : Class} {w : Width}

theorem ofForm_iff : Width.ofForm f = some w ↔ f = w.form := by
  constructor
  · unfold Width.ofForm
    split <;> simp_all [Width.form] <;> rintro rfl <;> rfl
  · intro eq; subst f; cases w <;> rfl

theorem other_names (other : n ≠ 0x2138) :
    attributeClass .gnuViewsWide v n f = attributeClass .gnuViews v n f := by
  simp [attributeClass, classes, other]

theorem locviews_all : attributeClass p v 0x2137 f = some c ↔
    (p = .gnuViews ∨ p = .gnuViewsWide) ∧ v = .v5 ∧ f = 0x17 ∧ c = .loclistsptr := by
  by_cases ext : p = .gnuViewsWide
  · subst p
    rw [other_names (by decide), locviews_iff]
    simp
  · have : Original p := ⟨ext⟩
    simp [locviews_iff, ext]

private theorem wide_form : attributeClass .gnuViewsWide v 0x2138 f = some c ↔
    v = .v5 ∧ c = .constant ∧ ∃ w : Width, f = w.form := by
  cases lookup : Width.ofForm f with
  | none =>
    have bad : ¬ ∃ w : Width, f = w.form := by
      rintro ⟨w, eq⟩
      have := ofForm_iff.mpr eq
      rw [lookup] at this
      contradiction
    simp [attributeClass, lookup, bad]
  | some w =>
    have form := ofForm_iff.mp lookup
    subst f
    have found : ∃ x : Width, w.form = x.form := ⟨w, rfl⟩
    cases v with
    | v4 =>
      have miss : attributeClass .gnuViewsWide .v4 0x2138 w.form = none := by cases w <;> rfl
      simp [miss]
    | v5 =>
      have hit : attributeClass .gnuViewsWide .v5 0x2138 w.form = some .constant := by cases w <;> rfl
      simp [hit, found]; exact eq_comm

theorem entry_view_all : attributeClass p v 0x2138 f = some c ↔
    v = .v5 ∧ c = .constant ∧ ((p = .gnuViews ∧ f = 0x0b) ∨
      (p = .gnuViewsWide ∧ ∃ w : Width, f = w.form)) := by
  by_cases ext : p = .gnuViewsWide
  · subst p; simp [wide_form]
  · have : Original p := ⟨ext⟩
    rw [entry_view_iff]; simp [ext, and_comm, and_left_comm]

variable {e : Wire.Endian} {src : Sections} {obj : Nat} {sp : Space}
variable {idx : Traversal.Index} {u : DebugUnit} {d : Die} {a : Attribute}

theorem raw_all (trace : Traversal.Complete p e src obj sp idx) (hu : u ∈ idx.units)
    (hd : d ∈ u.entries) (ha : a ∈ d.attrs) (name : a.name = 0x2137 ∨ a.name = 0x2138) :
    (p = .gnuViews ∨ p = .gnuViewsWide) ∧ u.header.version = .v5 ∧ a.reference? = none ∧
      ∃ n, a = ⟨0x2137, 0x17, .unsigned n⟩ ∨
        ∃ w : Width, a = ⟨0x2138, w.form, .unsigned n⟩ ∧ (p = .gnuViews → w = .data1) := by
  by_cases ext : p = .gnuViewsWide
  · subst p
    have ok := compatible trace hu hd ha
    simp only [Attribute.compatible, Bool.and_eq_true] at ok
    obtain ⟨cls, hit⟩ := Option.isSome_iff_exists.mp ok.1.1
    have payload := ok.2
    obtain ⟨nm, form, value⟩ := a
    rcases name with loc | ent
    · change nm = _ at loc
      subst nm
      obtain ⟨_, ver, fe, _⟩ := locviews_all.mp hit
      change form = _ at fe
      subst form
      cases value <;> try contradiction
      exact ⟨.inr rfl, ver, rfl, _, .inl rfl⟩
    · change nm = _ at ent
      subst nm
      obtain ⟨ver, _, w, fe⟩ := wide_form.mp hit
      change form = _ at fe
      subst form
      have noRef : (Attribute.mk 0x2138 w.form value).reference? = none := by
        cases w <;> cases value <;> rfl
      cases value with
      | signed => cases w <;> contradiction
      | octets => cases w <;> contradiction
      | unsigned n => exact ⟨.inr rfl, ver, noRef, n, .inr ⟨w, rfl, by simp⟩⟩
  · have : Original p := ⟨ext⟩
    obtain ⟨prof, ver, noRef, n, field⟩ := raw trace hu hd ha name
    refine ⟨.inl prof, ver, noRef, n, ?_⟩
    exact field.imp_right (fun eq => ⟨.data1, eq, fun _ => rfl⟩)

end Silmaril.Proofs.Dwarf.Info.GnuViews
