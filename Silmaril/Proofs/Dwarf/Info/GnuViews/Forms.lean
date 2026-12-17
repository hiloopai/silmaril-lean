module

public import Silmaril.Dwarf.Info.GnuViews.Defs

public section
namespace Silmaril.Proofs.Dwarf.Info.GnuViews

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.GnuViews

variable {p : Profile} {v : Version} {n f : Nat} {c : Class}

theorem baseline [Original p] (old : p ≠ .gnuViews) :
    attributeClass p v n f = (baselineClasses p v n).find? (formClasses v f).contains := by
  simp [attributeClass, classes, old, Original.narrow (p := p)]

theorem unchanged (loc : n ≠ 0x2137) (entry : n ≠ 0x2138) :
    attributeClass .gnuViews v n f = attributeClass .gnuFlags v n f := by
  simp [attributeClass, classes, loc, entry]

theorem locviews_iff [Original p] : attributeClass p v 0x2137 f = some c ↔
    p = .gnuViews ∧ v = .v5 ∧ f = 0x17 ∧ c = .loclistsptr := by
  have empty (p : Profile) (v : Version) : baselineClasses p v 0x2137 = [] := by
    cases v <;> cases p <;> rfl
  have hit : attributeClass .gnuViews .v5 0x2137 0x17 = some .loclistsptr := by decide +kernel
  by_cases mode : p = .gnuViews
  · subst p
    cases v <;> by_cases form : f = 0x17
    · simp [attributeClass, classes, empty, form]
    · simp [attributeClass, form]
    · simp [form, hit]; exact eq_comm
    · simp [attributeClass, form]
  · simp [baseline mode, empty, mode]

theorem entry_view_iff [Original p] : attributeClass p v 0x2138 f = some c ↔
    p = .gnuViews ∧ v = .v5 ∧ f = 0x0b ∧ c = .constant := by
  have empty (p : Profile) (v : Version) : baselineClasses p v 0x2138 = [] := by
    cases v <;> cases p <;> rfl
  have hit : attributeClass .gnuViews .v5 0x2138 0x0b = some .constant := by decide +kernel
  by_cases mode : p = .gnuViews
  · subst p
    cases v <;> by_cases form : f = 0x0b
    · simp [attributeClass, classes, empty, form]
    · simp [attributeClass, form]
    · simp [form, hit]; exact eq_comm
    · simp [attributeClass, form]
  · simp [baseline mode, empty, mode]

private theorem forest {h : Header} {pos : Nat} {ps : List Nat} {xs : List Event}
    (wf : Forest p h pos ps xs) :
    ∀ d ∈ xs.filterMap Event.die?, ∀ a ∈ d.attrs, a.compatible p h := by
  induction wf with
  | done => simp
  | close _ _ ih => exact ih
  | entry fits _ _ ih =>
    simp only [List.filterMap_cons, Event.die?, List.forall_mem_cons]
    exact ⟨fits.2.2.2.2.2.2.2, ih⟩

private theorem unit_wf {obj limit pos : Nat} {sp : Space} {us : List DebugUnit}
    (h : Covers p obj sp limit pos us) : ∀ u ∈ us, u.WellFormed p := by
  induction us generalizing pos with
  | nil => simp
  | cons u us ih =>
    simp only [List.forall_mem_cons]
    exact ⟨h.2.1, ih h.2.2⟩

variable {e : Wire.Endian} {src : Sections} {obj : Nat} {sp : Space}
variable {idx : Traversal.Index} {u : DebugUnit} {d : Die} {a : Attribute}

theorem compatible (trace : Traversal.Complete p e src obj sp idx) (hu : u ∈ idx.units)
    (hd : d ∈ u.entries) (ha : a ∈ d.attrs) : a.compatible p u.header := by
  obtain ⟨_, _, _, _, _, cov, _⟩ := trace
  have wf := unit_wf cov u hu
  rcases List.mem_cons.mp hd with rfl | child
  · exact wf.2.1.2.2.2.2.2.2.2 a ha
  · exact forest wf.2.2 d child a ha

theorem raw [Original p] (trace : Traversal.Complete p e src obj sp idx) (hu : u ∈ idx.units)
    (hd : d ∈ u.entries) (ha : a ∈ d.attrs) (name : a.name = 0x2137 ∨ a.name = 0x2138) :
    p = .gnuViews ∧ u.header.version = .v5 ∧ a.reference? = none ∧
      ∃ n, a = ⟨0x2137, 0x17, .unsigned n⟩ ∨ a = ⟨0x2138, 0x0b, .unsigned n⟩ := by
  have compatible := compatible trace hu hd ha
  simp only [Attribute.compatible, Bool.and_eq_true] at compatible
  obtain ⟨cls, h⟩ := Option.isSome_iff_exists.mp compatible.1.1
  have payload := compatible.2
  obtain ⟨nm, form, value⟩ := a
  rcases name with loc | ent
  · change nm = _ at loc
    subst nm
    obtain ⟨prof, ver, fe, _⟩ := locviews_iff.mp h
    change form = _ at fe
    subst form
    cases value <;> try contradiction
    exact ⟨prof, ver, rfl, _, .inl rfl⟩
  · change nm = _ at ent
    subst nm
    obtain ⟨prof, ver, fe, _⟩ := entry_view_iff.mp h
    change form = _ at fe
    subst form
    cases value <;> try contradiction
    exact ⟨prof, ver, rfl, _, .inr rfl⟩

end Silmaril.Proofs.Dwarf.Info.GnuViews
