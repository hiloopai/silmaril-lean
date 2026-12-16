module

public import Silmaril.Dwarf.Info.Packed.Defs
import Silmaril.Proofs.Dwarf.Info.Packed.Bytes

public section
namespace Silmaril.Proofs.Dwarf.Info.Packed

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed

theorem agrees_iff (v : View) (data : ByteArray) : v.Agrees data ↔ v.image = data := by
  constructor
  · rintro ⟨size, eq⟩
    have im := image v
    apply ByteArray.ext
    apply Array.ext (im.1.trans size.symm)
    intro i a b
    have h : i < v.size := by rw [← size]; exact b
    exact (getElem?_eq_some_iff.mp (im.2 i h)).2.trans (getElem?_eq_some_iff.mp (eq i h)).2.symm
  · rintro rfl; exact image v

theorem ofBytes (data : ByteArray) : (View.ofBytes data).image = data := by
  apply (agrees_iff ..).mp
  refine ⟨rfl, fun i h => ?_⟩
  change i < data.data.size at h
  simp [View.ofBytes, getElem?_pos data.data i h]

theorem start_ok {p : Profile} {info abbr : View} {obj : Nat} {sp : Space} {m : Machine}
    (ok : start p info abbr obj sp = .ok m) :
    Framing.start p .little (sections info abbr sp) obj sp = .ok m.session := by
  have ne : sp.sectionId ≠ .abbrev := by cases sp <;> decide
  simp only [Framing.start, sections, beq_iff_eq, ne, ↓reduceIte]
  unfold start tables at ok
  cases h : Traversal.scan p abbr.image <;> simp only [h, Except.map] at ok
  · cases g : Traversal.scanWith true p abbr.image <;> simp [g] at ok
    subst m
    simp [Machine.session, Except.map]
  · cases ok; rfl

end Silmaril.Proofs.Dwarf.Info.Packed
