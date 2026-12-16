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
  change data.data[i]? = some (data.data[i]?.getD 0)
  simp [getElem?_pos data.data i h]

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

variable {v : View} {data : ByteArray} {i n k : Nat}

theorem check_join (a : v.check data i n) (b : v.check data (i + n) k) : v.check data i (n + k) := by
  simp only [View.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at a b ⊢
  refine ⟨⟨by omega, by omega⟩, fun j lt => ?_⟩
  by_cases small : j < n
  · exact a.2 j small
  · have eq := b.2 (j - n) (by omega)
    rwa [show i + n + (j - n) = i + j by omega] at eq

theorem checked_image (size : data.size = v.size) (ok : v.check data 0 v.size) : v.Agrees data := by
  simp only [View.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq, Nat.zero_add] at ok
  exact ⟨size, ok.2⟩

theorem start_on {p : Profile} {info abbr : View} {obj : Nat} {sp : Space} {m : Machine}
    {sec : Sections} {a b : ByteArray} (ha : sec .abbrev = some a) (hb : sec sp.sectionId = some b)
    (aa : abbr.Agrees a) (bb : info.Agrees b) (ok : start p info abbr obj sp = .ok m) :
    Framing.start p .little sec obj sp = .ok m.session := by
  have ne : sp.sectionId ≠ .abbrev := by cases sp <;> decide
  simpa only [Framing.start, sections, beq_iff_eq, ne, ↓reduceIte, ha, hb,
    (agrees_iff ..).mp aa, (agrees_iff ..).mp bb] using start_ok ok

end Silmaril.Proofs.Dwarf.Info.Packed
