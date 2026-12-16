module

public import Silmaril.Dwarf.Names.Index.Defs
import Silmaril.Proofs.Dwarf.Names.Grammar
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Names
open Silmaril.Dwarf.Names.Index Silmaril.Dwarf.Wire

theorem read_iff (e : Endian) (str : ByteArray) (profile : Profile) (c d : Cursor) (t : Table) :
    (read e str profile).run c = .ok (t, d) ↔ Encodes e str profile c t d := by
  unfold Encodes
  rw [← framed_iff]
  simp only [Silmaril.Dwarf.Names.Index.read, StateT.run]
  cases (framed e (body e str profile)).parser c with
  | error => simp
  | ok pair =>
    obtain ⟨u, v⟩ := pair
    simp only
    split <;> simp_all <;> grind

theorem span {e : Endian} {str : ByteArray} {profile : Profile} {c d : Cursor} {t : Table}
    (h : Encodes e str profile c t d) :
    c.pos < d.pos ∧ d.pos ≤ c.limit ∧ d.limit = c.limit ∧ d.data = c.data := by
  obtain ⟨_, f, n, mid, payload, stop, hl, hp, _⟩ := h
  obtain ⟨⟨hd, he, ha⟩, _⟩ := length_span _ _ _ _ _ hl
  obtain ⟨_, _, _, hd', he', ha'⟩ := hp
  have := d.bounded.1
  have pos : 0 < f.lengthSize := by cases f <;> decide
  exact ⟨by omega, by omega, he'.trans he, hd'.trans hd⟩

end Silmaril.Proofs.Dwarf.Names
end
