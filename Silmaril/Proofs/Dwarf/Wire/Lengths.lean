module

public import Silmaril.Dwarf.Wire.Defs
import Silmaril.Proofs.Dwarf.Wire.Fields

public section
namespace Silmaril.Proofs.Dwarf.Wire
open Silmaril.Dwarf.Wire

theorem address_iff (e : Endian) (n : Nat) (c : Cursor) (v : Nat) (rest : Cursor) :
    address e n c = .ok (v, rest) ↔ n ∈ [1, 2, 4, 8] ∧ Field e n c v rest := by
  unfold address
  split <;> simp_all [uint_iff]

theorem offset_iff (e : Endian) (f : Format) (target : Section)
    (c : Cursor) (o : Offset) (rest : Cursor) :
    offset e f target c = .ok (o, rest) ↔
      o.sectionId = target ∧ Field e f.offsetSize c o.value rest := by
  rw [← uint_iff]
  cases o
  unfold offset
  split <;> simp_all <;> grind

theorem initialLength_iff (e : Endian) (c : Cursor) (f : Format) (n : Nat) (rest : Cursor) :
    initialLength e c = .ok ((f, n), rest) ↔ LengthFields e f c n rest := by
  constructor
  · unfold initialLength
    split
    · simp
    · rename_i v mid hv
      split
      · intro h
        cases h
        exact ⟨by assumption, (uint_iff ..).mp hv⟩
      · split
        · subst v
          split
          · simp
          · rename_i m tail hm
            intro h
            cases h
            exact ⟨mid, (uint_iff ..).mp hv, (uint_iff ..).mp hm⟩
        · simp
  · cases f with
    | dwarf32 =>
      rintro ⟨hn, hv⟩
      simp [initialLength, (uint_iff ..).mpr hv, hn]
    | dwarf64 =>
      rintro ⟨mid, hv, hm⟩
      simp [initialLength, (uint_iff ..).mpr hv, (uint_iff ..).mpr hm]

theorem length_span (e : Endian) (f : Format) (c : Cursor) (n : Nat) (rest : Cursor)
    (h : LengthFields e f c n rest) :
    Advanced c rest f.lengthSize ∧ n < 256 ^ f.offsetSize := by
  cases f with
  | dwarf32 =>
    obtain ⟨_, _, hp, hv, _⟩ := h
    exact ⟨hp.2.2.2, hv⟩
  | dwarf64 =>
    obtain ⟨mid, ⟨_, hp, _, _⟩, ⟨_, hq, hv, _⟩⟩ := h
    obtain ⟨a, b, d⟩ := hp.2.2.2
    obtain ⟨a', b', d'⟩ := hq.2.2.2
    exact ⟨⟨a'.trans a, b'.trans b, by simp [Format.lengthSize, d, d']⟩, hv⟩

theorem contribution_iff (e : Endian) (c : Cursor) (f : Format) (body rest : Cursor) :
    contribution e c = .ok ((f, body), rest) ↔
      ∃ mid, LengthFields e f c body.remaining mid ∧ Partition mid body rest body.remaining := by
  constructor
  · unfold contribution
    split
    · simp
    · rename_i fmt n mid hn
      split
      · simp
      · rename_i s tail hs
        intro h
        cases h
        have hp := (take_iff ..).mp hs
        have he : body.remaining = n := by simp [Cursor.remaining, hp.2.1, hp.2.2.1]
        rw [he]
        exact ⟨mid, (initialLength_iff ..).mp hn, hp⟩
  · rintro ⟨mid, hn, hp⟩
    simp [contribution, (initialLength_iff ..).mpr hn, (take_iff ..).mpr hp]

end Silmaril.Proofs.Dwarf.Wire
end
