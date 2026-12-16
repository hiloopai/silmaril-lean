module

public import Silmaril.Dwarf.Info.Packed.Bytes
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Info.Packed

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed
open Wire (Cursor)
variable {v : View} {data : ByteArray} {c : Cursor} {n pos j : Nat}

theorem image (v : View) : v.Agrees v.image := by
  constructor
  · simp [View.image, ByteArray.size]
  · intro i hi
    simp [View.image, hi]

private theorem digits_eq (h : v.Agrees data) (lim : pos + n ≤ data.size) :
    v.digits pos n = (data.data.toList.drop pos).take n := by
  induction n generalizing pos with
  | zero => simp [View.digits]
  | succ n ih =>
    have a := h.2 pos (by have := h.1; omega)
    have b : pos < data.data.toList.length := by
      simp only [Array.length_toList]
      change pos < data.size
      omega
    rw [View.digits, ih (by omega), List.drop_eq_getElem_cons b, List.take_succ_cons]
    simp only [Array.getElem_toList]
    have := (getElem?_eq_some_iff.mp a).2
    rw [this]

theorem slice (h : v.Agrees data) (lim : pos + n ≤ data.size) :
    (data.extract pos (pos + n)).data.toList = v.digits pos n := by
  rw [digits_eq h lim, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  simp

theorem uint (h : v.Agrees c.data) (lim : c.pos + n ≤ c.limit) :
    ∃ r, Wire.Field .little n c (v.uint c.pos n) r ∧ Wire.Advanced c r n := by
  have bounds := c.bounded.2
  let r : Cursor := ⟨c.data, c.pos + n, c.limit, lim, bounds⟩
  let a : Cursor := ⟨c.data, c.pos, c.pos + n, by omega, by omega⟩
  have bytes : a.bytes = v.digits c.pos n := by
    rw [Wire.bytes_slice, digits_eq h (by omega)]
    simp [a, Cursor.remaining]
  have take : Wire.take n c = .ok (a, r) := (Wire.take_iff ..).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨r, (Wire.uint_iff ..).mp ?_, rfl, rfl, rfl⟩
  simp [Wire.uint, take, bytes, View.uint]

theorem leb {fuel : Nat} {ds : Wire.Leb} (h : v.Agrees c.data)
    (ok : v.leb c.limit fuel c.pos = some (ds, j)) :
    ∃ r, Wire.LebField fuel c ds r ∧ r.pos = j := by
  have aux : ∃ r, Wire.readLeb fuel c = .ok (ds, r) ∧ r.pos = j := by
    induction fuel generalizing c ds with
    | zero => contradiction
    | succ k ih =>
      rw [View.leb] at ok
      split at ok
      · rename_i le
        have lim := c.bounded.2
        have digit := h.2 c.pos (by have := h.1; omega)
        have eq : c.data[c.pos]'(by omega) = v.byte c.pos := (getElem?_eq_some_iff.mp digit).2
        let next : Cursor := ⟨c.data, c.pos + 1, c.limit, le, lim⟩
        dsimp only at ok
        split at ok
        · rename_i lo
          cases ok
          exact ⟨next, by simp [Wire.readLeb, le, eq, lo, next], rfl⟩
        · rename_i hi
          obtain ⟨⟨tail, pos⟩, run, result⟩ := Option.map_eq_some_iff.mp ok
          cases result
          obtain ⟨r, read, pos⟩ := ih (c := next) h run
          exact ⟨r, by simp [Wire.readLeb, le, eq, hi, next] at read ⊢; simp [read], pos⟩
      · contradiction
  obtain ⟨r, run, pos⟩ := aux
  exact ⟨r, (Wire.readLeb_iff ..).mp run, pos⟩

theorem uleb (h : v.Agrees c.data) (ok : v.uleb c.limit c.pos = some (n, j)) :
    ∃ r, Payload.Unsigned c n r ∧ r.data = c.data ∧ r.limit = c.limit ∧ r.pos = j := by
  unfold View.uleb at ok
  obtain ⟨⟨ds, i⟩, read, eq⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at eq
  split at eq
  · cases eq
    obtain ⟨r, digits, pos⟩ := leb h read
    exact ⟨r, ⟨by assumption, ds, digits, rfl⟩, digits.2.2.1, digits.2.2.2.1, pos⟩
  · contradiction

theorem sleb (h : v.Agrees c.data) (ok : v.slebEnd c.limit c.pos = some j) :
    ∃ r n, Payload.Signed c n r ∧ r.data = c.data ∧ r.limit = c.limit ∧ r.pos = j := by
  unfold View.slebEnd at ok
  obtain ⟨⟨ds, i⟩, read, eq⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at eq
  split at eq
  · rename_i bounds
    cases eq
    obtain ⟨r, digits, pos⟩ := leb h read
    exact ⟨r, _, ⟨bounds.1, bounds.2, ds, digits, rfl⟩, digits.2.2.1, digits.2.2.2.1, pos⟩
  · contradiction

theorem stringEnd (h : v.Agrees data) (lim : pos + n ≤ data.size)
    (ok : v.stringEnd n pos = some j) :
    ∃ bs, 0 ∉ bs ∧ Wire.AtBytes data pos (bs ++ [0]) ∧ pos + bs.length + 1 = j ∧ j ≤ pos + n := by
  induction n generalizing pos with
  | zero => contradiction
  | succ n ih =>
    have digit := h.2 pos (by have := h.1; omega)
    rw [View.stringEnd] at ok
    split at ok
    · rename_i eq
      cases ok
      exact ⟨[], by simp, by simp [Wire.AtBytes, digit, eq], rfl, by omega⟩
    · rename_i ne
      obtain ⟨bs, nz, tail, len, stop⟩ := ih (by omega) ok
      exact ⟨v.byte pos :: bs, by simp [Ne.symm ne, nz], ⟨digit, tail⟩, by simp; omega, by omega⟩

end Silmaril.Proofs.Dwarf.Info.Packed
