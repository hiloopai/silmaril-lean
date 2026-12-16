module

public import Silmaril.Dwarf.Wire.Defs

public section
namespace Silmaril.Proofs.Dwarf.Wire
open Silmaril.Dwarf.Wire

private theorem scan (k : Nat) (acc : List UInt8) (c : Cursor) (out : List UInt8) (rest : Cursor)
    (h : zbytesAux k acc c = .ok (out, rest)) :
    ∃ bs, out = acc.reverse ++ bs ∧ 0 ∉ bs ∧ AtBytes c.data c.pos (bs ++ [0]) ∧
      Advanced c rest (bs.length + 1) := by
  induction k generalizing c acc with
  | zero => cases h
  | succ k ih =>
    simp only [zbytesAux] at h
    split at h
    next hc =>
      have hb : c.pos < c.data.data.size := Nat.lt_of_lt_of_le hc c.bounded.2
      let b := c.data[c.pos]'hb
      have he : c.data.data[c.pos]? = some b := getElem?_pos c.data.data c.pos hb
      split at h
      next hz =>
        cases h
        change b = 0 at hz
        exact ⟨[], by simp, by simp, by simp [AtBytes, he, hz], rfl, rfl, rfl⟩
      next hn =>
        change b ≠ 0 at hn
        obtain ⟨bs, ho, hn', ht, hd, hl, hp⟩ := ih _ _ h
        refine ⟨b :: bs, by simpa [b] using ho, by simp [Ne.symm hn, hn'], ⟨he, ht⟩, hd, hl, ?_⟩
        simp only [List.length_cons] at *
        omega
    next => cases h

private theorem emit (bs : List UInt8) (k : Nat) (acc : List UInt8) (c rest : Cursor)
    (hk : bs.length < k) (hn : 0 ∉ bs) (ht : AtBytes c.data c.pos (bs ++ [0]))
    (ha : Advanced c rest (bs.length + 1)) :
    zbytesAux k acc c = .ok (acc.reverse ++ bs, rest) := by
  induction bs generalizing c k acc with
  | nil =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨hd, hl, hp⟩ := ha
      have hc : c.pos < c.limit := by have := rest.bounded; omega
      have hb : c.pos < c.data.data.size := Nat.lt_of_lt_of_le hc c.bounded.2
      have hz : c.data[c.pos]'hb = 0 := by
        exact Option.some.inj ((getElem?_pos c.data.data c.pos hb).symm.trans ht.1)
      cases rest
      simp_all [zbytesAux]
  | cons b bs ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨hd, hl, hp⟩ := ha
      have hc : c.pos < c.limit := by have := rest.bounded; omega
      have hb : c.pos < c.data.data.size := Nat.lt_of_lt_of_le hc c.bounded.2
      have hv : c.data[c.pos]'hb = b :=
        Option.some.inj ((getElem?_pos c.data.data c.pos hb).symm.trans ht.1)
      let mid : Cursor := ⟨c.data, c.pos + 1, c.limit, hc, c.bounded.2⟩
      simp only [List.mem_cons, not_or] at hn
      have hr := ih k (b :: acc) mid (by simp_all) hn.2 ht.2
        ⟨hd, hl, by simp only [mid, List.length_cons] at *; omega⟩
      simpa [zbytesAux, hc, hv, Ne.symm hn.1, mid] using hr

theorem zbytes_iff (c : Cursor) (bs : List UInt8) (rest : Cursor) :
    zbytes c = .ok (bs, rest) ↔ 0 ∉ bs ∧ AtBytes c.data c.pos (bs ++ [0]) ∧
      Advanced c rest (bs.length + 1) := by
  constructor
  · intro h
    obtain ⟨_, rfl, h⟩ := scan _ [] _ _ _ h
    exact h
  · rintro ⟨hn, ht, ha⟩
    have hk : bs.length < c.remaining := by
      have := rest.bounded
      unfold Advanced at ha
      unfold Cursor.remaining
      omega
    exact emit _ _ [] _ _ hk hn ht ha

end Silmaril.Proofs.Dwarf.Wire
end
