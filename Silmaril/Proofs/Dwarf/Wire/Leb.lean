module

public import Silmaril.Dwarf.Wire.Defs

public section
namespace Silmaril.Proofs.Dwarf.Wire
open Silmaril.Dwarf.Wire

private theorem size_pos (ds : Leb) : 0 < ds.size := by cases ds <;> simp [Leb.size]

private theorem byte_eq (b : UInt8) (v : Nat) (hv : v < 256) :
    b = UInt8.ofNat v ↔ b.toNat = v := by
  rw [← UInt8.toNat_inj]
  change b.toNat = v % 256 ↔ _
  rw [Nat.mod_eq_of_lt hv]

private theorem sound (k : Nat) (c : Cursor) (ds : Leb) (rest : Cursor)
    (h : readLeb k c = .ok (ds, rest)) : LebField k c ds rest := by
  induction k generalizing c ds with
  | zero => cases h
  | succ k ih =>
    simp only [readLeb] at h
    split at h
    next hc =>
      have hb : c.pos < c.data.data.size := Nat.lt_of_lt_of_le hc c.bounded.2
      let b := c.data.data[c.pos]
      have hv : b.toNat < 256 := b.toNat_lt
      split at h
      next lo =>
        cases h
        refine ⟨by simp [Leb.size], ?_, rfl, rfl, rfl⟩
        simp only [Leb.bytes, AtBytes, getElem?_pos c.data.data c.pos hb, Option.some.injEq, and_true]
        exact (byte_eq b _ hv).mpr rfl
      next hi =>
        split at h
        · cases h
        · rename_i tail r hr
          cases h
          obtain ⟨hk, ht, ha, hl, hp⟩ := ih _ _ hr
          refine ⟨Nat.succ_le_succ hk, ?_, ha, hl, ?_⟩
          · simp only [Leb.bytes, AtBytes, getElem?_pos c.data.data c.pos hb, Option.some.injEq]
            change ¬ b.toNat < 128 at hi
            refine ⟨(byte_eq b (128 + b.toNat % 128) (by omega)).mpr (by omega), ht⟩
          · simp only [Leb.size] at *
            omega
    next => cases h

private theorem complete (k : Nat) (c : Cursor) (ds : Leb) (rest : Cursor)
    (h : LebField k c ds rest) : readLeb k c = .ok (ds, rest) := by
  induction k generalizing c ds with
  | zero => have := size_pos ds; have := h.1; omega
  | succ k ih =>
    obtain ⟨hk, ht, ha, hl, hp⟩ := h
    have hc : c.pos < c.limit := by have := rest.bounded; have := size_pos ds; omega
    have hb : c.pos < c.data.data.size := Nat.lt_of_lt_of_le hc c.bounded.2
    let next : Cursor := ⟨c.data, c.pos + 1, c.limit, hc, c.bounded.2⟩
    simp only [readLeb, dite_eq_left hc]
    cases ds with
    | last d =>
      simp only [Leb.bytes, AtBytes, getElem?_pos c.data.data c.pos hb, Option.some.injEq, and_true] at ht
      have hv : (c.data[c.pos]'hb).toNat = d.val := (byte_eq _ _ (by omega)).mp ht
      have he : next = rest := by cases rest; simp_all [next, Leb.size]
      simp only [hv, dite_eq_left d.isLt]
      exact congrArg (fun r => Except.ok (Leb.last d, r)) he
    | more d tail =>
      simp only [Leb.bytes, AtBytes, getElem?_pos c.data.data c.pos hb, Option.some.injEq] at ht
      have hv : (c.data[c.pos]'hb).toNat = 128 + d.val := (byte_eq _ _ (by omega)).mp ht.1
      have hs : LebField k next tail rest := by
        simp only [Leb.size] at hk hp
        exact ⟨by omega, ht.2, ha, hl, by simp only [next]; omega⟩
      have hr := ih next tail hs
      unfold next at hr
      simp [hv, hr, Nat.mod_eq_of_lt d.isLt]

theorem readLeb_iff (k : Nat) (c : Cursor) (ds : Leb) (rest : Cursor) :
    readLeb k c = .ok (ds, rest) ↔ LebField k c ds rest := by
  exact ⟨sound k c ds rest, complete k c ds rest⟩

theorem uleb_iff (c : Cursor) (v : Nat) (rest : Cursor) :
    uleb c = .ok (v, rest) ↔
      v < 2 ^ 64 ∧ ∃ ds, LebField 10 c ds rest ∧ ds.unsigned = v := by
  simp only [← readLeb_iff, uleb]
  split <;> simp_all <;> grind

theorem sleb_iff (c : Cursor) (v : Int) (rest : Cursor) :
    sleb c = .ok (v, rest) ↔
      -(2 ^ 63) ≤ v ∧ v < 2 ^ 63 ∧ ∃ ds, LebField 10 c ds rest ∧ ds.signed = v := by
  simp only [← readLeb_iff, sleb]
  split <;> simp_all <;> grind

end Silmaril.Proofs.Dwarf.Wire
end
