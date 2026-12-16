module

public import Silmaril.Dwarf.Wire.Writer.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Wire.Writer

public section
namespace Silmaril.Proofs.Dwarf.Wire.Writer
open Silmaril.Dwarf.Wire
open Silmaril.Dwarf.Wire.Writer (Shortest checkSize checkUleb checkSleb)

private theorem size_pos (ds : Leb) : 0 < ds.size := by
  cases ds <;> simp [Leb.size]

private theorem unsigned_min (k : Nat) (ds : Leb) :
    (unsignedDigits k ds.unsigned).size ≤ ds.size := by
  induction k generalizing ds with
  | zero => exact size_pos ds
  | succ k ih =>
    rw [unsignedDigits]
    split
    · exact size_pos ds
    · rename_i hn
      cases ds with
      | last d => exact False.elim (hn d.isLt)
      | more d t =>
        have hd : (Leb.more d t).unsigned / 128 = t.unsigned := by
          simp only [Leb.unsigned]
          have := d.isLt
          omega
        simp only [Leb.size, hd]
        exact Nat.succ_le_succ (ih t)

private theorem signed_min (k : Nat) (ds : Leb) :
    (signedDigits k ds.signed).size ≤ ds.size := by
  induction k generalizing ds with
  | zero => exact size_pos ds
  | succ k ih =>
    simp only [signedDigits]
    split
    · exact size_pos ds
    · rename_i hn
      cases ds with
      | last d =>
        have := d.isLt
        simp only [Leb.signed] at hn
        split at hn <;> omega
      | more d t =>
        have hd : (Leb.more d t).signed / 128 = t.signed := by
          simp only [Leb.signed]
          have := d.isLt
          omega
        simp only [Leb.size, hd]
        exact Nat.succ_le_succ (ih t)

theorem unsigned_shortest (v : Nat) (hv : v < 2 ^ 64) :
    Shortest Leb.unsigned (unsignedDigits 9 v) := by
  intro ds he
  have h := unsigned_min 9 ds
  rw [he, (unsignedDigits_value 9 v (by omega)).2] at h
  exact h

theorem signed_shortest (v : Int) (hv : -(2 ^ 63) ≤ v ∧ v < 2 ^ 63) :
    Shortest Leb.signed (signedDigits 9 v) := by
  intro ds he
  have h := signed_min 9 ds
  rw [he, (signedDigits_value 9 v (by omega)).2] at h
  exact h

private theorem checkSize_iff {α : Type} (r : Reader α) (digits : α → Leb)
    (c : Cursor) (v : α) (rest : Cursor) :
    (checkSize r digits).run c = .ok (v, rest) ↔
      r c = .ok (v, rest) ∧ rest.pos = c.pos + (digits v).size := by
  unfold StateT.run checkSize
  cases r c with
  | error => simp
  | ok p =>
    cases p
    simp only
    split <;> simp_all <;> grind

private theorem shortest_iff {α : Type} (value : Leb → α) (ds ref : Leb)
    (h : Shortest value ref) (he : value ds = value ref) :
    Shortest value ds ↔ ds.size = ref.size := by
  constructor
  · intro hd
    exact Nat.le_antisymm (hd ref he.symm) (h ds he)
  · intro hs other ho
    rw [hs]
    exact h other (ho.trans he)

theorem checkUleb_iff (c : Cursor) (v : Nat) (rest : Cursor) :
    checkUleb.run c = .ok (v, rest) ↔ v < 2 ^ 64 ∧
      ∃ ds, LebField 10 c ds rest ∧ ds.unsigned = v ∧ Shortest Leb.unsigned ds := by
  rw [checkUleb, checkSize_iff, uleb_iff]
  have spec (ds : Leb) (hv : v < 2 ^ 64) (hf : LebField 10 c ds rest) (he : ds.unsigned = v) :
      Shortest Leb.unsigned ds ↔ rest.pos = c.pos + (unsignedDigits 9 v).size := by
    rw [shortest_iff _ _ _ (unsigned_shortest v hv)
      (he.trans (unsignedDigits_value 9 v (by omega)).2.symm), hf.2.2.2.2]
    omega
  constructor
  · rintro ⟨⟨hv, ds, hf, he⟩, hs⟩
    exact ⟨hv, ds, hf, he, (spec ds hv hf he).mpr hs⟩
  · rintro ⟨hv, ds, hf, he, hs⟩
    exact ⟨⟨hv, ds, hf, he⟩, (spec ds hv hf he).mp hs⟩

theorem checkSleb_iff (c : Cursor) (v : Int) (rest : Cursor) :
    checkSleb.run c = .ok (v, rest) ↔ -(2 ^ 63) ≤ v ∧ v < 2 ^ 63 ∧
      ∃ ds, LebField 10 c ds rest ∧ ds.signed = v ∧ Shortest Leb.signed ds := by
  rw [checkSleb, checkSize_iff, sleb_iff]
  have spec (ds : Leb) (hv : -(2 ^ 63) ≤ v ∧ v < 2 ^ 63)
      (hf : LebField 10 c ds rest) (he : ds.signed = v) :
      Shortest Leb.signed ds ↔ rest.pos = c.pos + (signedDigits 9 v).size := by
    rw [shortest_iff _ _ _ (signed_shortest v hv)
      (he.trans (signedDigits_value 9 v (by omega)).2.symm), hf.2.2.2.2]
    omega
  constructor
  · rintro ⟨⟨hl, hu, ds, hf, he⟩, hs⟩
    exact ⟨hl, hu, ds, hf, he, (spec ds ⟨hl, hu⟩ hf he).mpr hs⟩
  · rintro ⟨hl, hu, ds, hf, he, hs⟩
    exact ⟨⟨hl, hu, ds, hf, he⟩, (spec ds ⟨hl, hu⟩ hf he).mp hs⟩

theorem checkUleb_back (v : Nat) (bs tail : List UInt8) (c : Cursor)
    (h : Writer.uleb v = .ok bs) (hc : c.bytes = bs ++ tail) :
    ∃ rest, checkUleb.run c = .ok (v, rest) ∧ Advanced c rest bs.length ∧ rest.bytes = tail := by
  obtain ⟨r, hr, ha, ht⟩ := uleb_back v bs h c tail hc
  refine ⟨r, (checkSize_iff ..).mpr ⟨hr, ?_⟩, ha, ht⟩
  unfold Writer.uleb at h
  split at h
  · cases h; simpa only [leb_bytes_length] using ha.2.2
  · cases h

theorem checkSleb_back (v : Int) (bs tail : List UInt8) (c : Cursor)
    (h : Writer.sleb v = .ok bs) (hc : c.bytes = bs ++ tail) :
    ∃ rest, checkSleb.run c = .ok (v, rest) ∧ Advanced c rest bs.length ∧ rest.bytes = tail := by
  obtain ⟨r, hr, ha, ht⟩ := sleb_back v bs h c tail hc
  refine ⟨r, (checkSize_iff ..).mpr ⟨hr, ?_⟩, ha, ht⟩
  unfold Writer.sleb at h
  split at h
  · cases h; simpa only [leb_bytes_length] using ha.2.2
  · cases h

end Silmaril.Proofs.Dwarf.Wire.Writer
end
