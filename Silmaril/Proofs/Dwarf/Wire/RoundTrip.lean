module

public import Silmaril.Dwarf.Wire.Defs
import Silmaril.Proofs.Dwarf.Wire.Leb
import Silmaril.Proofs.Dwarf.Wire.Prefix

public section
namespace Silmaril.Proofs.Dwarf.Wire
open Silmaril.Dwarf.Wire

theorem signed_value (ds : Leb) :
    ds.signed = (ds.unsigned : Int) - (if ds.negative then (128 : Int) ^ ds.size else 0) := by
  induction ds with
  | last d => simp [Leb.signed, Leb.unsigned, Leb.size, Leb.negative]; split <;> omega
  | more d tail ih =>
    simp only [Leb.signed, Leb.unsigned, Leb.size, Leb.negative, ih, Int.pow_succ]
    split <;> omega

theorem unsignedDigits_value (k v : Nat) (hv : v < 128 ^ (k + 1)) :
    (unsignedDigits k v).size ≤ k + 1 ∧ (unsignedDigits k v).unsigned = v := by
  induction k generalizing v with
  | zero => simp [unsignedDigits, Leb.unsigned, Leb.size]; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hv
    obtain ⟨hk, hh⟩ := ih (v / 128) (by omega)
    simp only [unsignedDigits]
    split <;> simp [Leb.unsigned, Leb.size, hh] <;> omega

theorem signedDigits_value (k : Nat) (v : Int)
    (hv : -64 * 128 ^ k ≤ v ∧ v < 64 * 128 ^ k) :
    (signedDigits k v).size ≤ k + 1 ∧ (signedDigits k v).signed = v := by
  induction k generalizing v with
  | zero =>
    simp only [signedDigits, Leb.size, Leb.signed]
    split <;> omega
  | succ k ih =>
    rw [Int.pow_succ] at hv
    obtain ⟨hk, hh⟩ := ih (v / 128) (by omega)
    simp only [signedDigits]
    split
    · simp only [Leb.size, Leb.signed]; split <;> omega
    · simp only [Leb.size, Leb.signed, hh]; omega

theorem leb_bytes_length (ds : Leb) : ds.bytes.length = ds.size := by
  induction ds <;> simp_all [Leb.bytes, Leb.size]

private theorem at_drop (data : ByteArray) (i : Nat) (bs tail : List UInt8)
    (h : data.data.toList.drop i = bs ++ tail) : AtBytes data i bs := by
  induction bs generalizing i with
  | nil => trivial
  | cons b bs ih =>
    have hb := congrArg (fun l : List UInt8 => l[0]?) h
    have ht := congrArg (List.drop 1) h
    exact ⟨by simpa using hb, ih _ (by simpa [List.drop_drop] using ht)⟩

private theorem prefix_field (ds : Leb) (hs : ds.size ≤ 10) (tail : List UInt8) :
    ∃ rest, LebField 10 (.ofBytes ⟨(ds.bytes ++ tail).toArray⟩) ds rest := by
  let data : ByteArray := ⟨(ds.bytes ++ tail).toArray⟩
  have hl : ds.size ≤ data.size := by simp [data, ByteArray.size, leb_bytes_length]
  exact ⟨⟨data, ds.size, data.size, hl, Nat.le_refl _⟩, hs,
    at_drop data 0 ds.bytes tail (by simp [data]), rfl, rfl, (Nat.zero_add _).symm⟩

theorem uleb_roundtrip (v : Nat) (hv : v < 2 ^ 64) (tail : List UInt8) :
    let ds := unsignedDigits 9 v
    let c := Cursor.ofBytes ⟨(ds.bytes ++ tail).toArray⟩
    ∃ rest, uleb c = .ok (v, rest) ∧ Advanced c rest ds.bytes.length := by
  obtain ⟨hs, he⟩ := unsignedDigits_value 9 v (by omega)
  obtain ⟨rest, hf⟩ := prefix_field _ hs tail
  exact ⟨rest, (uleb_iff ..).mpr ⟨hv, _, hf, he⟩, by rw [leb_bytes_length]; exact hf.2.2⟩

theorem sleb_roundtrip (v : Int) (hv : -(2 ^ 63) ≤ v ∧ v < 2 ^ 63) (tail : List UInt8) :
    let ds := signedDigits 9 v
    let c := Cursor.ofBytes ⟨(ds.bytes ++ tail).toArray⟩
    ∃ rest, sleb c = .ok (v, rest) ∧ Advanced c rest ds.bytes.length := by
  obtain ⟨hs, he⟩ := signedDigits_value 9 v (by omega)
  obtain ⟨rest, hf⟩ := prefix_field _ hs tail
  exact ⟨rest, (sleb_iff ..).mpr ⟨hv.1, hv.2, _, hf, he⟩, by rw [leb_bytes_length]; exact hf.2.2⟩

theorem at_prefix (c : Cursor) (head tail : List UInt8) (hc : c.bytes = head ++ tail) :
    AtBytes c.data c.pos head := by
  let rest := c.data.data.toList.drop c.pos
  have h : rest.take c.remaining = head ++ tail := (bytes_slice c).symm.trans hc
  apply at_drop _ _ _ (tail ++ rest.drop c.remaining)
  rw [← List.append_assoc, ← h, List.take_append_drop]

end Silmaril.Proofs.Dwarf.Wire
end
