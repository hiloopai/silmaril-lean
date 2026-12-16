module

public import Silmaril.Dwarf.Wire.Defs
import Silmaril.Proofs.Dwarf.Wire.Fields
import Silmaril.Proofs.Dwarf.Wire.Lengths

public section
namespace Silmaril.Proofs.Dwarf.Wire
open Silmaril.Dwarf.Wire

private theorem low_length (n v : Nat) : (lowBytes n v).length = n := by
  induction n generalizing v <;> simp_all [lowBytes]

theorem encode_length (e : Endian) (n v : Nat) : (encode e n v).length = n := by
  cases e <;> simp [encode, Endian.order, low_length]

/-- The selected bytes are exactly the corresponding sublist of the section. -/
theorem bytes_slice (c : Cursor) :
    c.bytes = (c.data.data.toList.drop c.pos).take c.remaining := by
  have hc := c.bounded
  apply List.ext_getElem
  · simp [Cursor.bytes, Cursor.remaining]
    omega
  · intro i h h'
    simp [Cursor.bytes, Nat.add_comm]
    rfl

private theorem partition_prefix (c : Cursor) (n : Nat) (head bs : List UInt8)
    (hnn : head.length = n) (hc : c.bytes = head ++ bs) :
    ∃ s rest, Partition c s rest n ∧ s.bytes = head ∧ rest.bytes = bs := by
  have hn : c.remaining = n + bs.length := by
    simpa [Cursor.bytes, hnn] using congrArg List.length hc
  have h : c.pos + n ≤ c.limit := by have := c.bounded; unfold Cursor.remaining at hn; omega
  let s : Cursor := ⟨c.data, c.pos, c.pos + n, Nat.le_add_right _ _, Nat.le_trans h c.bounded.2⟩
  let r : Cursor := ⟨c.data, c.pos + n, c.limit, h, c.bounded.2⟩
  have hs : s.bytes = c.bytes.take n := by
    simp [bytes_slice, List.take_take, s, Cursor.remaining]
    omega
  have hr : r.bytes = c.bytes.drop n := by
    simp [bytes_slice, List.drop_take, List.drop_drop, r, Cursor.remaining, Nat.sub_sub]
  refine ⟨s, r, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp [hs, hc, hnn]
  · simp [hr, hc, hnn]

private theorem field_prefix (e : Endian) (n v : Nat) (c : Cursor) (bs : List UInt8)
    (hv : v < 256 ^ n) (hc : c.bytes = encode e n v ++ bs) :
    ∃ rest, Field e n c v rest ∧ rest.bytes = bs := by
  obtain ⟨s, r, hp, hs, hr⟩ := partition_prefix c n _ bs (encode_length ..) hc
  exact ⟨r, ⟨s, hp, hv, hs⟩, hr⟩

theorem uint_roundtrip (e : Endian) (n v : Nat) (c : Cursor) (bs : List UInt8)
    (hv : v < 256 ^ n) (hc : c.bytes = encode e n v ++ bs) :
    ∃ rest, uint e n c = .ok (v, rest) ∧ Advanced c rest n ∧ rest.bytes = bs := by
  obtain ⟨rest, hf, hr⟩ := field_prefix e n v c bs hv hc
  refine ⟨rest, (uint_iff ..).mpr hf, ?_, hr⟩
  obtain ⟨_, hp, _⟩ := hf
  exact hp.2.2.2

theorem length_roundtrip (e : Endian) (f : Format) (n : Nat) (c : Cursor) (bs : List UInt8)
    (hn : n < f.lengthBound) (hc : c.bytes = lengthBytes e f n ++ bs) :
    ∃ rest, initialLength e c = .ok ((f, n), rest) ∧
      Advanced c rest f.lengthSize ∧ rest.bytes = bs := by
  suffices ∃ r, LengthFields e f c n r ∧ r.bytes = bs by
    obtain ⟨r, hf, hr⟩ := this
    exact ⟨r, (initialLength_iff ..).mpr hf, (length_span _ _ _ _ _ hf).1, hr⟩
  cases f with
  | dwarf32 =>
    obtain ⟨r, hf, hr⟩ := field_prefix e 4 n c bs (by change n < 0xfffffff0 at hn; omega) hc
    exact ⟨r, ⟨hn, hf⟩, hr⟩
  | dwarf64 =>
    rw [lengthBytes, List.append_assoc] at hc
    obtain ⟨mid, hm, hi⟩ := field_prefix e 4 0xffffffff c _ (by decide) hc
    obtain ⟨r, hf, hr⟩ := field_prefix e 8 n mid bs hn hi
    exact ⟨r, ⟨mid, hm, hf⟩, hr⟩

theorem contribution_roundtrip (e : Endian) (f : Format) (c : Cursor) (payload tail : List UInt8)
    (hn : payload.length < f.lengthBound)
    (hc : c.bytes = lengthBytes e f payload.length ++ payload ++ tail) :
    ∃ body rest, contribution e c = .ok ((f, body), rest) ∧ body.bytes = payload ∧
      Advanced c rest (f.lengthSize + payload.length) ∧ rest.bytes = tail := by
  rw [List.append_assoc] at hc
  obtain ⟨m, hm, ha, hb⟩ := length_roundtrip e f _ c _ hn hc
  obtain ⟨s, r, hp, hs, ht⟩ := partition_prefix m _ payload tail rfl hb
  refine ⟨s, r, ?_, hs, ?_, ht⟩
  · simp [contribution, hm, (take_iff ..).mpr hp]
  · obtain ⟨hd, hl, hi⟩ := ha
    obtain ⟨hd', hl', hi'⟩ := hp.2.2.2
    exact ⟨hd'.trans hd, hl'.trans hl, by omega⟩

theorem take_prefix (c : Cursor) (head tail : List UInt8) (hc : c.bytes = head ++ tail) :
    ∃ s rest, Partition c s rest head.length ∧ s.bytes = head ∧ rest.bytes = tail := by
  exact partition_prefix c head.length head tail rfl hc

end Silmaril.Proofs.Dwarf.Wire
end
