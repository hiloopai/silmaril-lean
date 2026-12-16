module

public import Silmaril.Dwarf.Wire.Writer.Defs
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Wire.Writer
open Silmaril.Dwarf.Wire
open Silmaril.Dwarf.Wire.Writer (ReadsBack)

theorem uint_back (e : Endian) (n v : Nat) (bs : List UInt8)
    (h : Writer.uint e n v = .ok bs) : ReadsBack (uint e n) v bs := by
  unfold Writer.uint at h
  split at h
  · rename_i hv
    cases h
    intro c tail hc
    rw [encode_length]
    exact uint_roundtrip e n v c tail hv hc
  · cases h

theorem address_back (e : Endian) (n v : Nat) (bs : List UInt8)
    (h : Writer.address e n v = .ok bs) : ReadsBack (address e n) v bs := by
  unfold Writer.address at h
  split at h
  · rename_i hw
    intro c tail hc
    obtain ⟨r, hr, ha, ht⟩ := uint_back e n v bs h c tail hc
    exact ⟨r, by simp only [address, hw, ite_true, hr], ha, ht⟩
  · cases h

theorem offset_back (e : Endian) (f : Format) (s : Section) (o : Offset) (bs : List UInt8)
    (h : Writer.offset e f s o = .ok bs) : ReadsBack (offset e f s) o bs := by
  unfold Writer.offset at h
  split at h
  · rename_i hs
    intro c tail hc
    obtain ⟨r, hr, ha, ht⟩ := uint_back e _ _ bs h c tail hc
    exact ⟨r, (offset_iff ..).mpr ⟨hs, (uint_iff ..).mp hr⟩, ha, ht⟩
  · cases h

private theorem prefixLeb (ds : Leb) (h : ds.size ≤ 10) (c : Cursor) (tail : List UInt8)
    (hc : c.bytes = ds.bytes ++ tail) :
    ∃ r, LebField 10 c ds r ∧ Advanced c r ds.bytes.length ∧ r.bytes = tail := by
  obtain ⟨_, r, hp, _, ht⟩ := take_prefix c ds.bytes tail hc
  have ha := hp.2.2.2
  exact ⟨r, ⟨h, at_prefix c ds.bytes tail hc, by simpa only [leb_bytes_length] using ha⟩, ha, ht⟩

theorem uleb_back (v : Nat) (bs : List UInt8) (h : Writer.uleb v = .ok bs) :
    ReadsBack uleb v bs := by
  unfold Writer.uleb at h
  split at h
  · rename_i hv
    cases h
    intro c tail hc
    obtain ⟨hk, he⟩ := unsignedDigits_value 9 v (by omega)
    obtain ⟨r, hf, ha, ht⟩ := prefixLeb _ hk c tail hc
    exact ⟨r, (uleb_iff ..).mpr ⟨hv, _, hf, he⟩, ha, ht⟩
  · cases h

theorem sleb_back (v : Int) (bs : List UInt8) (h : Writer.sleb v = .ok bs) :
    ReadsBack sleb v bs := by
  unfold Writer.sleb at h
  split at h
  · rename_i hv
    cases h
    intro c tail hc
    obtain ⟨hk, he⟩ := signedDigits_value 9 v (by omega)
    obtain ⟨r, hf, ha, ht⟩ := prefixLeb _ hk c tail hc
    exact ⟨r, (sleb_iff ..).mpr ⟨hv.1, hv.2, _, hf, he⟩, ha, ht⟩
  · cases h

theorem zbytes_back (v bs : List UInt8) (h : Writer.zbytes v = .ok bs) :
    ReadsBack zbytes v bs := by
  unfold Writer.zbytes at h
  split at h
  · cases h
  · rename_i hn
    cases h
    intro c tail hc
    obtain ⟨_, r, hp, _, ht⟩ := take_prefix c (v ++ [0]) tail hc
    have ha := hp.2.2.2
    exact ⟨r, (zbytes_iff ..).mpr ⟨hn, at_prefix _ _ _ hc, by simpa using ha⟩, ha, ht⟩

private theorem length_size (e : Endian) (f : Format) (n : Nat) :
    (lengthBytes e f n).length = f.lengthSize := by
  cases f <;> simp [lengthBytes, Format.lengthSize, encode_length]

theorem length_back (e : Endian) (f : Format) (n : Nat) (bs : List UInt8)
    (h : Writer.initialLength e f n = .ok bs) : ReadsBack (initialLength e) (f, n) bs := by
  unfold Writer.initialLength at h
  split at h
  · rename_i hn
    cases h
    intro c tail hc
    rw [length_size]
    exact length_roundtrip e f n c tail hn hc
  · cases h

theorem contribution_back (e : Endian) (f : Format) (v bs tail : List UInt8) (c : Cursor)
    (h : Writer.contribution e f v = .ok bs) (hc : c.bytes = bs ++ tail) :
    ∃ body rest, contribution e c = .ok ((f, body), rest) ∧ body.bytes = v ∧
      Advanced c rest bs.length ∧ rest.bytes = tail := by
  unfold Writer.contribution Writer.initialLength at h
  split at h
  · rename_i hn
    cases h
    rw [List.length_append, length_size]
    exact contribution_roundtrip e f c v tail hn hc
  · cases h

end Silmaril.Proofs.Dwarf.Wire.Writer
end
