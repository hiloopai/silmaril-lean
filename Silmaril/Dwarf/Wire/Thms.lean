module

public import Silmaril.Dwarf.Wire.Defs
import Silmaril.Proofs.Dwarf.Wire.Strings
import Silmaril.Proofs.Dwarf.Wire.Prefix
import Silmaril.Proofs.Dwarf.Wire.Fields
import Silmaril.Proofs.Dwarf.Wire.RoundTrip
import Silmaril.Proofs.Dwarf.Wire.Leb
import Silmaril.Proofs.Dwarf.Wire.Lengths

/-! # Contracts for DWARF field readers -/

public section
namespace Silmaril.Dwarf.Wire

theorem take_truncated_iff (n : Nat) (c : Cursor) :
    take n c = .error .truncated ↔ c.limit < c.pos + n := by
  unfold take
  split <;> simp_all

theorem bytes_length (c : Cursor) : c.bytes.length = c.remaining := by
  simp [Cursor.bytes]

theorem take_iff (n : Nat) (c s rest : Cursor) :
    take n c = .ok (s, rest) ↔ Partition c s rest n :=
  Silmaril.Proofs.Dwarf.Wire.take_iff n c s rest

theorem encode_decode (e : Endian) (bs : List UInt8) :
    decode e bs < 256 ^ bs.length ∧ encode e bs.length (decode e bs) = bs :=
  Silmaril.Proofs.Dwarf.Wire.encode_decode e bs

theorem decode_encode (e : Endian) (n v : Nat) (hv : v < 256 ^ n) :
    decode e (encode e n v) = v :=
  Silmaril.Proofs.Dwarf.Wire.decode_encode e n v hv

theorem uint_iff (e : Endian) (n : Nat) (c : Cursor) (v : Nat) (rest : Cursor) :
    uint e n c = .ok (v, rest) ↔ Field e n c v rest :=
  Silmaril.Proofs.Dwarf.Wire.uint_iff e n c v rest

theorem resolve_iff (sections : Section → Option ByteArray) (off : Offset) (c : Cursor) :
    resolve sections off = .ok c ↔ sections off.sectionId = some c.data ∧
      c.pos = off.value ∧ c.limit = c.data.size ∧ c.pos < c.limit :=
  Silmaril.Proofs.Dwarf.Wire.resolve_iff sections off c

theorem address_iff (e : Endian) (n : Nat) (c : Cursor) (v : Nat) (rest : Cursor) :
    address e n c = .ok (v, rest) ↔ n ∈ [1, 2, 4, 8] ∧ Field e n c v rest :=
  Silmaril.Proofs.Dwarf.Wire.address_iff e n c v rest

theorem offset_iff (e : Endian) (f : Format) (target : Section)
    (c : Cursor) (o : Offset) (rest : Cursor) :
    offset e f target c = .ok (o, rest) ↔
      o.sectionId = target ∧ Field e f.offsetSize c o.value rest :=
  Silmaril.Proofs.Dwarf.Wire.offset_iff e f target c o rest

theorem initialLength_iff (e : Endian) (c : Cursor) (f : Format) (n : Nat) (rest : Cursor) :
    initialLength e c = .ok ((f, n), rest) ↔ LengthFields e f c n rest :=
  Silmaril.Proofs.Dwarf.Wire.initialLength_iff e c f n rest

theorem length_span (e : Endian) (f : Format) (c : Cursor) (n : Nat) (rest : Cursor)
    (h : LengthFields e f c n rest) :
    Advanced c rest f.lengthSize ∧ n < 256 ^ f.offsetSize :=
  Silmaril.Proofs.Dwarf.Wire.length_span e f c n rest h

theorem contribution_iff (e : Endian) (c : Cursor) (f : Format) (body rest : Cursor) :
    contribution e c = .ok ((f, body), rest) ↔
      ∃ mid, LengthFields e f c body.remaining mid ∧ Partition mid body rest body.remaining :=
  Silmaril.Proofs.Dwarf.Wire.contribution_iff e c f body rest

theorem readLeb_iff (k : Nat) (c : Cursor) (ds : Leb) (rest : Cursor) :
    readLeb k c = .ok (ds, rest) ↔ LebField k c ds rest :=
  Silmaril.Proofs.Dwarf.Wire.readLeb_iff k c ds rest

theorem uleb_iff (c : Cursor) (v : Nat) (rest : Cursor) :
    uleb c = .ok (v, rest) ↔
      v < 2 ^ 64 ∧ ∃ ds, LebField 10 c ds rest ∧ ds.unsigned = v :=
  Silmaril.Proofs.Dwarf.Wire.uleb_iff c v rest

theorem sleb_iff (c : Cursor) (v : Int) (rest : Cursor) :
    sleb c = .ok (v, rest) ↔
      -(2 ^ 63) ≤ v ∧ v < 2 ^ 63 ∧ ∃ ds, LebField 10 c ds rest ∧ ds.signed = v :=
  Silmaril.Proofs.Dwarf.Wire.sleb_iff c v rest

theorem signed_value (ds : Leb) :
    ds.signed = (ds.unsigned : Int) - (if ds.negative then (128 : Int) ^ ds.size else 0) :=
  Silmaril.Proofs.Dwarf.Wire.signed_value ds

theorem unsignedDigits_value (k v : Nat) (hv : v < 128 ^ (k + 1)) :
    (unsignedDigits k v).size ≤ k + 1 ∧ (unsignedDigits k v).unsigned = v :=
  Silmaril.Proofs.Dwarf.Wire.unsignedDigits_value k v hv

theorem signedDigits_value (k : Nat) (v : Int)
    (hv : -64 * 128 ^ k ≤ v ∧ v < 64 * 128 ^ k) :
    (signedDigits k v).size ≤ k + 1 ∧ (signedDigits k v).signed = v :=
  Silmaril.Proofs.Dwarf.Wire.signedDigits_value k v hv

theorem leb_bytes_length (ds : Leb) : ds.bytes.length = ds.size :=
  Silmaril.Proofs.Dwarf.Wire.leb_bytes_length ds

theorem uleb_roundtrip (v : Nat) (hv : v < 2 ^ 64) (tail : List UInt8) :
    let ds := unsignedDigits 9 v
    let c := Cursor.ofBytes ⟨(ds.bytes ++ tail).toArray⟩
    ∃ rest, uleb c = .ok (v, rest) ∧ Advanced c rest ds.bytes.length :=
  Silmaril.Proofs.Dwarf.Wire.uleb_roundtrip v hv tail

theorem sleb_roundtrip (v : Int) (hv : -(2 ^ 63) ≤ v ∧ v < 2 ^ 63) (tail : List UInt8) :
    let ds := signedDigits 9 v
    let c := Cursor.ofBytes ⟨(ds.bytes ++ tail).toArray⟩
    ∃ rest, sleb c = .ok (v, rest) ∧ Advanced c rest ds.bytes.length :=
  Silmaril.Proofs.Dwarf.Wire.sleb_roundtrip v hv tail

theorem section_roundtrip (k : Section) : Section.ofName? k.name = some k := by
  cases k <;> decide +kernel

theorem section_iff (s : String) (k : Section) : Section.ofName? s = some k ↔ k.name = s := by
  constructor
  · intro h; have eq := List.find?_some (p := fun i : Section => i.name == s) h; exact eq_of_beq eq
  · rintro rfl; exact section_roundtrip k

theorem encode_length (e : Endian) (n v : Nat) : (encode e n v).length = n :=
  Silmaril.Proofs.Dwarf.Wire.encode_length e n v

theorem bytes_slice (c : Cursor) :
    c.bytes = (c.data.data.toList.drop c.pos).take c.remaining :=
  Silmaril.Proofs.Dwarf.Wire.bytes_slice c

theorem uint_roundtrip (e : Endian) (n v : Nat) (c : Cursor) (bs : List UInt8)
    (hv : v < 256 ^ n) (hc : c.bytes = encode e n v ++ bs) :
    ∃ rest, uint e n c = .ok (v, rest) ∧ Advanced c rest n ∧ rest.bytes = bs :=
  Silmaril.Proofs.Dwarf.Wire.uint_roundtrip e n v c bs hv hc

theorem length_roundtrip (e : Endian) (f : Format) (n : Nat) (c : Cursor) (bs : List UInt8)
    (hn : n < f.lengthBound) (hc : c.bytes = lengthBytes e f n ++ bs) :
    ∃ rest, initialLength e c = .ok ((f, n), rest) ∧
      Advanced c rest f.lengthSize ∧ rest.bytes = bs :=
  Silmaril.Proofs.Dwarf.Wire.length_roundtrip e f n c bs hn hc

theorem contribution_roundtrip (e : Endian) (f : Format) (c : Cursor) (payload tail : List UInt8)
    (hn : payload.length < f.lengthBound)
    (hc : c.bytes = lengthBytes e f payload.length ++ payload ++ tail) :
    ∃ body rest, contribution e c = .ok ((f, body), rest) ∧ body.bytes = payload ∧
      Advanced c rest (f.lengthSize + payload.length) ∧ rest.bytes = tail :=
  Silmaril.Proofs.Dwarf.Wire.contribution_roundtrip e f c payload tail hn hc

theorem zbytes_iff (c : Cursor) (bs : List UInt8) (rest : Cursor) :
    zbytes c = .ok (bs, rest) ↔ 0 ∉ bs ∧ AtBytes c.data c.pos (bs ++ [0]) ∧
      Advanced c rest (bs.length + 1) :=
  Silmaril.Proofs.Dwarf.Wire.zbytes_iff c bs rest

theorem take_prefix (c : Cursor) (head tail : List UInt8) (hc : c.bytes = head ++ tail) :
    ∃ s rest, Partition c s rest head.length ∧ s.bytes = head ∧ rest.bytes = tail :=
  Silmaril.Proofs.Dwarf.Wire.take_prefix c head tail hc

theorem at_prefix (c : Cursor) (head tail : List UInt8) (hc : c.bytes = head ++ tail) :
    AtBytes c.data c.pos head :=
  Silmaril.Proofs.Dwarf.Wire.at_prefix c head tail hc

end Silmaril.Dwarf.Wire
end
