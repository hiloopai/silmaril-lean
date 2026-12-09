module

public import Silmaril.Formats.Binary.CanonicalULEB128.Defs
import Silmaril.Formats.ThriftCompact.Thms
import Init.Omega

namespace Silmaril.Proofs.Formats.Binary.CanonicalULEB128

open Silmaril.Formats Silmaril.Formats.Binary.CanonicalULEB128
open Silmaril.Formats.ThriftCompact (VarintWire varintBytes)

public theorem readPrefix_ok_iff {source : Bytes} {offset next : Nat} {value : UInt64} :
    readPrefix source offset = .ok (value, next) ↔
      ∃ octets : List UInt8,
        source.toList.drop offset = octets ++ source.toList.drop next ∧
        Wire octets value ∧ next = offset + octets.length := by
  constructor
  · intro h
    cases hread : ThriftCompact.readVarint .i64 .canonical source offset with
    | error error => cases error <;> simp [readPrefix, hread] at h
    | ok result =>
      obtain ⟨code, stop⟩ := result
      obtain ⟨rfl, rfl⟩ : UInt64.ofNat code = value ∧ stop = next := by
        simpa [readPrefix, hread] using h
      obtain ⟨bound, octets, suffix, hsplit, wire, count, cursor⟩ :=
        ThriftCompact.readVarint_ok_iff.mp hread
      have hcode : (UInt64.ofNat code).toNat = code := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show code < 2 ^ 64 from bound)]
      have hsuffix : source.toList.drop stop = suffix := by
        rw [cursor, ← List.drop_drop, hsplit, List.drop_left]
      exact ⟨octets, by simpa only [hsuffix] using hsplit,
        ⟨by simpa only [hcode] using wire, count⟩, cursor⟩
  · rintro ⟨octets, hsplit, ⟨wire, count⟩, cursor⟩
    have hread : ThriftCompact.readVarint .i64 .canonical source offset =
        .ok (value.toNat, next) := ThriftCompact.readVarint_ok_iff.mpr
      ⟨UInt64.toNat_lt value, octets, source.toList.drop next, hsplit, wire, count, cursor⟩
    simp [readPrefix, hread]

private theorem varintWire_eq_encode {octets : List UInt8} {code : Nat}
    (wire : VarintWire .canonical octets code) : octets = varintBytes code := by
  induction wire with
  | last byte terminal =>
    rw [varintBytes, ite_eq_left terminal, UInt8.ofNat_toNat]
  | @more byte continued rest high _ minimal ih =>
    have positive : high ≠ 0 := minimal rfl
    have octetBound := byte.toNat_lt
    rw [varintBytes, ite_eq_right (by omega)]
    rw [show 128 + (byte.toNat - 128 + 128 * high) % 128 = byte.toNat by omega,
      show (byte.toNat - 128 + 128 * high) / 128 = high by omega,
      UInt8.ofNat_toNat, ih]

private theorem encode_wire (value : UInt64) : Wire (encode value).toList value := by
  -- The existing Compact round trip certifies the same unsigned byte writer.
  let signed := ThriftCompact.unzigzag value.toNat
  have code : ThriftCompact.zigzag signed = value.toNat := ThriftCompact.zigzag_unzigzag _
  have hencode : ThriftCompact.encodeSigned? .i64 signed = some (encode value) := by
    have bound : value.toNat < 2 ^ ThriftCompact.Width.i64.bits := UInt64.toNat_lt value
    rw [ThriftCompact.encodeSigned?, code, ite_eq_left bound]
    rfl
  have hread : ThriftCompact.readSigned .i64 .canonical (encode value) 0 =
      .ok (signed, (encode value).length) := by
    simpa using ThriftCompact.readSigned_encodeSigned? hencode .canonical Bytes.empty Bytes.empty
  obtain ⟨_, octets, suffix, hsplit, wire, count, cursor⟩ :=
    ThriftCompact.readSigned_ok_iff.mp hread
  have hsize : ((encode value).toList).length = octets.length := by simpa using cursor
  rw [List.drop_zero] at hsplit
  rw [hsplit, List.length_append] at hsize
  have hsuffix : suffix = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hsuffix, List.append_nil] at hsplit
  rw [hsplit]
  exact ⟨code ▸ wire, count⟩

public theorem wire_iff_encode {octets : List UInt8} {value : UInt64} :
    Wire octets value ↔ octets = (encode value).toList := by
  constructor
  · intro wire
    simpa [encode] using varintWire_eq_encode wire.1
  · rintro rfl
    exact encode_wire value

public theorem readPrefix_encode (value : UInt64) (leading trailing : Bytes) :
    readPrefix (leading.append ((encode value).append trailing)) leading.length =
      .ok (value, leading.length + (encode value).length) := by
  apply readPrefix_ok_iff.mpr
  refine ⟨(encode value).toList, ?_, encode_wire value, by simp⟩
  simp only [Bytes.toList_append, ← List.drop_drop, ← Bytes.length_toList leading,
    ← Bytes.length_toList (encode value), List.drop_left]

public theorem readExact_ok_iff {source : Bytes} {value : UInt64} :
    readExact source = .ok value ↔ source = encode value := by
  constructor
  · intro h
    cases hread : readPrefix source 0 with
    | error error => simp [readExact, hread] at h
    | ok result =>
      obtain ⟨decoded, next⟩ := result
      by_cases hnext : next = source.length
      · obtain rfl : decoded = value := by simpa [readExact, hread, hnext] using h
        obtain ⟨octets, hsplit, wire, _⟩ := readPrefix_ok_iff.mp hread
        apply Bytes.ext
        simpa only [List.drop_zero, wire_iff_encode.mp wire, hnext, ← Bytes.length_toList source,
          List.drop_length, List.append_nil] using hsplit
      · simp [readExact, hread, hnext] at h
  · rintro rfl
    have hread : readPrefix (encode value) 0 = .ok (value, (encode value).length) := by
      simpa using readPrefix_encode value Bytes.empty Bytes.empty
    simp [readExact, hread]

end Silmaril.Proofs.Formats.Binary.CanonicalULEB128
