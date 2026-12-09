module

public import Silmaril.Formats.Unicode.UTF8.Defs
public import Silmaril.Formats.Utf8.Defs
import Silmaril.Proofs.Formats.Unicode.UTF8

/-!
# UTF-8 as a variable-width code on code points: lemmas

* **One codeword.** `decodeNat_encodeNat`/`decodeNat_eq_some` and
  `decodeOne_encodeCP`/`decodeOne_eq_some_iff`: `decodeOne` reads exactly one generalized UTF-8
  codeword and returns the rest of the stream, so the code is prefix-free
  (`encodeCP_append_inj`); `length_encodeNat`: the codeword has `width` bytes (1 to 4).
* **Whole strings.** `decode_eq_some_iff`: `decode` succeeds exactly on encodings, and
  `encode` is injective.
* **Strict UTF-8 factors through `Nat`.** `encodeChar_eq_utf8EncodeChar`: `encodeNat ∘
  Char.toNat` *is* Lean core's `String.utf8EncodeChar`; `encode_map_ofChar`: strict UTF-8 is
  generalized UTF-8 on scalar values. `decodeStrict_eq_some_iff`,
  `decodeOneStrict_eq_some_iff`: the strict decoders invert it; `decodeOneStrict_surrogate`: an
  encoded surrogate is rejected. `decodeStrict_isSome_iff`: the strict decoder succeeds exactly
  on the Table 3-7 language `Silmaril.Formats.Utf8.IsWellFormed`; `decodeStrict_eq_fromUTF8?`:
  it agrees with Lean core's `String.fromUTF8?`.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.UTF8

theorem decodeNat_encodeNat {n : Nat} (h : n < 0x110000) (r : List UInt8) :
    decodeNat (encodeNat n ++ r) = some (n, r) :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeNat_encodeNat h r

theorem decodeNat_eq_some {bs r : List UInt8} {n : Nat} (h : decodeNat bs = some (n, r)) :
    n < 0x110000 ∧ bs = encodeNat n ++ r :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeNat_eq_some h

theorem decodeOne_encodeCP (cp : CodePoint) (r : List UInt8) :
    decodeOne (encodeCP cp ++ r) = some (cp, r) :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeOne_encodeCP cp r

theorem decodeOne_eq_some {bs r : List UInt8} {cp : CodePoint}
    (h : decodeOne bs = some (cp, r)) : bs = encodeCP cp ++ r :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeOne_eq_some h

theorem decodeOne_eq_some_iff {bs r : List UInt8} {cp : CodePoint} :
    decodeOne bs = some (cp, r) ↔ bs = encodeCP cp ++ r :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeOne_eq_some_iff

theorem encodeCP_ne_nil (cp : CodePoint) : encodeCP cp ≠ [] :=
  Silmaril.Proofs.Formats.Unicode.UTF8.encodeCP_ne_nil cp

theorem encodeCP_append_inj {a b : CodePoint} {r s : List UInt8}
    (h : encodeCP a ++ r = encodeCP b ++ s) : a = b ∧ r = s :=
  Silmaril.Proofs.Formats.Unicode.UTF8.encodeCP_append_inj h

theorem encodeCP_injective : Function.Injective encodeCP :=
  Silmaril.Proofs.Formats.Unicode.UTF8.encodeCP_injective

theorem length_encodeNat (n : Nat) : (encodeNat n).length = width n :=
  Silmaril.Proofs.Formats.Unicode.UTF8.length_encodeNat n

theorem width_pos (n : Nat) : 0 < width n :=
  Silmaril.Proofs.Formats.Unicode.UTF8.width_pos n

theorem width_le_four (n : Nat) : width n ≤ 4 :=
  Silmaril.Proofs.Formats.Unicode.UTF8.width_le_four n

theorem decodeFuel_encode (cps : List CodePoint) :
    ∀ fuel, (encode cps).length ≤ fuel → decodeFuel fuel (encode cps) = some cps :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeFuel_encode cps

theorem decodeFuel_eq_some {fuel : Nat} {bs : List UInt8} {cps : List CodePoint}
    (h : decodeFuel fuel bs = some cps) : bs = encode cps :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeFuel_eq_some h

theorem decode_eq_some_iff {bs : List UInt8} {cps : List CodePoint} :
    decode bs = some cps ↔ bs = encode cps :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decode_eq_some_iff

theorem decode_encode (cps : List CodePoint) : decode (encode cps) = some cps :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decode_encode cps

theorem encode_append (a b : List CodePoint) : encode (a ++ b) = encode a ++ encode b :=
  Silmaril.Proofs.Formats.Unicode.UTF8.encode_append a b

theorem encode_injective : Function.Injective encode :=
  Silmaril.Proofs.Formats.Unicode.UTF8.encode_injective

/-- The factorization `encodeChar = encodeNat ∘ Char.toNat` is Lean core's encoder. -/
theorem encodeChar_eq_utf8EncodeChar (c : Char) : encodeChar c = String.utf8EncodeChar c :=
  Silmaril.Proofs.Formats.Unicode.UTF8.encodeChar_eq_utf8EncodeChar c

theorem encodeChar_eq_encodeCP (c : Char) : encodeChar c = encodeCP (CodePoint.ofChar c) :=
  Silmaril.Proofs.Formats.Unicode.UTF8.encodeChar_eq_encodeCP c

theorem encode_map_ofChar (cs : List Char) :
    encode (cs.map CodePoint.ofChar) = encodeChars cs :=
  Silmaril.Proofs.Formats.Unicode.UTF8.encode_map_ofChar cs

theorem encodeChars_eq_utf8Encode (cs : List Char) :
    encodeChars cs = Silmaril.Formats.Utf8.encode cs :=
  Silmaril.Proofs.Formats.Unicode.UTF8.encodeChars_eq_utf8Encode cs

theorem decodeStrict_eq_some_iff {bs : List UInt8} {cs : List Char} :
    decodeStrict bs = some cs ↔ bs = encodeChars cs :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeStrict_eq_some_iff

theorem decodeOneStrict_eq_some_iff {bs r : List UInt8} {c : Char} :
    decodeOneStrict bs = some (c, r) ↔ bs = encodeChar c ++ r :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeOneStrict_eq_some_iff

theorem decodeOneStrict_surrogate {cp : CodePoint} (h : cp.IsSurrogate) (r : List UInt8) :
    decodeOneStrict (encodeCP cp ++ r) = none :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeOneStrict_surrogate h r

theorem decodeStrict_isSome_iff {bs : List UInt8} :
    (decodeStrict bs).isSome ↔ Silmaril.Formats.Utf8.IsWellFormed bs :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeStrict_isSome_iff

theorem decodeStrict_eq_fromUTF8? (bs : List UInt8) :
    decodeStrict bs = (String.fromUTF8? bs.toByteArray).map String.toList :=
  Silmaril.Proofs.Formats.Unicode.UTF8.decodeStrict_eq_fromUTF8? bs

end Silmaril.Formats.Unicode.UTF8

end
