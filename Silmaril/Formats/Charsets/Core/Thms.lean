module

public import Silmaril.Formats.Charsets.Core.Defs
public import Mathlib.Logic.Equiv.Defs
import Silmaril.Proofs.Formats.Charsets.Core.Basic

/-!
# Legacy coded character sets: decoder lemmas

* A byte decodes to `c` exactly when its table entry is `c`'s code point (`decodeByte_eq_some_iff`).
* A total table decodes every byte and every byte list (`decodeByte_isSome_of_isTotal`,
  `decode_isSome_of_isTotal`).
* `isInjective` (a bitmap check) means the assigned entries are distinct
  (`nodup_of_isInjective`). An injective table decodes uniquely: distinct bytes give distinct characters
  (`decodeByte_injective`), so distinct byte lists give distinct strings (`decode_injective`).
* A table read as a `CodewordDecoder` decodes like the table (`toCodewordDecoder_decode`).
* For an injective table, `encodeChar` inverts `decodeByte` (`encodeChar_eq_some_of_decodeByte`,
  `decodeByte_of_encodeChar`).
* A permutation of ISO/IEC 8859-1 (`isLatin1Permutation`: total, injective, code points below
  256) has a byte for every character `U+0000..U+00FF`, by the pigeonhole principle
  (`exists_decodeByte_of_isLatin1Permutation`). Between two of them, byte renaming
  (`transcodeByte`) is total and invertible: `latin1Renaming` is the permutation of `UInt8`.

Proofs: `Silmaril.Proofs.Formats.Charsets.Core.Basic`.
-/

@[expose] public section

namespace Silmaril.Formats.Charsets

theorem scalar?_eq_some_iff {n : Nat} {c : Char} : scalar? n = some c ↔ n = c.toNat :=
  Proofs.Formats.Charsets.Core.scalar?_eq_some_iff

namespace SingleByte

theorem decodeByte_eq_some_iff {t : SingleByte} {b : UInt8} {c : Char} :
    t.decodeByte b = some c ↔ t.codeAt b.toNat = c.toNat :=
  Proofs.Formats.Charsets.Core.decodeByte_eq_some_iff

theorem decodeByte_isSome_of_isTotal {t : SingleByte} (h : t.isTotal = true) (b : UInt8) :
    (t.decodeByte b).isSome :=
  Proofs.Formats.Charsets.Core.decodeByte_isSome_of_isTotal h b

theorem decode_isSome_of_isTotal {t : SingleByte} (h : t.isTotal = true) (bs : List UInt8) :
    (t.decode bs).isSome :=
  Proofs.Formats.Charsets.Core.decode_isSome_of_isTotal h bs

theorem nodup_of_isInjective {t : SingleByte} (h : t.isInjective = true) :
    (t.codes.toList.filter fun n => (scalar? n).isSome).Nodup :=
  Proofs.Formats.Charsets.Core.nodup_of_isInjective h

theorem decodeByte_injective {t : SingleByte} (h : t.isInjective = true) {a b : UInt8} {c : Char}
    (ha : t.decodeByte a = some c) (hb : t.decodeByte b = some c) : a = b :=
  Proofs.Formats.Charsets.Core.decodeByte_injective h ha hb

theorem decode_eq_some_iff {t : SingleByte} {bs : List UInt8} {s : String} :
    t.decode bs = some s ↔ bs.mapM t.decodeByte = some s.toList :=
  Proofs.Formats.Charsets.Core.decode_eq_some_iff

theorem decode_injective {t : SingleByte} (h : t.isInjective = true) {u v : List UInt8}
    {s : String} (hu : t.decode u = some s) (hv : t.decode v = some s) : u = v :=
  Proofs.Formats.Charsets.Core.decode_injective h hu hv

theorem toCodewordDecoder_decode (t : SingleByte) (bs : List UInt8) :
    t.toCodewordDecoder.decode bs = t.decode bs :=
  Proofs.Formats.Charsets.Core.toCodewordDecoder_decode t bs

theorem encodeChar_eq_some_of_decodeByte {t : SingleByte} (h : t.isInjective = true) {b : UInt8}
    {c : Char} (hb : t.decodeByte b = some c) : t.encodeChar c = some b :=
  Proofs.Formats.Charsets.Core.encodeChar_eq_some_of_decodeByte h hb

theorem decodeByte_of_encodeChar {t : SingleByte} (hs : t.codes.size ≤ 256) {b : UInt8} {c : Char}
    (h : t.encodeChar c = some b) : t.decodeByte b = some c :=
  Proofs.Formats.Charsets.Core.decodeByte_of_encodeChar hs h

theorem exists_decodeByte_of_isLatin1Permutation {t : SingleByte}
    (h : t.isLatin1Permutation = true) (c : Char) (hc : c.toNat < 256) :
    ∃ b, t.decodeByte b = some c :=
  Proofs.Formats.Charsets.Core.exists_decodeByte_of_isLatin1Permutation h c hc

theorem decodeByte_lt_of_isLatin1Permutation {t : SingleByte} (h : t.isLatin1Permutation = true)
    {b : UInt8} {c : Char} (hb : t.decodeByte b = some c) : c.toNat < 256 :=
  Proofs.Formats.Charsets.Core.decodeByte_lt_of_isLatin1Permutation h hb

theorem transcodeByte_of_isLatin1Permutation {s d : SingleByte}
    (hs : s.isLatin1Permutation = true) (hd : d.isLatin1Permutation = true) (b : UInt8) :
    (s.transcodeByte d b).isSome :=
  Proofs.Formats.Charsets.Core.transcodeByte_of_isLatin1Permutation hs hd b

theorem transcodeByte_inverse {s d : SingleByte} (hs : s.isInjective = true)
    (hd : d.codes.size ≤ 256) {a b : UInt8} (h : s.transcodeByte d a = some b) :
    d.transcodeByte s b = some a :=
  Proofs.Formats.Charsets.Core.transcodeByte_inverse hs hd h

theorem size_of_isLatin1Permutation {t : SingleByte} (h : t.isLatin1Permutation = true) :
    t.codes.size = 256 :=
  Proofs.Formats.Charsets.Core.size_of_isTotal (Proofs.Formats.Charsets.Core.isTotal_of_isLatin1Permutation h)

theorem isInjective_of_isLatin1Permutation {t : SingleByte} (h : t.isLatin1Permutation = true) :
    t.isInjective = true :=
  Proofs.Formats.Charsets.Core.isInjective_of_isLatin1Permutation h

/-- Byte renaming between two permutations of ISO/IEC 8859-1, as a permutation of `UInt8`:
byte `b` of `s` goes to the byte of `d` with the same character. -/
def latin1Renaming (s d : SingleByte) (hs : s.isLatin1Permutation = true)
    (hd : d.isLatin1Permutation = true) : UInt8 ≃ UInt8 where
  toFun b := (s.transcodeByte d b).getD 0
  invFun b := (d.transcodeByte s b).getD 0
  left_inv b := by
    obtain ⟨b', h⟩ := Option.isSome_iff_exists.1 (transcodeByte_of_isLatin1Permutation hs hd b)
    simp [h, transcodeByte_inverse (isInjective_of_isLatin1Permutation hs)
      (size_of_isLatin1Permutation hd).le h]
  right_inv b := by
    obtain ⟨b', h⟩ := Option.isSome_iff_exists.1 (transcodeByte_of_isLatin1Permutation hd hs b)
    simp [h, transcodeByte_inverse (isInjective_of_isLatin1Permutation hd)
      (size_of_isLatin1Permutation hs).le h]

end SingleByte

theorem CodewordDecoder.decodeChars_of_ne_nil {d : CodewordDecoder} {bs : List UInt8}
    (h : bs ≠ []) :
    d.decodeChars bs = (d.next bs).bind fun p => (d.decodeChars p.2).map (p.1 :: ·) :=
  Proofs.Formats.Charsets.Core.decodeChars_of_ne_nil h

end Silmaril.Formats.Charsets

end
