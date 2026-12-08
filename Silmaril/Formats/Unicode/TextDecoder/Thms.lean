module

public import Silmaril.Formats.Unicode.TextDecoder.Defs
public import Silmaril.Formats.TextDecoder.Partial.Defs
import Silmaril.Proofs.Formats.Unicode.TextDecoder

/-!
# `Formats.Unicode` as `Formats.TextDecoder` objects: equations

* The foundation's decoders are the `Formats.Unicode` ones: `utf8Dec = utf8StrictDec`,
  `utf8Codeword` agrees, `utf16Dec be = utf16BytesDec` (with `true` ↦ `.big`),
  `uint32Char = UTF32.decodeUnit?`, and `natChar` factors through code points
  (`CodePoint.ofNat?`, then `CodePoint.toChar?`).
* Codeword decoders accept exactly one strict codeword.
* The strict WTF-8 projection is strict UTF-8; the lossy one extends it.
-/

public section

namespace Silmaril.Formats.Unicode.Decoders

open Silmaril.Formats.TextDecoder

theorem utf8Dec_eq_utf8StrictDec : utf8Dec = utf8StrictDec :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8Dec_eq_utf8StrictDec

theorem utf8Dec_eq_some_iff {b : List UInt8} {s : String} :
    utf8Dec b = some s ↔ b = UTF8.encodeChars s.toList :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8Dec_eq_some_iff

theorem utf8Codeword_eq_some_iff {b : List UInt8} {c : Char} :
    utf8Codeword b = some c ↔ b = UTF8.encodeChar c :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8Codeword_eq_some_iff

/-- The foundation's `utf8Codeword` (through `String.fromUTF8?`) is `Decoders.utf8Codeword`. -/
theorem utf8Codeword_eq : Silmaril.Formats.TextDecoder.utf8Codeword = utf8Codeword :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8Codeword_eq

theorem utf16Codeword_eq_some_iff {us : List UInt16} {c : Char} :
    utf16Codeword us = some c ↔ us = UTF16.encodeChar c :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf16Codeword_eq_some_iff

theorem utf16_eq_encodeBytes (be : Bool) (s : String) :
    Silmaril.Unicode.utf16 be s = UTF16.encodeBytes (if be then .big else .little) s.toList :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf16_eq_encodeBytes be s

/-- The foundation's `utf16Dec` is strict UTF-16BE/LE with no byte-order-mark handling. -/
theorem utf16Dec_eq (be : Bool) : utf16Dec be = utf16BytesDec (if be then .big else .little) :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf16Dec_eq be

theorem uint32Char_eq : uint32Char = UTF32.decodeUnit? :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.uint32Char_eq

/-- `natChar` is `Nat → CodePoint` (partial, the codespace) then the scalar projection. -/
theorem natChar_eq (n : Nat) : natChar n = (CodePoint.ofNat? n).bind CodePoint.toChar? :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.natChar_eq n

theorem wtf8StrictDec_eq : wtf8StrictDec = utf8StrictDec :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.wtf8StrictDec_eq

/-- Lossy WTF-8 extends strict UTF-8 in the decoder order: on UTF-8 input they agree. -/
theorem utf8Dec_le_wtf8LossyDec : PDec.of utf8Dec ≤ PDec.of wtf8LossyDec :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8Dec_le_wtf8LossyDec

end Silmaril.Formats.Unicode.Decoders

end
