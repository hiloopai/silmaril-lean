module

public import Silmaril.Formats.TextDecoder.Bytes.Thms
public import Silmaril.Formats.TextDecoder.Instances.Thms
public import Silmaril.Formats.Unicode.TextDecoder.Thms
public import Silmaril.Formats.Alphabets.Latin.Thms
public import Silmaril.Formats.Alphabets.Semitic.Thms
public import Silmaril.Formats.Charsets.TextDecoder.Thms
public import Silmaril.Formats.Binary.CanonicalULEB128.Defs

/-!
# Text-encoding guide examples

The Lean snippets of `docs/formats/text/encoding.md`, so that CI checks them. Keep the two in
sync.
-/

namespace Silmaril.Formats.TextDecoder.GuideExamples

open Silmaril.Formats.TextDecoder CategoryTheory

-- A byte-to-text decoder is `List UInt8 → Option String`.
example : utf8Dec [0x48, 0xC3, 0xA9] = some "Hé" := by decide
example : latin1Dec [0x48, 0xC3, 0xA9] = some "HÃ©" := by decide
example : utf8Dec [0xFF] = none := utf8Dec_reject
example : asciiDec [0xC3, 0xA9] = none := asciiDec_reject

-- Graph extension: ASCII is a restriction of UTF-8 and of Latin-1.
example : PDec.of asciiDec < PDec.of utf8Dec := asciiDec_lt_utf8Dec
example : PDec.of asciiDec ≤ PDec.of latin1Dec := asciiDec_le_latin1Dec
example : IsMax (PDec.of latin1Dec) := isMax_latin1Dec

-- No deterministic join: the two readings of `C3 A9` conflict.
example : ¬ ∃ u : ByteTextOrder, PDec.of utf8Dec ≤ u ∧ PDec.of latin1Dec ≤ u :=
  no_common_extension_utf8_latin1
example : ¬ (graph utf8Dec ⊔ graph latin1Dec).Functional :=
  not_functional_sup_utf8_latin1

-- Unicode: the foundation's UTF-8 decoder is strict UTF-8; lossy WTF-8 extends it.
open Silmaril.Formats.Unicode in
example : utf8Dec = Decoders.utf8StrictDec := Decoders.utf8Dec_eq_utf8StrictDec
open Silmaril.Formats.Unicode in
example : PDec.of utf8Dec ≤ PDec.of Decoders.wtf8LossyDec := Decoders.utf8Dec_le_wtf8LossyDec

-- Alphabets are character decoders with coverage witnesses.
open Silmaril.Formats.Alphabets in
example : CoversText Latin.hexUpper.toPChar.dec "C0FFEE" :=
  (Latin.hexUpper.coversText_iff).mpr (by decide +kernel)
open Silmaril.Formats.Alphabets in
example : ¬ CoversNul Hebrew.withFinals.toPChar.dec := by
  rw [Hebrew.withFinals.coversNul_iff]; decide +kernel

-- Legacy charsets are byte-to-text decoders in the same order.
open Silmaril.Formats.Charsets in
example : (Iso8859.table .p1).toByteTextDecoder = latin1Dec := iso8859_1_eq_latin1Dec
open Silmaril.Formats.Charsets in
example : PDec.of asciiDec ≤ PDec.of Windows1252.microsoft.toByteTextDecoder :=
  asciiDec_le_windows1252_microsoft
open Silmaril.Formats.Charsets in
example : ¬ PDec.of asciiDec ≤ PDec.of (Ebcdic.table .ibm037).toByteTextDecoder :=
  not_asciiDec_le_ibm037
open Silmaril.Formats.Charsets in
example : Iso8859.decode .p15 [0xA4] = some "€" ∧ Iso8859.decode .p1 [0xA4] = some "¤" := by
  decide +kernel

-- Same characters, one codeword each: an isomorphism on the valid inputs.
open Silmaril.Formats.Unicode in
example : Decoders.utf8WordInj ≅ Decoders.scalarInj := Decoders.utf8ScalarIso
-- Widening a unit is a renaming.
example : uint16CharDec ⟶ uint32CharDec := uint16ToUInt32
-- Different byte formats for the same number.
open Silmaril.Formats.Unicode in
example : UTF8.encodeNat 0x80 = [0xC2, 0x80] := by decide +kernel
open Silmaril.Formats.Binary in
example : (CanonicalULEB128.encode 0x80).toList = [0x80, 0x01] := by decide +kernel

end Silmaril.Formats.TextDecoder.GuideExamples
