module

import Silmaril.Formats.Xml.Codec.Transport.Thms

/-! # Kernel-checked examples of XML on the transport layer

* The ISO-8859-1 document `latinBytes` is in the domain of the byte PER pulled
  back along XML decoding, and outside the one pulled back along strict UTF-8:
  the two transports differ off the baseline.
* On baseline bytes both pullbacks relate the same pair.
* Fragments from bytes go through `utf8List` and reject a Latin-1 byte.
-/

namespace Silmaril.Formats.Xml.Codec.Transport.Examples

open Silmaril.Formats.Xml
open Silmaril.Formats.Xml.Codec
open Silmaril.Formats.Transport

abbrev u (s : String) : Xml.Bytes := Silmaril.Unicode.utf8 s

/-- `é` as the single ISO-8859-1 byte `E9`, under a declaration. -/
def latinBytes : Xml.Bytes :=
  u "<?xml version='1.0' encoding='ISO-8859-1'?><a>" ++ [0xE9] ++ u "</a>"

theorem latin_decodes : textDecoder.decode latinBytes =
    some "<?xml version='1.0' encoding='ISO-8859-1'?><a>é</a>" := by decide +kernel

theorem latin_not_utf8 : utf8List.decode latinBytes = none := by decide +kernel

theorem latin_in_xml_pull : (textDecoder.pullPER documentTextPER).Dom latinBytes := by
  rw [← documentBytesPER_eq_pullPER, documentBytesPER_dom_iff]; decide +kernel

theorem latin_not_in_utf8_pull : ¬ (utf8List.pullPER documentTextPER).Dom latinBytes := by
  rintro ⟨s, _, hs, _⟩
  rw [latin_not_utf8] at hs; cases hs

/-- Prefix and attribute order differ; the normalized text PER pulled back along
    XML decoding relates the bytes, and so does its pullback along strict UTF-8. -/
def nsA : Xml.Bytes := u "<p:a xmlns:p='urn:x' x='1' y='2'/>"
def nsB : Xml.Bytes := u "<a xmlns='urn:x' y='2' x='1'/>"

theorem ns_related_xml : (textDecoder.pullPER documentTextNormPER).rel nsA nsB := by
  rw [← documentBytesNormPER_eq_pullPER]
  have h : (parse? nsA).map normalize = (parse? nsB).map normalize ∧ (parse? nsA).isSome := by
    decide +kernel
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h.2
  rw [hd] at h
  obtain ⟨d', hd', he⟩ := Option.map_eq_some_iff.mp h.1.symm
  exact ⟨d, d', hd, hd', he.symm⟩

theorem ns_related_utf8 : (utf8List.pullPER documentTextNormPER).rel nsA nsB :=
  (pullPER_baseline_iff _ (by decide +kernel) (by decide +kernel)).mp ns_related_xml

theorem fragment_two_roots : (fragmentUtf8Decoder.decode (u "<a/><b/>")).isSome := by
  decide +kernel

theorem fragment_latin_byte : fragmentUtf8Decoder.decode [0xE9] = none := by decide +kernel

end Silmaril.Formats.Xml.Codec.Transport.Examples
