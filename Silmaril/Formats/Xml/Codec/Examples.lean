module

import Silmaril.Formats.Xml.Codec.Thms

/-! # Kernel-checked examples of the XML carriers, codecs and PERs

Each example is checked by the kernel (`decide +kernel`) on the executable
parser; the two helper lemmas turn computed normalized values into PER facts.

* syntax versus normalized values: prefixes, attribute order, CDATA and
  comments are seen by the syntax PER and not by the normalized PER;
* encodings: a UTF-8 byte order mark, an ISO-8859-1 declaration (inside and
  outside the UTF-8 baseline), US-ASCII and UTF-16;
* document versus fragment: inputs accepted by one reading and not the other;
* invalid inputs, outside every domain.
-/

namespace Silmaril.Formats.Xml.Codec.Examples

open CategoryTheory
open Silmaril.Formats.Xml
open Silmaril.Formats.Xml.Codec
open Silmaril.Formats.Xml.Adapter (Plain plainOf)

/-- UTF-8 bytes of a string literal. -/
abbrev u (s : String) : Bytes := Silmaril.Unicode.utf8 s

theorem normRel_of {b b' : Bytes} {p : Plain} (h : (parse? b).map normalize = some p)
    (h' : (parse? b').map normalize = some p) : documentBytesNormPER.rel b b' := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨d', hd', he⟩ := Option.map_eq_some_iff.mp h'
  exact ⟨d, d', hd, hd', he.symm⟩

theorem not_rel_of_map_ne {β : Type} (f : Document → β) {b b' : Bytes}
    (h : (parse? b).map f ≠ (parse? b').map f) : ¬ documentBytesPER.rel b b' := by
  rintro ⟨d, hd, hd'⟩; simp [hd, hd'] at h

/-! ## Syntax and normalized values -/

/-- Prefix, default namespace and attribute order differ; expanded names agree. -/
def nsA : Bytes := u "<p:a xmlns:p='urn:x' x='1' y='2'/>"
def nsB : Bytes := u "<a xmlns='urn:x' y='2' x='1'/>"

theorem nsA_normalize :
    (parse? nsA).map normalize = some (.element "{urn:x}a" [("x", "1"), ("y", "2")] []) := by
  decide +kernel

theorem nsB_normalize :
    (parse? nsB).map normalize = some (.element "{urn:x}a" [("x", "1"), ("y", "2")] []) := by
  decide +kernel

theorem ns_norm_related : documentBytesNormPER.rel nsA nsB := normRel_of nsA_normalize nsB_normalize

theorem ns_syntax_unrelated : ¬ documentBytesPER.rel nsA nsB :=
  not_rel_of_map_ne (fun d => plainOf d.root) (by decide +kernel)

/-- CDATA, a comment and split text against one text node. -/
def textA : Bytes := u "<a>x<![CDATA[y]]><!--c--></a>"
def textB : Bytes := u "<a>xy</a>"

theorem text_norm_related : documentBytesNormPER.rel textA textB :=
  normRel_of (p := .element "a" [] [.text "xy"]) (by decide +kernel) (by decide +kernel)

theorem text_syntax_unrelated : ¬ documentBytesPER.rel textA textB :=
  not_rel_of_map_ne (fun d => plainOf d.root) (by decide +kernel)

/-- Different local names stay apart after normalization. -/
theorem norm_separates : ¬ documentBytesNormPER.rel (u "<a/>") (u "<b/>") := by
  rintro ⟨d, d', hd, hd', he⟩
  have h : (parse? (u "<a/>")).map normalize ≠ (parse? (u "<b/>")).map normalize := by
    decide +kernel
  exact h (by rw [hd, hd']; exact congrArg some he)

/-! ## Encodings -/

/-- A UTF-8 byte order mark does not change the document. -/
theorem bom_related : documentBytesPER.rel (utf8Bom ++ u "<a/>") (u "<a/>") := by
  have h : (parse? (u "<a/>")).isSome := by decide +kernel
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
  have hdec : decodeText? (utf8Bom ++ u "<a/>") = decodeText? (u "<a/>") := by decide +kernel
  obtain ⟨s, hs, hsd⟩ := (parse?_eq_some_iff _ d).mp hd
  exact ⟨d, (parse?_eq_some_iff _ d).mpr ⟨s, hdec.trans hs, hsd⟩, hd⟩

/-- Text declaring ISO-8859-1, with `é`. -/
def latinDecl : String := "<?xml version='1.0' encoding='ISO-8859-1'?><a>é</a>"

/-- Its UTF-8 bytes are outside the baseline: the two bytes of `é` are read as
    two Latin-1 characters, so bytes and text give different documents. -/
theorem latinDecl_not_baseline : Utf8Baseline (u latinDecl) = false := by decide +kernel

theorem latinDecl_bytes_ne_text :
    (parse? (u latinDecl)).map normalize = some (.element "a" [] [.text "Ã©"]) ∧
      (parseText? latinDecl).map normalize = some (.element "a" [] [.text "é"]) := by
  decide +kernel

/-- The same document in ISO-8859-1 bytes: `é` is the single byte `E9`. -/
def latinBytes : Bytes := u "<?xml version='1.0' encoding='ISO-8859-1'?><a>" ++ [0xE9] ++ u "</a>"

theorem latinBytes_related_to_text :
    (parse? latinBytes).map normalize = some (.element "a" [] [.text "é"]) := by decide +kernel

/-- Without the declaration, `E9` is ill-formed UTF-8 and the bytes are rejected. -/
theorem latin_byte_without_decl : (parse? (u "<a>" ++ [0xE9] ++ u "</a>")).isNone := by
  decide +kernel

/-- Declared US-ASCII rejects a byte at or above `80`. -/
theorem ascii_rejects_high :
    (parse? (u "<?xml version='1.0' encoding='US-ASCII'?><a>" ++ [0xE9] ++ u "</a>")).isNone := by
  decide +kernel

/-- A byte order mark with a non-UTF-8 declaration is rejected. -/
theorem bom_latin_rejected :
    (parse? (utf8Bom ++ u "<?xml version='1.0' encoding='ISO-8859-1'?><a/>")).isNone := by
  decide +kernel

/-- Declared UTF-8 is in the baseline. -/
theorem utf8Decl_baseline :
    Utf8Baseline (u "<?xml version='1.0' encoding='UTF-8'?><a/>") = true := by decide +kernel

/-- The UTF-16BE spelling of `<a/>` is outside the XML byte relation. -/
theorem utf16_rejected : (parse? (0xFE :: 0xFF :: Silmaril.Unicode.utf16 true "<a/>")).isNone :=
  by rw [parse?_utf16be]; rfl

/-! ## Document and fragment -/

theorem text_fragment_not_document :
    (parseFragmentText? "hello").map normalizeFragment = some [.text "hello"] ∧
      (parseText? "hello").isNone := by
  decide +kernel

theorem two_roots_fragment_not_document :
    (parseFragmentText? "<a/><b/>").map normalizeFragment =
        some [.element "a" [] [], .element "b" [] []] ∧
      (parseText? "<a/><b/>").isNone := by
  decide +kernel

theorem declaration_document_not_fragment :
    (parseText? "<?xml version='1.0'?><a/>").isSome ∧
      (parseFragmentText? "<?xml version='1.0'?><a/>").isNone := by
  decide +kernel

theorem doctype_document_not_fragment :
    (parseText? "<!DOCTYPE a><a/>").isSome ∧ (parseFragmentText? "<!DOCTYPE a><a/>").isNone := by
  decide +kernel

theorem fragment_norm_related : fragmentTextNormPER.rel "a<![CDATA[b]]>" "ab" := by
  have h : (parseFragmentText? "a<![CDATA[b]]>").map normalizeFragment = some [.text "ab"] := by
    decide +kernel
  have h' : (parseFragmentText? "ab").map normalizeFragment = some [.text "ab"] := by
    decide +kernel
  obtain ⟨d, hd, hn⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨d', hd', hn'⟩ := Option.map_eq_some_iff.mp h'
  exact ⟨d, d', hd, hd', hn.trans hn'.symm⟩

/-- Fragment bytes are UTF-8 only: a Latin-1 byte is rejected. -/
theorem fragment_latin_byte_rejected : (parseFragmentBytes? [0xE9]).isNone := by decide +kernel

/-- Namespace declarations must be inside the fragment. -/
theorem fragment_namespaces :
    (parseFragmentText? "<p:a/>").isNone ∧
      (parseFragmentText? "<p:a xmlns:p='urn:x'/>").map normalizeFragment =
        some [.element "{urn:x}a" [] []] := by
  decide +kernel

/-! ## Invalid inputs -/

theorem mismatched_outside_domain : ¬ documentBytesPER.Dom (u "<a></b>") := by
  rw [documentBytesPER_dom_iff]; decide +kernel

theorem ill_formed_utf8_outside_domain : ¬ documentBytesNormPER.Dom [0x3C, 0x61, 0xFF, 0x2F, 0x3E] := by
  rw [documentBytesNormPER_dom_iff]; decide +kernel

/-! ## PER morphisms -/

theorem utf8Hom_apply : utf8Hom.toFun "<a/>" = [0x3C, 0x61, 0x2F, 0x3E] := by
  show Silmaril.Unicode.utf8 "<a/>" = ([0x3C, 0x61, 0x2F, 0x3E] : List UInt8); decide

theorem decode_utf8_roundtrip :
    (utf8Hom ≫ decodeHom).toFun "<a>é</a>" = "<a>é</a>" :=
  decodeHom_utf8Hom (s := "<a>é</a>") (by decide +kernel)

end Silmaril.Formats.Xml.Codec.Examples
