module

public import Silmaril.Formats.Xml.Defs
import Silmaril.Proofs.Formats.Xml.Basic

/-! # Facts about the XML byte adapter

Line-end normalization, the decoding boundary, and kernel-checked acceptance
and rejection examples. The executable regression suite is
`Silmaril.Formats.Xml.Tests`. -/

public section

namespace Silmaril.Formats.Xml

/-- After §2.11 normalization no carriage return remains. -/
theorem normalizeLineEnds_no_cr (cs : List Char) : '\r' ∉ normalizeLineEnds cs :=
  Proofs.Formats.Xml.normalizeLineEnds_no_cr cs

theorem decode_utf16be_bom (rest : Bytes) :
    decode (0xFE :: 0xFF :: rest) = .error ⟨.unsupportedEncoding "UTF-16", 0⟩ := rfl

theorem decode_utf16le_bom (rest : Bytes) :
    decode (0xFF :: 0xFE :: rest) = .error ⟨.unsupportedEncoding "UTF-16", 0⟩ := rfl

theorem parse?_accepts_element : (parse? "<a b='c'>d</a>".toUTF8.toList).isSome := by decide +kernel

theorem parse?_accepts_namespaced :
    (parse? "<p:a xmlns:p='urn:x' p:b='1'/>".toUTF8.toList).isSome := by decide +kernel

theorem parse?_rejects_mismatched_end_tag : (parse? "<a></b>".toUTF8.toList).isNone := by decide +kernel

theorem parse?_rejects_undeclared_prefix : (parse? "<p:a/>".toUTF8.toList).isNone := by decide +kernel

theorem parse?_rejects_undeclared_entity : (parse? "<a>&x;</a>".toUTF8.toList).isNone := by
  decide +kernel

theorem parse?_rejects_internal_subset :
    (parse? "<!DOCTYPE a [<!ENTITY x 'y'>]><a/>".toUTF8.toList).isNone := by decide +kernel

theorem parse?_rejects_ill_formed_utf8 : (parse? [0x3C, 0x61, 0xFF, 0x2F, 0x3E]).isNone := by
  decide +kernel

end Silmaril.Formats.Xml
