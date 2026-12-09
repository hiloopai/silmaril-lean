module

public import Silmaril.Formats.Parser.Encoding.Defs
import Silmaril.Formats.Parser.Relation.Thms

public section

namespace Silmaril.Proofs.Formats.Parser.Encoding

open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.Encoding

universe v

variable {A : Type v}

theorem utf8Pull_iff (R : StringParse A) (b : List UInt8) (a : A) :
    utf8Pull R b a ↔ ∃ s, Silmaril.Unicode.utf8 s = b ∧ R s a :=
  ⟨fun ⟨s, h, r⟩ => ⟨s, Silmaril.Unicode.utf8?_eq_some_iff.mp h, r⟩,
    fun ⟨s, h, r⟩ => ⟨s, Silmaril.Unicode.utf8?_eq_some_iff.mpr h, r⟩⟩

theorem utf16Pull_iff (e : Silmaril.Formats.Utf16.Endian) (R : StringParse A)
    (b : List UInt8) (a : A) :
    utf16Pull e R b a ↔ ∃ s, Silmaril.Unicode.utf16 (isBig e) s = b ∧ R s a :=
  ⟨fun ⟨s, h, r⟩ => ⟨s, (Silmaril.Unicode.utf16?_eq_some_iff _).mp h, r⟩,
    fun ⟨s, h, r⟩ => ⟨s, (Silmaril.Unicode.utf16?_eq_some_iff _).mpr h, r⟩⟩

theorem utf8Pull_encode (R : StringParse A) (s : String) (a : A) :
    utf8Pull R (Silmaril.Unicode.utf8 s) a ↔ R s a := by
  rw [utf8Pull_iff]
  exact ⟨fun ⟨t, h, r⟩ => Silmaril.Unicode.utf8_injective h ▸ r, fun r => ⟨s, rfl, r⟩⟩

theorem utf16Pull_encode (e : Silmaril.Formats.Utf16.Endian) (R : StringParse A) (s : String)
    (a : A) : utf16Pull e R (Silmaril.Unicode.utf16 (isBig e) s) a ↔ R s a := by
  rw [utf16Pull_iff]
  exact ⟨fun ⟨t, h, r⟩ => Silmaril.Unicode.utf16_injective _ h ▸ r, fun r => ⟨s, rfl, r⟩⟩

theorem encode_comp_utf8 :
    ParseAST.comp (ParseAST.graph Silmaril.Unicode.utf8) utf8 = ParseAST.ident := by
  funext s t
  apply propext
  constructor
  · rintro ⟨b, (hb : Silmaril.Unicode.utf8 s = b), (ht : Silmaril.Unicode.utf8? b = some t)⟩
    subst hb
    rw [Silmaril.Unicode.utf8?_utf8] at ht
    exact Option.some.inj ht
  · rintro (rfl : s = t)
    exact ⟨_, rfl, Silmaril.Unicode.utf8?_utf8 s⟩

theorem utf16Pull_eq_pull_transcode (e : Silmaril.Formats.Utf16.Endian) (R : StringParse A) :
    utf16Pull e R = ParseAST.pull (utf16ToUtf8 e) (utf8Pull R) := by
  unfold utf16Pull utf8Pull utf16ToUtf8
  rw [← ParseAST.pull_comp, ParseAST.comp_assoc, encode_comp_utf8, ParseAST.comp_ident]

theorem utf16_odd_one (e : Silmaril.Formats.Utf16.Endian) (x : UInt8) (s : String) :
    ¬ utf16 e [x] s := by
  intro h
  change Option.map String.ofList (Silmaril.Unicode.utf16Chars (isBig e) [x]) = some s at h
  simp [Silmaril.Unicode.utf16Chars] at h

theorem utf8Pull_ne_utf16Pull {R : StringParse A} {a : A} (h : R "A" a)
    (e : Silmaril.Formats.Utf16.Endian) : utf8Pull R ≠ utf16Pull e R := by
  intro heq
  have hA : Silmaril.Unicode.utf8? [0x41] = some "A" := by decide
  have h8 : utf8Pull R [0x41] a := ⟨"A", hA, h⟩
  rw [heq] at h8
  obtain ⟨s, hs, _⟩ := h8
  exact utf16_odd_one e 0x41 s hs

theorem utf16Bom_little (b : List UInt8) (s : String) :
    utf16Bom (0xFF :: 0xFE :: b) s ↔ utf16 .little b s := by
  simp [utf16Bom, utf16BomDecode, utf16, isBig, ParseAST.ofPartial]

theorem utf16Bom_big (b : List UInt8) (s : String) :
    utf16Bom (0xFE :: 0xFF :: b) s ↔ utf16 .big b s := by
  simp [utf16Bom, utf16BomDecode, utf16, isBig, ParseAST.ofPartial]

end Silmaril.Proofs.Formats.Parser.Encoding
