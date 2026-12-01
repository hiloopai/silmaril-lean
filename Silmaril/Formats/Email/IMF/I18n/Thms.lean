module

public import Silmaril.Formats.Email.IMF.I18n.Defs
public import Silmaril.Formats.Email.IMF.I18n.MessageGlobal
import Silmaril.Proofs.Formats.Email.IMF.I18n.Basic

/-! # Exact lexical extension, profile inclusions and MIME transfer laws -/

@[expose] public section

namespace Silmaril.Formats.Email.IMF.I18n

open Mime Mime.Transfer

theorem mem_utf8NonAscii_iff {w : List UInt8} :
    w ∈ utf8NonAscii ↔ ∃ c : Char, w = Utf8.encode [c] ∧ 0x80 ≤ c.toNat :=
  Silmaril.Proofs.Formats.Email.IMF.I18n.mem_utf8NonAscii_iff

theorem span_utf8NonAscii_iff {input w rest : List UInt8} :
    Span utf8NonAscii input w rest ↔
      input = w ++ rest ∧ ∃ c : Char, w = Utf8.encode [c] ∧ 0x80 ≤ c.toNat :=
  and_congr_right fun _ => mem_utf8NonAscii_iff

theorem takeNonAscii?_iff {input w rest : List UInt8} :
    takeNonAscii? input = some (w, rest) ↔ Span utf8NonAscii input w rest :=
  Silmaril.Proofs.Formats.Email.IMF.I18n.takeNonAscii?_iff

theorem apply6532_extended (base : Lexicon) (r : Rule) (hr : r ≠ .ftext) :
    apply6532 base r = base r + utf8NonAscii := ite_eq_right hr

@[simp] theorem apply6532_ftext (base : Lexicon) : apply6532 base .ftext = base .ftext := rfl

theorem base_le_apply6532 (base : Lexicon) : base ≤ apply6532 base := by
  intro r
  by_cases h : r = .ftext
  · subst r; exact le_rfl
  · rw [apply6532_extended _ _ h]; exact le_sup_left

/-- Every derivation made with the base lexicon remains valid on the same wire. -/
theorem Grammar.ascii_le_utf8 (g : Grammar) (base : Lexicon) :
    g base ≤ g (apply6532 base) := g.monotone (base_le_apply6532 base)

theorem measureLine?_iff {w : Octets} {n : LineLengths} :
    measureLine? w = some n ↔ 13 ∉ w ∧ 10 ∉ w ∧
      ∃ cs, w = Utf8.encode cs ∧ n = ⟨w.length, cs.length⟩ :=
  Silmaril.Proofs.Formats.Email.IMF.I18n.measureLine?_iff

theorem transferAllowed_global (prior) (k : Encoding) (params) :
    transferAllowed prior ⟨"message", "global", params⟩ k = true := rfl

theorem transferAllowed_other (prior) {m : Entity.MediaType} (h : isMessageGlobal m = false) (k : Encoding) :
    transferAllowed prior m k = prior m k := by simp [transferAllowed, h]

theorem globalBody_iff {message : EncRel Octets HeaderValues} {r k wire payload} :
    GlobalBody message r k wire payload ↔
      decode? r k wire = some payload ∧ GlobalPayload message payload :=
  and_congr_left fun _ => decode?_iff.symm

/-- A seven-bit-safe enclosing spelling for every exact global payload. -/
theorem base64_globalBody {message : EncRel Octets HeaderValues} {p}
    (hp : GlobalPayload message p) : GlobalBody message .standard .base64 (B64.encode p) p ∧
      Domain.sevenBit.Accepts (B64.encode p) :=
  ⟨⟨(B64.encode_generated p).accepts, hp⟩,
    Generated.wireDomain (form := .binary) (k := .base64) (B64.encode_generated p) rfl⟩

theorem quotedPrintable_globalBody {message : EncRel Octets HeaderValues} {p}
    (hp : GlobalPayload message p) : GlobalBody message .standard .quotedPrintable (QP.encodeBinary p) p ∧
      Domain.sevenBit.Accepts (QP.encodeBinary p) :=
  ⟨⟨Generated.decodes (k := .quotedPrintable) (form := .binary) (QP.encodeBinary_generated p), hp⟩,
    Generated.wireDomain (form := .binary) (k := .quotedPrintable) (QP.encodeBinary_generated p) rfl⟩

end Silmaril.Formats.Email.IMF.I18n
