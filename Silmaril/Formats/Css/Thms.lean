module

public import Silmaril.Formats.Css.Defs
import Silmaril.Proofs.Formats.Css.Decode

/-! # Facts about the CSS Syntax Level 3 byte adapters

General statements about decoding and the adapters, then kernel-checked
acceptance and rejection examples for the entry points of §5.4. The
executable regression suite is `Silmaril.Formats.Css.Tests`. -/

public section

namespace Silmaril.Formats.Css

/-! ## Partiality of the adapters -/

/-- `parse?` fails exactly on the byte strings whose encoding is unsupported:
    CSS error recovery accepts every other input. -/
theorem parse?_eq_none_iff (bytes : Bytes) :
    parse? bytes = none ↔ ∃ u, Decode.sniff bytes = .error u := by
  unfold parse? parseStylesheetWithDiagnostics Decode.stylesheet
  cases Decode.sniff bytes <;> simp [Except.map]

/-- The entry points without a syntax-error outcome are total. -/
theorem parseBlockContents?_isSome (bytes : Bytes) : (parseBlockContents? bytes).isSome := rfl
theorem parseStylesheetContents?_isSome (bytes : Bytes) : (parseStylesheetContents? bytes).isSome := rfl
theorem parseListOfComponentValues?_isSome (bytes : Bytes) :
    (parseListOfComponentValues? bytes).isSome := rfl
theorem parseCommaSeparatedListOfComponentValues?_isSome (bytes : Bytes) :
    (parseCommaSeparatedListOfComponentValues? bytes).isSome := rfl

/-! ## Decoding (§3.2, §3.3) -/

/-- On ASCII bytes the UTF-8 decoder is the identity on code points. -/
theorem Decode.utf8_ascii (bs : Bytes) (h : ∀ b ∈ bs, b < 0x80) :
    Decode.utf8 bs = bs.map fun b => Char.ofNat b.toNat :=
  Proofs.Formats.Css.Decode.utf8_ascii bs h

/-- Filtered code points contain no CR, FF or NUL (§3.3). -/
theorem Decode.filter_clean (cs : List Char) :
    ∀ c ∈ Decode.filter cs, c ≠ '\r' ∧ c ≠ '\x0C' ∧ c ≠ '\x00' :=
  Proofs.Formats.Css.Decode.filter_clean cs

theorem sniff_utf16be_bom (rest : Bytes) : Decode.sniff (0xFE :: 0xFF :: rest) = .error .utf16Bom := rfl
theorem sniff_utf16le_bom (rest : Bytes) : Decode.sniff (0xFF :: 0xFE :: rest) = .error .utf16Bom := rfl
theorem sniff_utf8_bom (rest : Bytes) : Decode.sniff (0xEF :: 0xBB :: 0xBF :: rest) = .ok rest := rfl

theorem parse?_rejects_legacy_charset :
    parse? "@charset \"koi8-r\"; a{}".toUTF8.toList = none := by decide +kernel

theorem parse?_accepts_utf16_charset :
    (parse? "@charset \"utf-16\"; a{}".toUTF8.toList).isSome := by decide +kernel

theorem parse?_accepts_ill_formed_utf8 : (parse? [0x61, 0xFF, 0x7B, 0x7D]).isSome := by decide +kernel

/-! ## Entry points (§5.4), kernel-checked -/

theorem parseRule?_accepts_qualified : (parseRule? " a { b: c } ".toUTF8.toList).isSome := by
  decide +kernel

theorem parseRule?_accepts_statement_at_rule : (parseRule? "@import url(x);".toUTF8.toList).isSome := by
  decide +kernel

theorem parseRule?_rejects_empty : (parseRule? "  ".toUTF8.toList).isNone := by decide +kernel

theorem parseRule?_rejects_two_rules : (parseRule? "a{}b{}".toUTF8.toList).isNone := by decide +kernel

theorem parseRule?_rejects_unterminated : (parseRule? "a b".toUTF8.toList).isNone := by decide +kernel

theorem parseDeclaration?_accepts : (parseDeclaration? "color: red !important".toUTF8.toList).isSome := by
  decide +kernel

theorem parseDeclaration?_rejects_missing_colon : (parseDeclaration? "color red".toUTF8.toList).isNone := by
  decide +kernel

theorem parseDeclaration?_rejects_brace_block_with_others :
    (parseDeclaration? "a: b {c}".toUTF8.toList).isNone := by decide +kernel

theorem parseComponentValue?_accepts_function :
    (parseComponentValue? " f(a, [b]) ".toUTF8.toList).isSome := by decide +kernel

theorem parseComponentValue?_rejects_two_values :
    (parseComponentValue? "a b".toUTF8.toList).isNone := by decide +kernel

end Silmaril.Formats.Css
