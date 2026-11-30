module

import all Init.Data.Array.BinSearch
import all Init.Data.String.Defs
meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

/-! Kernel-checked numeric token boundaries for the Rust 1.85.0 Edition 2024 profile. -/

namespace Silmaril.Languages.Rust

-- Reducing the Unicode tables uses list-backed arrays in the kernel.
set_option maxRecDepth 4096

private def trees (source : String) : Option (List TokenTree) :=
  ((lex source).bind group).toOption.map TokenStream.trees

private def significantKinds (source : String) : Option (List RawKind) :=
  (lex source).toOption.map fun raw =>
    (raw.lexemes.map Lexeme.kind).filter (· != .whitespace)

private def issue {α : Type} (result : Except Diagnostic α) : Option (Phase × ErrorCode × Span) :=
  match result with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

private def unicodeSource := "/*é🦀*/(-1.2λ́,2u32,3. )\r\n"

example : (lex unicodeSource).toOption.map (fun raw => (raw.eofByte, raw.lexemes)) =
    some (31, [
      ⟨⟨0, 10⟩, .blockComment, "/*é🦀*/"⟩, ⟨⟨10, 11⟩, .openDelim .paren, "("⟩,
      ⟨⟨11, 12⟩, .punct '-', "-"⟩, ⟨⟨12, 19⟩, .literal (.decimalFloat (some "λ́")), "1.2λ́"⟩,
      ⟨⟨19, 20⟩, .punct ',', ","⟩, ⟨⟨20, 24⟩, .literal (.suffixedInteger .decimal "u32"), "2u32"⟩,
      ⟨⟨24, 25⟩, .punct ',', ","⟩, ⟨⟨25, 27⟩, .literal (.decimalFloat none), "3."⟩,
      ⟨⟨27, 28⟩, .whitespace, " "⟩, ⟨⟨28, 29⟩, .closeDelim .paren, ")"⟩,
      ⟨⟨29, 31⟩, .whitespace, "\r\n"⟩]) := by cbv

example : (lex unicodeSource).toOption.map (fun raw =>
    (String.join (raw.lexemes.map Lexeme.text)).toUTF8) = some unicodeSource.toUTF8 := by cbv

example : trees unicodeSource = some [.group .paren ⟨10, 11⟩ ⟨28, 29⟩ [
    .leaf ⟨11, 12⟩ (.punct '-' .alone),
    .leaf ⟨12, 19⟩ (.literal (.decimalFloat (some "λ́")) "1.2λ́"),
    .leaf ⟨19, 20⟩ (.punct ',' .alone),
    .leaf ⟨20, 24⟩ (.literal (.suffixedInteger .decimal "u32") "2u32"),
    .leaf ⟨24, 25⟩ (.punct ',' .alone), .leaf ⟨25, 27⟩ (.literal (.decimalFloat none) "3.")]] := by cbv

-- U+11380 is an XID start. A leading dot is punctuation even before a digit.
example : trees "1..=2 3._x 4.𑎀 5.f32 6.e2 .7" = some [
    .leaf ⟨0, 1⟩ (.decimal "1"), .leaf ⟨1, 2⟩ (.punct '.' .joint),
    .leaf ⟨2, 3⟩ (.punct '.' .joint), .leaf ⟨3, 4⟩ (.punct '=' .alone),
    .leaf ⟨4, 5⟩ (.decimal "2"),
    .leaf ⟨6, 7⟩ (.decimal "3"), .leaf ⟨7, 8⟩ (.punct '.' .alone), .leaf ⟨8, 10⟩ (.word "_x"),
    .leaf ⟨11, 12⟩ (.decimal "4"), .leaf ⟨12, 13⟩ (.punct '.' .alone), .leaf ⟨13, 17⟩ (.word "𑎀"),
    .leaf ⟨18, 19⟩ (.decimal "5"), .leaf ⟨19, 20⟩ (.punct '.' .alone), .leaf ⟨20, 23⟩ (.word "f32"),
    .leaf ⟨24, 25⟩ (.decimal "6"), .leaf ⟨25, 26⟩ (.punct '.' .alone), .leaf ⟨26, 28⟩ (.word "e2"),
    .leaf ⟨29, 30⟩ (.punct '.' .alone), .leaf ⟨30, 31⟩ (.decimal "7")] := by cbv

example : significantKinds "01__.2__ 1.0 1e+2 1.0_E-__2__f64 1e_2__ 1e2e3 1. 0" = some [
    .literal (.decimalFloat none), .literal (.decimalFloat none), .literal (.decimalFloat none),
    .literal (.decimalFloat (some "f64")), .literal (.decimalFloat none),
    .literal (.decimalFloat (some "e3")), .literal (.decimalFloat none), .decimal] := by cbv

example : trees "1." = some [.leaf ⟨0, 2⟩ (.literal (.decimalFloat none) "1.")] := by cbv

example : significantKinds "1.0.2 1.0..2 1e2+3" = some [
    .literal (.decimalFloat none), .punct '.', .decimal,
    .literal (.decimalFloat none), .punct '.', .punct '.', .decimal,
    .literal (.decimalFloat none), .punct '+', .decimal] := by cbv

example : significantKinds "1f32 1_f64 1.0f32 1.0u8 1match 1λ́ 1r#tag" = some [
    .literal (.suffixedInteger .decimal "f32"), .literal (.suffixedInteger .decimal "f64"),
    .literal (.decimalFloat (some "f32")), .literal (.decimalFloat (some "u8")),
    .literal (.suffixedInteger .decimal "match"), .literal (.suffixedInteger .decimal "λ́"),
    .literal (.suffixedInteger .decimal "r"), .punct '#', .word false] := by cbv

-- Hexadecimal consumes f and e as digits. Uppercase X can start a decimal suffix.
example : significantKinds "0b__1__u8 0o7custom 0xFz_2 0x1f32 0Xff 0x1p+2 0x1e+2" = some [
    .literal (.suffixedInteger .binary "u8"), .literal (.suffixedInteger .octal "custom"),
    .literal (.suffixedInteger .hexadecimal "z_2"), .literal .hexadecimal,
    .literal (.suffixedInteger .decimal "Xff"), .literal (.suffixedInteger .hexadecimal "p"),
    .punct '+', .decimal, .literal .hexadecimal, .punct '+', .decimal] := by cbv

example : significantKinds "0b1u8.2 0o7._x 0x1.λ" = some [
    .literal (.suffixedInteger .binary "u8"), .punct '.', .decimal,
    .literal .octal, .punct '.', .word false, .literal .hexadecimal, .punct '.', .word false] := by cbv

example : ["1e", "1e+", "1e+_", "1e++2", "1e_+2", "1em", "1.0e", "/*é*/1.2E-__λ́+2"].map
    (issue ∘ lex) =
    [some (.lex, .invalidLexeme, ⟨0, 2⟩), some (.lex, .invalidLexeme, ⟨0, 3⟩),
     some (.lex, .invalidLexeme, ⟨0, 4⟩), some (.lex, .invalidLexeme, ⟨0, 3⟩),
     some (.lex, .invalidLexeme, ⟨0, 3⟩), some (.lex, .invalidLexeme, ⟨0, 3⟩),
     some (.lex, .invalidLexeme, ⟨0, 4⟩), some (.lex, .invalidLexeme, ⟨6, 17⟩)] := by cbv

-- XID_Continue alone does not block the trailing dot or start a suffix.
example : issue (lex "1.́") = some (.lex, .unsupported, ⟨2, 4⟩) := by cbv
example : issue (lex "1_́") = some (.lex, .unsupported, ⟨2, 4⟩) := by cbv

-- The pinned Reference's joiner exclusions also apply within suffixes.
example : [0x200c, 0x200d].map (fun n => issue (lex ("1λ" ++ String.singleton (Char.ofNat n)))) =
    [some (.lex, .unsupported, ⟨3, 6⟩), some (.lex, .unsupported, ⟨3, 6⟩)] := by cbv

example : Frontend.parseExpr "12_3" = .ok (.natLit ⟨0, 4⟩ "12_3") := by cbv

example : ["2u32", "1f32", "1.0", "0x1", "1λ"].map (issue ∘ Frontend.parseExpr) =
    [some (.parse, .expected, ⟨0, 4⟩), some (.parse, .expected, ⟨0, 4⟩),
     some (.parse, .expected, ⟨0, 3⟩), some (.parse, .expected, ⟨0, 3⟩),
     some (.parse, .expected, ⟨0, 3⟩)] := by cbv

end Silmaril.Languages.Rust
