module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import Silmaril.Languages.Rust.Token.PrivacyChecks
import Silmaril.Languages.Rust.Token.Thms
meta import Silmaril.Languages.Rust.Source.Defs
meta import Silmaril.Languages.Rust.Token.Defs
meta import Silmaril.Languages.Rust.Token.Group
meta import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust

private def grouped (source : String) : Except Diagnostic TokenStream :=
  (lex source).bind group

private def rawView (source : String) : Option (Profile × Nat × List Lexeme) :=
  (lex source).toOption.map fun raw => (raw.profile, raw.eofByte, raw.lexemes)

private def leafView (trees : List TokenTree) : Option (List (Span × Leaf)) :=
  trees.mapM fun
    | .leaf span leaf => some (span, leaf)
    | .group .. => none

private def issue {α : Type} (result : Except Diagnostic α) :
    Option (Phase × ErrorCode × Span × Option Span) :=
  match result with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span, d.relatedSpan)

#guard rawView " \tr#type 12_3 &'a /*é/*🦀*/x*/\r\n//λ\r\n" =
  some (.rust2024V1, 41,
    [⟨⟨0, 2⟩, .whitespace, " \t"⟩, ⟨⟨2, 8⟩, .word true, "r#type"⟩,
     ⟨⟨8, 9⟩, .whitespace, " "⟩, ⟨⟨9, 13⟩, .decimal, "12_3"⟩,
     ⟨⟨13, 14⟩, .whitespace, " "⟩, ⟨⟨14, 15⟩, .punct '&', "&"⟩,
     ⟨⟨15, 17⟩, .lifetime, "'a"⟩, ⟨⟨17, 18⟩, .whitespace, " "⟩,
     ⟨⟨18, 33⟩, .blockComment, "/*é/*🦀*/x*/"⟩, ⟨⟨33, 35⟩, .whitespace, "\r\n"⟩,
     ⟨⟨35, 39⟩, .lineComment, "//λ"⟩, ⟨⟨39, 41⟩, .whitespace, "\r\n"⟩])

#guard rawView ("x" ++ String.singleton (Char.ofNat 0x2028) ++ "y") =
  some (.rust2024V1, 5, [⟨⟨0, 1⟩, .word false, "x"⟩,
    ⟨⟨1, 4⟩, .whitespace, String.singleton (Char.ofNat 0x2028)⟩,
    ⟨⟨4, 5⟩, .word false, "y"⟩])

#guard (rawView "//// ordinary\n/**//***/ /* /*! nested */ */").isSome
#guard (match grouped "//// ordinary\n/**//***/ /* /*! nested */ */" with
  | .ok stream => stream.trees.isEmpty
  | .error _ => false)

#guard (match grouped "{[(&'a),::<T>]}" with
  | .ok stream =>
    match stream.trees with
    | [root@(.group .brace lo hi [.group .bracket left right (.group .paren p q args :: rest)])] =>
      decide (stream.profile = .rust2024V1 ∧ stream.eofByte = 15 ∧ root.span = ⟨0, 15⟩ ∧
      (lo, hi, left, right, p, q) = (⟨0, 1⟩, ⟨14, 15⟩, ⟨1, 2⟩, ⟨13, 14⟩, ⟨2, 3⟩, ⟨6, 7⟩) ∧
      leafView args = some [(⟨3, 4⟩, .punct '&' .alone), (⟨4, 5⟩, .punct '\'' .joint),
        (⟨5, 6⟩, .word "a")] ∧
      leafView rest = some [(⟨7, 8⟩, .punct ',' .joint), (⟨8, 9⟩, .punct ':' .joint),
        (⟨9, 10⟩, .punct ':' .joint), (⟨10, 11⟩, .punct '<' .alone),
        (⟨11, 12⟩, .word "T"), (⟨12, 13⟩, .punct '>' .alone)])
    | _ => false
  | .error _ => false)

#guard ((grouped "<=> =/* π */= + + &x &&'a").toOption.bind (leafView ∘ TokenStream.trees)) =
  some [(⟨0, 1⟩, .punct '<' .joint), (⟨1, 2⟩, .punct '=' .joint),
    (⟨2, 3⟩, .punct '>' .alone), (⟨4, 5⟩, .punct '=' .alone), (⟨13, 14⟩, .punct '=' .alone),
    (⟨15, 16⟩, .punct '+' .alone), (⟨17, 18⟩, .punct '+' .alone), (⟨19, 20⟩, .punct '&' .alone),
    (⟨20, 21⟩, .word "x"), (⟨22, 23⟩, .punct '&' .joint), (⟨23, 24⟩, .punct '&' .alone),
    (⟨24, 25⟩, .punct '\'' .joint), (⟨25, 26⟩, .word "a")]

#guard (match grouped "&()&" with
  | .ok stream =>
    match stream.trees with
    | [.leaf _ (.punct '&' .alone), .group .paren _ _ [], .leaf _ (.punct '&' .alone)] => true
    | _ => false
  | .error _ => false)

#guard ((grouped "r#type 01_2").toOption.bind (leafView ∘ TokenStream.trees)) =
  some [(⟨0, 6⟩, .word "r#type"), (⟨7, 11⟩, .decimal "01_2")]

#guard rawView "" = some (.rust2024V1, 0, [])
#guard (grouped "" |>.toOption.map (·.eofByte)) = some 0
#guard (lex "#! /* trivia */ [attr] 1..=2 0.field '_ 'static").toOption.isSome

#guard issue (grouped "/*é*/{)") = some (.group, .mismatchedClose, ⟨7, 8⟩, some ⟨6, 7⟩)
#guard issue (grouped "({ //é\r\n") = some (.group, .unclosedGroup, ⟨9, 9⟩, some ⟨1, 2⟩)
#guard issue (grouped " ]") = some (.group, .unexpectedClose, ⟨1, 2⟩, none)
#guard issue (lex " /*🦀") = some (.lex, .unterminatedComment, ⟨1, 7⟩, none)
#guard issue (lex "/*é*/ 🦀") = some (.lex, .unsupported, ⟨7, 11⟩, none)

private def hasError {α : Type} (result : Except Diagnostic α) (phase : Phase)
    (code : ErrorCode) : Bool :=
  match result with
  | .ok _ => false
  | .error d => decide (d.phase = phase ∧ d.code = code)

#guard ["'r#lt", "'a#", "word#tag", "word'life", "word\"s\"", "##", "#\"s\"#", "#!/usr/bin/env rustx",
    String.singleton (Char.ofNat 0xfeff) ++ "fn x() {}"].all fun source =>
  hasError (lex source) .lex .unsupported

#guard ["r#", "r#_", "r#self", "r#Self", "r#super", "r#crate", "r#0", "'", "`"].all fun source =>
  hasError (lex source) .lex .invalidLexeme

-- U+0301 is XID_Continue and U+11380 entered XID_Start in Unicode 16.
private def unicodeSource := " \tr#東京9 é /*🦀*/é 𑎀 \r\n"

#guard rawView unicodeSource = some (.rust2024V1, 34,
    [⟨⟨0, 2⟩, .whitespace, " \t"⟩, ⟨⟨2, 11⟩, .word true, "r#東京9"⟩,
     ⟨⟨11, 12⟩, .whitespace, " "⟩, ⟨⟨12, 15⟩, .word false, "é"⟩,
     ⟨⟨15, 16⟩, .whitespace, " "⟩, ⟨⟨16, 24⟩, .blockComment, "/*🦀*/"⟩,
     ⟨⟨24, 26⟩, .word false, "é"⟩, ⟨⟨26, 27⟩, .whitespace, " "⟩,
     ⟨⟨27, 31⟩, .word false, "𑎀"⟩, ⟨⟨31, 34⟩, .whitespace, " \r\n"⟩])

#guard (lex unicodeSource).toOption.any fun raw =>
  (String.join (raw.lexemes.map Lexeme.text)).toUTF8 == unicodeSource.toUTF8

#guard (grouped "_ _́ xλ r#_λ r#selfλ").toOption.bind (leafView ∘ TokenStream.trees) =
  some [(⟨0, 1⟩, .word "_"), (⟨2, 5⟩, .word "_́"), (⟨6, 9⟩, .word "xλ"),
    (⟨10, 15⟩, .word "r#_λ"), (⟨16, 24⟩, .word "r#selfλ")]

-- U+037A is a letter outside XID. U+088F became XID_Start in Unicode 17.
#guard issue (lex "aͺ") = some (.lex, .unsupported, ⟨1, 3⟩, none)
#guard issue (lex (String.singleton (Char.ofNat 0x088f))) =
  some (.lex, .unsupported, ⟨0, 3⟩, none)

#guard [0x200c, 0x200d].all fun n =>
  let joiner := String.singleton (Char.ofNat n)
  issue (lex (joiner ++ "x")) == some (.lex, .unsupported, ⟨0, 3⟩, none) &&
    issue (lex ("é" ++ joiner ++ "x")) == some (.lex, .unsupported, ⟨2, 5⟩, none) &&
    issue (lex ("r#é" ++ joiner ++ "x")) == some (.lex, .unsupported, ⟨4, 7⟩, none)

#guard issue (lex "'λ") = some (.lex, .unsupported, ⟨0, 3⟩, none)
#guard issue (lex "'aλ") = some (.lex, .unsupported, ⟨0, 4⟩, none)
#guard issue (lex "'á") = some (.lex, .unsupported, ⟨0, 4⟩, none)
#guard issue (lex "'r#λ") = some (.lex, .unsupported, ⟨0, 3⟩, none)

private def charSource := "/*é*/('a''b,'_ '_','🦀',b'\\xff')\r\n"

#guard rawView charSource = some (.rust2024V1, 37,
  [⟨⟨0, 6⟩, .blockComment, "/*é*/"⟩, ⟨⟨6, 7⟩, .openDelim .paren, "("⟩,
   ⟨⟨7, 10⟩, .literal .char, "'a'"⟩, ⟨⟨10, 12⟩, .lifetime, "'b"⟩,
   ⟨⟨12, 13⟩, .punct ',', ","⟩, ⟨⟨13, 15⟩, .lifetime, "'_"⟩,
   ⟨⟨15, 16⟩, .whitespace, " "⟩, ⟨⟨16, 19⟩, .literal .char, "'_'"⟩,
   ⟨⟨19, 20⟩, .punct ',', ","⟩, ⟨⟨20, 26⟩, .literal .char, "'🦀'"⟩,
   ⟨⟨26, 27⟩, .punct ',', ","⟩, ⟨⟨27, 34⟩, .literal .byteChar, "b'\\xff'"⟩,
   ⟨⟨34, 35⟩, .closeDelim .paren, ")"⟩, ⟨⟨35, 37⟩, .whitespace, "\r\n"⟩])

#guard (match (grouped charSource).toOption.map TokenStream.trees with
  | some [.group .paren start stop leaves] =>
    decide ((start, stop) = (⟨6, 7⟩, ⟨34, 35⟩)) && leafView leaves == some
      [(⟨7, 10⟩, .literal .char "'a'"),
       (⟨10, 11⟩, .punct '\'' .joint), (⟨11, 12⟩, .word "b"),
       (⟨12, 13⟩, .punct ',' .alone),
       (⟨13, 14⟩, .punct '\'' .joint), (⟨14, 15⟩, .word "_"),
       (⟨16, 19⟩, .literal .char "'_'"), (⟨19, 20⟩, .punct ',' .alone),
       (⟨20, 26⟩, .literal .char "'🦀'"), (⟨26, 27⟩, .punct ',' .alone),
       (⟨27, 34⟩, .literal .byteChar "b'\\xff'")]
  | _ => false)

#guard (lex charSource).toOption.any fun raw =>
  (String.join (raw.lexemes.map Lexeme.text)).toUTF8 == charSource.toUTF8

-- These boundaries were checked against Rust 1.85.0, Edition 2024.
#guard ["'a", "'_", "'static", "'name_0"].all fun source =>
  rawView source == some (.rust2024V1, source.utf8ByteSize,
    [⟨⟨0, source.utf8ByteSize⟩, .lifetime, source⟩])

#guard ["'a'", "'_'", "'0'", "'/'", "'" ++ String.singleton (Char.ofNat 0x301) ++ "'",
    "'é'", "'🦀'", "'\\u{0}'", "'\\u{1_0F_FFF__}'", "'\\x7f'"].all fun source =>
  rawView source == some (.rust2024V1, source.utf8ByteSize,
    [⟨⟨0, source.utf8ByteSize⟩, .literal .char, source⟩])

#guard ["x00", "'", "\\", "\"", "n", "r", "t", "0"].all fun tail =>
  let source := "'\\" ++ tail ++ "'"
  rawView source == some (.rust2024V1, source.utf8ByteSize,
    [⟨⟨0, source.utf8ByteSize⟩, .literal .char, source⟩]) &&
  rawView ("b" ++ source) == some (.rust2024V1, source.utf8ByteSize + 1,
    [⟨⟨0, source.utf8ByteSize + 1⟩, .literal .byteChar, "b" ++ source⟩])

#guard ["b'a'", "b'/'", "b'\"'", "b'\\x80'", "b'\\xFF'"].all fun source =>
  rawView source == some (.rust2024V1, source.utf8ByteSize,
    [⟨⟨0, source.utf8ByteSize⟩, .literal .byteChar, source⟩])

#guard rawView "'a''b'0" = some (.rust2024V1, 7,
  [⟨⟨0, 3⟩, .literal .char, "'a'"⟩, ⟨⟨3, 6⟩, .literal .char, "'b'"⟩,
   ⟨⟨6, 7⟩, .decimal, "0"⟩])

#guard ["''", "'''", "'ab'", "'éλ'", "'é'", "'\\q'", "'\\x7'", "'\\xg0'", "'\\x80'",
    "'\\xFF'", "'\\u{}'", "'\\u{_1}'", "'\\u{0000001}'", "'\\u{d800}'", "'\\u{110000}'",
    "'\\u{1'", "'\n'", "'\r'", "'\r\n'", "'\t'", "'\\\n'", "'\\\r\n'", "b''", "b'ab'",
    "b'é'", "b'🦀'", "b'\\x100'", "b'\\u{41}'", "b'\n'", "b'\r'", "b'\r\n'", "b'\t'"].all
  fun source => issue (lex source) == some (.lex, .invalidLexeme, ⟨0, source.utf8ByteSize⟩, none)

#guard [("'", 1), ("'\\", 2), ("'\\n", 3), ("'🦀", 5), ("b'", 2), ("b'a", 3),
    ("b'a//rest", 3), ("b'a\nrest", 3)].all fun (source, stop) =>
  issue (lex source) == some (.lex, .invalidLexeme, ⟨0, stop⟩, none)

-- Rust macro token input accepts identifier suffixes except bare `_`.
-- The source profile rejects all suffixes.
#guard [("'a'custom", 9), ("'a'b'c'", 4), ("'é'λ_2", 8), ("'_'_", 4),
    ("b'a'u8", 6), ("b'\\x80'λ9", 10)].all fun (source, stop) =>
  issue (lex source) == some (.lex, .unsupported, ⟨0, stop⟩, none)

#guard issue (lex "/*é*/b'🦀'") = some (.lex, .invalidLexeme, ⟨6, 13⟩, none)

private def escapedString := "\"\\'\\\"\\\\\\n\\r\\t\\0\\x7f\\u{1_F980_}\""
private def multilineString := "\"a\r\nb\\\r\n\tc\""

example : rawView (escapedString ++ " " ++ multilineString) =
    some (.rust2024V1, 43,
      [⟨⟨0, 31⟩, .literal .string, escapedString⟩, ⟨⟨31, 32⟩, .whitespace, " "⟩,
       ⟨⟨32, 43⟩, .literal .string, multilineString⟩]) := by cbv

example : (grouped "=\"é\\\"\\\\🦀\"/* gap */01_2 \"\"").toOption.map TokenStream.trees =
    some [.leaf ⟨0, 1⟩ (.punct '=' .alone), .leaf ⟨1, 13⟩ (.literal .string "\"é\\\"\\\\🦀\""),
      .leaf ⟨22, 26⟩ (.decimal "01_2"), .leaf ⟨27, 29⟩ (.literal .string "\"\"")] := by cbv

private def rawControls := "r\"\\q\x00\x1b\t\n\""
private def rawMultiline := "r##\"é\"#🦀\r\n\"##"

example : rawView ("r#type " ++ rawControls ++ " " ++ rawMultiline ++ "# 01_2") =
    some (.rust2024V1, 40,
      [⟨⟨0, 6⟩, .word true, "r#type"⟩, ⟨⟨6, 7⟩, .whitespace, " "⟩,
       ⟨⟨7, 16⟩, .literal .rawString, rawControls⟩, ⟨⟨16, 17⟩, .whitespace, " "⟩,
       ⟨⟨17, 34⟩, .literal .rawString, rawMultiline⟩, ⟨⟨34, 35⟩, .punct '#', "#"⟩,
       ⟨⟨35, 36⟩, .whitespace, " "⟩, ⟨⟨36, 40⟩, .decimal, "01_2"⟩]) := by cbv

example : rawView "r\"\\\"+r\"y\"" = some (.rust2024V1, 9,
    [⟨⟨0, 4⟩, .literal .rawString, "r\"\\\""⟩, ⟨⟨4, 5⟩, .punct '+', "+"⟩,
     ⟨⟨5, 9⟩, .literal .rawString, "r\"y\""⟩]) := by cbv

example : (grouped "(r#\"[}/*///\"🦀\"#)").toOption.map TokenStream.trees =
    some [.group .paren ⟨0, 1⟩ ⟨18, 19⟩
      [.leaf ⟨1, 18⟩ (.literal .rawString "r#\"[}/*///\"🦀\"#")]] := by cbv

private def hashes (n : Nat) : String := String.ofList (List.replicate n '#')
private def rawAtLimit := "r" ++ hashes 255 ++ "\"x\"" ++ hashes 255

set_option maxRecDepth 4096 in
example : rawView rawAtLimit = some (.rust2024V1, 514,
    [⟨⟨0, 514⟩, .literal .rawString, rawAtLimit⟩]) := by cbv

set_option maxRecDepth 4096 in
example : issue (lex ("r" ++ hashes 256 ++ "\"x\"" ++ hashes 256)) =
    some (.lex, .invalidLexeme, ⟨0, 258⟩, none) := by cbv

example : issue (lex "r##tag") = some (.lex, .invalidLexeme, ⟨0, 3⟩, none) := by cbv
example : issue (lex "r\"é") = some (.lex, .invalidLexeme, ⟨0, 4⟩, none) := by cbv
example : issue (lex " r##\"🦀\"#") = some (.lex, .invalidLexeme, ⟨1, 11⟩, none) := by cbv
example : issue (lex "/*é*/r#\"é\rX\"#") = some (.lex, .invalidLexeme, ⟨6, 12⟩, none) := by cbv
example : issue (lex "r#\"x\"###") = some (.lex, .unsupported, ⟨6, 8⟩, none) := by cbv

private def unicodeSpace := String.singleton (Char.ofNat 0x2028)

example : rawView ("/*é🦀*/" ++ unicodeSpace ++ "0b__1_0_ 0o__7_0_ 0x_Af__09_") =
    some (.rust2024V1, 41,
      [⟨⟨0, 10⟩, .blockComment, "/*é🦀*/"⟩, ⟨⟨10, 13⟩, .whitespace, unicodeSpace⟩,
       ⟨⟨13, 21⟩, .literal .binary, "0b__1_0_"⟩, ⟨⟨21, 22⟩, .whitespace, " "⟩,
       ⟨⟨22, 30⟩, .literal .octal, "0o__7_0_"⟩, ⟨⟨30, 31⟩, .whitespace, " "⟩,
       ⟨⟨31, 41⟩, .literal .hexadecimal, "0x_Af__09_"⟩]) := by cbv

example : (grouped "(/*é*/0xDe_ad_)").toOption.map TokenStream.trees =
    some [.group .paren ⟨0, 1⟩ ⟨15, 16⟩
      [.leaf ⟨7, 15⟩ (.literal .hexadecimal "0xDe_ad_")]] := by cbv

example : (lex "0b1..=0o7 0x1e2.field").toOption.map (fun raw => raw.lexemes.map Lexeme.kind) =
    some [.literal .binary, .punct '.', .punct '.', .punct '=', .literal .octal, .whitespace,
      .literal .hexadecimal, .punct '.', .word false] := by cbv

example : issue (lex "0b") = some (.lex, .invalidLexeme, ⟨0, 2⟩, none) := by cbv
example : issue (lex "0o___") = some (.lex, .invalidLexeme, ⟨0, 5⟩, none) := by cbv
example : issue (lex "0x___") = some (.lex, .invalidLexeme, ⟨0, 5⟩, none) := by cbv
example : issue (lex "0x__g") = some (.lex, .invalidLexeme, ⟨0, 4⟩, none) := by cbv
example : issue (lex "0b2") = some (.lex, .invalidLexeme, ⟨0, 3⟩, none) := by cbv
example : issue (lex "/*é*/0b10_2") = some (.lex, .invalidLexeme, ⟨6, 12⟩, none) := by cbv
example : issue (lex "0o78") = some (.lex, .invalidLexeme, ⟨0, 4⟩, none) := by cbv
example : issue (lex "0x10.2") = some (.lex, .unsupported, ⟨0, 5⟩, none) := by cbv
example : issue (lex "0b1.") = some (.lex, .unsupported, ⟨0, 4⟩, none) := by cbv
example : issue (lex "0o7e+2") = some (.lex, .unsupported, ⟨0, 4⟩, none) := by cbv

private def docSource :=
  "//! crate \"\\é\r\n{+/** outer /* /*! nested */ */ 🦀 */=" ++
  "/*!inner\r\n\t\"\\*/=/// last\n++} //// x\n/**//***/"

example : (grouped docSource).toOption.map (fun stream => (stream.eofByte, stream.trees)) =
    some (101,
      [.leaf ⟨0, 14⟩ (.punct '#' .alone), .leaf ⟨0, 14⟩ (.punct '!' .alone),
       .group .bracket ⟨0, 14⟩ ⟨0, 14⟩
         [.leaf ⟨0, 14⟩ (.word "doc"), .leaf ⟨0, 14⟩ (.punct '=' .alone),
          .leaf ⟨0, 14⟩ (.literal .string "\" crate \\\"\\\\é\"")],
       .group .brace ⟨16, 17⟩ ⟨83, 84⟩
         [.leaf ⟨17, 18⟩ (.punct '+' .alone),
          .leaf ⟨18, 55⟩ (.punct '#' .alone),
          .group .bracket ⟨18, 55⟩ ⟨18, 55⟩
            [.leaf ⟨18, 55⟩ (.word "doc"), .leaf ⟨18, 55⟩ (.punct '=' .alone),
             .leaf ⟨18, 55⟩ (.literal .string "\" outer /* /*! nested */ */ 🦀 \"")],
          .leaf ⟨55, 56⟩ (.punct '=' .alone),
          .leaf ⟨56, 71⟩ (.punct '#' .alone), .leaf ⟨56, 71⟩ (.punct '!' .alone),
          .group .bracket ⟨56, 71⟩ ⟨56, 71⟩
            [.leaf ⟨56, 71⟩ (.word "doc"), .leaf ⟨56, 71⟩ (.punct '=' .alone),
             .leaf ⟨56, 71⟩ (.literal .string "\"inner\\n\\t\\\"\\\\\"")],
          .leaf ⟨71, 72⟩ (.punct '=' .alone),
          .leaf ⟨72, 80⟩ (.punct '#' .alone),
          .group .bracket ⟨72, 80⟩ ⟨72, 80⟩
            [.leaf ⟨72, 80⟩ (.word "doc"), .leaf ⟨72, 80⟩ (.punct '=' .alone),
             .leaf ⟨72, 80⟩ (.literal .string "\" last\"")],
          .leaf ⟨81, 82⟩ (.punct '+' .joint), .leaf ⟨82, 83⟩ (.punct '+' .alone)]]) := by cbv

example : (lex "///\n//!\n/*!*//**//***//*** x *///!! x\n/*!! x */").toOption.map
    (fun raw => raw.lexemes.map Lexeme.kind) =
    some [.docComment, .whitespace, .docComment, .whitespace, .docComment, .blockComment,
      .blockComment, .blockComment, .docComment, .whitespace, .docComment] := by cbv

example : (grouped "///\n/*!*/").toOption.map TokenStream.trees =
    some [.leaf ⟨0, 3⟩ (.punct '#' .alone), .group .bracket ⟨0, 3⟩ ⟨0, 3⟩
        [.leaf ⟨0, 3⟩ (.word "doc"), .leaf ⟨0, 3⟩ (.punct '=' .alone),
         .leaf ⟨0, 3⟩ (.literal .string "\"\"")],
      .leaf ⟨4, 9⟩ (.punct '#' .alone), .leaf ⟨4, 9⟩ (.punct '!' .alone),
      .group .bracket ⟨4, 9⟩ ⟨4, 9⟩
        [.leaf ⟨4, 9⟩ (.word "doc"), .leaf ⟨4, 9⟩ (.punct '=' .alone),
         .leaf ⟨4, 9⟩ (.literal .string "\"\"")]] := by cbv

example : issue (lex "/*é*/\"é\\q\"") = some (.lex, .invalidLexeme, ⟨6, 11⟩, none) := by cbv
example : issue (lex "\"🦀\\") = some (.lex, .invalidLexeme, ⟨0, 6⟩, none) := by cbv
example : issue (lex " /// é\rx") = some (.lex, .invalidLexeme, ⟨1, 9⟩, none) := by cbv
example : issue (lex "/*!é\r */") = some (.lex, .invalidLexeme, ⟨0, 9⟩, none) := by cbv
example : issue (lex "/** /*🦀*/") = some (.lex, .unterminatedComment, ⟨0, 12⟩, none) := by cbv

example : ["\"", "\"\\\"", "\"a\rb\"", "\"a\\\n\rb\"", "\"\\x0\"", "\"\\x0g\"", "\"\\x80\"",
    "\"\\u41\"", "\"\\u{}\"", "\"\\u{_41}\"", "\"\\u{0000041}\"", "\"\\u{D800}\"",
    "\"\\u{110000}\"", "\"\\u{41\""].all (fun source => hasError (lex source) .lex .invalidLexeme)
    = true := by cbv

end Silmaril.Languages.Rust
