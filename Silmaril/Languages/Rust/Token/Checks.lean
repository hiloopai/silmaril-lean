module

import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Thms
meta import Silmaril.Languages.Rust.Source.Defs
meta import Silmaril.Languages.Rust.Token.Defs
meta import Silmaril.Languages.Rust.Token.Group
meta import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust

/-- error: Unknown constant `Silmaril.Languages.Rust.RawStream.mk` -/
#guard_msgs in
#check RawStream.mk

/-- error: Unknown constant `Silmaril.Languages.Rust.TokenStream.mk` -/
#guard_msgs in
#check TokenStream.mk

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

#guard ["/// é", "//! é", "/** é */", "/*! é */"].all fun source =>
  ((lex source).toOption.map (fun raw => raw.lexemes.map Lexeme.kind) == some [.docComment]) &&
    hasError (grouped source) .group .unsupported

#guard issue (grouped "/// é") = some (.group, .unsupported, ⟨0, 6⟩, none)

#guard ["\"s\"", "'x'", "'\\n'", "b'x'", "b\"b\"", "br#\"b\"#", "c\"c\"", "cr#\"c\"#",
    "r\"r\"", "r##\"r\"##", "0x10", "0b10", "0o10", "2u32", "1.0", "1.", "1e+2", "'r#lt",
    "'a#", "word#tag", "word'life", "word\"s\"", "##", "#\"s\"#", "#!/usr/bin/env rustx",
    String.singleton (Char.ofNat 0xfeff) ++ "fn x() {}", "r#λ", "'λ", "xλ"].all fun source =>
  hasError (lex source) .lex .unsupported

#guard ["r#", "r#_", "r#self", "r#Self", "r#super", "r#crate", "r#0", "'", "`"].all fun source =>
  hasError (lex source) .lex .invalidLexeme

end Silmaril.Languages.Rust
