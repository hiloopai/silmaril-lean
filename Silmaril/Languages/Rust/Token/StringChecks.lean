module

import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

meta import Silmaril.Languages.Rust.Token.Defs
meta import Silmaril.Languages.Rust.Token.Group
meta import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust

private def issue (source : String) : Option (Phase × ErrorCode × Span) :=
  match lex source with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

private def byteSpelling := "b\"\x00\x7f\\0\\x00\\x80\\xff\\\r\n\t!\""
private def rawByteSpelling := "br##\"[}/*\"#\\u{0}\\q\x00\r\n\"##"
private def cSpelling := "c\"é🦀\\x01\\x10\\xFF\\u{1_F980_}\\'\\\"\\\\\\n\\r\\t\\\r\n\""
private def rawCSpelling := "cr#\"🦀\\0\\x00\\u{0}\r\n\"#"

private def source :=
  "/*é*/[" ++ byteSpelling ++ "," ++ rawByteSpelling ++ "," ++ cSpelling ++ "," ++ rawCSpelling ++ "]"

example : (lex source).toOption.map (fun raw => (raw.profile, raw.eofByte, raw.lexemes)) =
    some (.rust2024V1, 129,
      [⟨⟨0, 6⟩, .blockComment, "/*é*/"⟩, ⟨⟨6, 7⟩, .openDelim .bracket, "["⟩,
       ⟨⟨7, 31⟩, .literal .byteString, byteSpelling⟩, ⟨⟨31, 32⟩, .punct ',', ","⟩,
       ⟨⟨32, 56⟩, .literal .rawByteString, rawByteSpelling⟩, ⟨⟨56, 57⟩, .punct ',', ","⟩,
       ⟨⟨57, 104⟩, .literal .cString, cSpelling⟩, ⟨⟨104, 105⟩, .punct ',', ","⟩,
       ⟨⟨105, 128⟩, .literal .rawCString, rawCSpelling⟩, ⟨⟨128, 129⟩, .closeDelim .bracket, "]"⟩]) := by cbv

#guard (lex source).toOption.any fun raw => String.join (raw.lexemes.map Lexeme.text) == source

example : ((lex source).bind group).toOption.map TokenStream.trees =
    some [.group .bracket ⟨6, 7⟩ ⟨128, 129⟩
      [.leaf ⟨7, 31⟩ (.literal .byteString byteSpelling), .leaf ⟨31, 32⟩ (.punct ',' .alone),
       .leaf ⟨32, 56⟩ (.literal .rawByteString rawByteSpelling), .leaf ⟨56, 57⟩ (.punct ',' .alone),
       .leaf ⟨57, 104⟩ (.literal .cString cSpelling), .leaf ⟨104, 105⟩ (.punct ',' .alone),
       .leaf ⟨105, 128⟩ (.literal .rawCString rawCSpelling)]] := by cbv

-- Suffixes are part of the spelling and span of a single leaf for each form.
#guard (do
  let source := "(\"s\"é r#\"é\"#suffix_1 b\"b\"λ br\"b\"gen c\"c\"_x cr#\"c\"#東京9)"
  let stream ← ((lex source).bind group).toOption
  let [.group .paren openSpan closeSpan children] := stream.trees | none
  let leaves ← children.mapM fun
    | .leaf span leaf => some (span, leaf)
    | .group .. => none
  pure (openSpan, closeSpan, leaves)) ==
    some (⟨0, 1⟩, ⟨61, 62⟩,
      [(⟨1, 7⟩, .literal .string "\"s\"é"),
       (⟨8, 23⟩, .literal .rawString "r#\"é\"#suffix_1"),
       (⟨24, 30⟩, .literal .byteString "b\"b\"λ"),
       (⟨31, 39⟩, .literal .rawByteString "br\"b\"gen"),
       (⟨40, 46⟩, .literal .cString "c\"c\"_x"),
       (⟨47, 61⟩, .literal .rawCString "cr#\"c\"#東京9")])

#guard (lex "r\"x\"λ \"s\"suffix").toOption.map RawStream.lexemes ==
    some [⟨⟨0, 6⟩, .literal .rawString, "r\"x\"λ"⟩, ⟨⟨6, 7⟩, .whitespace, " "⟩,
      ⟨⟨7, 16⟩, .literal .string, "\"s\"suffix"⟩]

example : ((lex "\"s\"r#tag b\"b\"7 cr\"c\" _").bind group).toOption.map TokenStream.trees =
    some [.leaf ⟨0, 4⟩ (.literal .string "\"s\"r"), .leaf ⟨4, 5⟩ (.punct '#' .alone),
      .leaf ⟨5, 8⟩ (.word "tag"), .leaf ⟨9, 13⟩ (.literal .byteString "b\"b\""),
      .leaf ⟨13, 14⟩ (.decimal "7"), .leaf ⟨15, 20⟩ (.literal .rawCString "cr\"c\""),
      .leaf ⟨21, 22⟩ (.word "_")] := by cbv

example : issue "\"x\"_" = some (.lex, .invalidLexeme, ⟨0, 4⟩) := by cbv
#guard issue "br\"x\"́" == some (.lex, .unsupported, ⟨5, 7⟩)

-- U+200C and U+200D are excluded even after a valid suffix start.
#guard [0x200c, 0x200d].all fun n =>
  issue ("cr\"x\"a" ++ String.singleton (Char.ofNat n) ++ "x") ==
    some (.lex, .unsupported, ⟨6, 9⟩)

example : ((lex "r#name br cr br#\"x\"## cr#\"é\"##").bind group).toOption.map TokenStream.trees =
    some [.leaf ⟨0, 6⟩ (.word "r#name"), .leaf ⟨7, 9⟩ (.word "br"), .leaf ⟨10, 12⟩ (.word "cr"),
      .leaf ⟨13, 20⟩ (.literal .rawByteString "br#\"x\"#"), .leaf ⟨20, 21⟩ (.punct '#' .alone),
      .leaf ⟨22, 30⟩ (.literal .rawCString "cr#\"é\"#"), .leaf ⟨30, 31⟩ (.punct '#' .alone)] := by cbv

private def rawWithHashes (opener : String) (n : Nat) : String :=
  let hashes := String.ofList (List.replicate n '#')
  opener ++ hashes ++ "\"x\"" ++ hashes

set_option maxRecDepth 4096 in
example : [("br", LiteralKind.rawByteString), ("cr", .rawCString)].all (fun (opener, kind) =>
    let spelling := rawWithHashes opener 255
    (lex spelling).toOption.map (fun raw => (raw.eofByte, raw.lexemes)) ==
      some (515, [⟨⟨0, 515⟩, RawKind.literal kind, spelling⟩]) &&
    issue (rawWithHashes opener 256) == some (.lex, .invalidLexeme, ⟨0, 259⟩)) = true := by cbv

example : ["br", "cr"].all (fun opener =>
    issue (opener ++ "#name") == some (.lex, .invalidLexeme, ⟨0, 3⟩) &&
    issue (opener ++ "#") == some (.lex, .invalidLexeme, ⟨0, 3⟩) &&
    issue (opener ++ "#\"") == some (.lex, .invalidLexeme, ⟨0, 4⟩) &&
    issue (opener ++ "##\"x\"#") == some (.lex, .invalidLexeme, ⟨0, 8⟩) &&
    issue (opener ++ "#\"x\"###") == some (.lex, .unsupported, ⟨7, 9⟩)) = true := by cbv

example : issue "/*é*/br#\"🦀\"#" = some (.lex, .invalidLexeme, ⟨6, 14⟩) := by cbv
example : issue "b\"é\"" = some (.lex, .invalidLexeme, ⟨0, 4⟩) := by cbv
example : issue "c\"é\x00\"" = some (.lex, .invalidLexeme, ⟨0, 5⟩) := by cbv
example : issue "cr#\"é\x00\"#" = some (.lex, .invalidLexeme, ⟨0, 7⟩) := by cbv
example : issue "c\"\\u{00_00__}\"" = some (.lex, .invalidLexeme, ⟨0, 13⟩) := by cbv
example : issue "c\"é\\" = some (.lex, .invalidLexeme, ⟨0, 5⟩) := by cbv

example : ["b\"", "b\"\\q\"", "b\"\\xg0\"", "b\"\\x0g\"", "b\"\\x0\"", "b\"\\u{41}\"",
    "c\"\\0\"", "c\"\\x00\"", "c\"\\u{0}\"", "c\"\\u{D800}\"", "c\"\\u{110000}\"",
    "c\"\\u{0000001}\"", "c\"\\u{_41}\"", "c\"\\u{}\"", "c\"\\u{1", "c\"\\xF",
    "b\"a\rb\"", "br\"a\rb\"", "c\"a\\\n\rb\"", "cr\"a\rb\""].all
    (fun source => (issue source).any fun (phase, code, _) => phase == .lex && code == .invalidLexeme) =
    true := by cbv

end Silmaril.Languages.Rust
