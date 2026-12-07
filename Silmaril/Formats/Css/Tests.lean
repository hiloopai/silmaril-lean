module

import Silmaril.Formats.Css.Thms
meta import Silmaril.Formats.Css.Defs

/-! Executable checks for CSS Syntax Level 3: tokens (§4), the parser (§5),
byte decoding (§3.2, §3.3), diagnostics and the byte adapters. -/

open Silmaril.Formats.Css

private meta def b (s : String) : Bytes := s.toUTF8.toList

private meta def toks (s : String) (unicodeRanges := false) : List Token :=
  (Tokenizer.tokenize s.toList unicodeRanges).tokens.map (·.token)

private meta def diags (s : String) : List DiagnosticKind :=
  match parseStylesheetWithDiagnostics (b s) with
  | .ok r => r.diagnostics.map (·.kind)
  | .error _ => [.fuelExhausted]

/-- Token spans are nonempty, ordered, and within the input. -/
private meta def wellLocated (s : String) : Bool :=
  let ts := (Tokenizer.tokenize s.toList).tokens
  let rec go : Nat → List Located → Bool
    | _, [] => true
    | pos, t :: rest => pos ≤ t.span.start && t.span.start < t.span.stop && go t.span.stop rest
  go 0 ts && ts.all (·.span.stop ≤ s.length)

private meta def int (n : Nat) : Numeric := ⟨none, n, 0⟩
private meta def ident (s : String) : ComponentValue := .preserved (.ident s)
private meta def ws : ComponentValue := .preserved .whitespace
private meta def decl (n : String) (v : List ComponentValue) (imp := false) : Declaration :=
  ⟨n, v, imp, none⟩

/-! ## Tokens (§4) -/

#guard toks "" = []
#guard toks "a-b _c --d \\66oo" =
  [.ident "a-b", .whitespace, .ident "_c", .whitespace, .ident "--d", .whitespace, .ident "foo"]
#guard toks "é·x" = [.ident "é·x"]
#guard toks "f(" = [.function "f"]
#guard toks "@media @-x @1" = [.atKeyword "media", .whitespace, .atKeyword "-x", .whitespace,
  .delim '@', .number (int 1) .integer]
#guard toks "#a1 #1a #-" =
  [.hash "a1" .id, .whitespace, .hash "1a" .unrestricted, .whitespace, .hash "-" .unrestricted]
#guard toks "# x" = [.delim '#', .whitespace, .ident "x"]
#guard toks "\"a\\\"b\" 'c\\\nd'" = [.string "a\"b", .whitespace, .string "cd"]
-- Numbers keep their exact decimal value, sign and type flag.
#guard toks "12 +3 -4.5 .5e2 1E-3 7e 8%" =
  [.number (int 12) .integer, .whitespace, .number ⟨some .plus, 3, 0⟩ .integer, .whitespace,
   .number ⟨some .minus, 45, -1⟩ .number, .whitespace, .number ⟨none, 5, 1⟩ .number, .whitespace,
   .number ⟨none, 1, -3⟩ .number, .whitespace, .dimension (int 7) .integer "e", .whitespace,
   .percentage (int 8)]
#guard toks "-0 +0" = [.number ⟨some .minus, 0, 0⟩ .integer, .whitespace, .number ⟨some .plus, 0, 0⟩ .integer]
#guard toks "10px 1.5em -2\\78" =
  [.dimension (int 10) .integer "px", .whitespace, .dimension ⟨none, 15, -1⟩ .number "em",
   .whitespace, .dimension ⟨some .minus, 2, 0⟩ .integer "x"]
#guard toks "1.x +.5 -.x" =
  [.number (int 1) .integer, .delim '.', .ident "x", .whitespace, .number ⟨some .plus, 5, -1⟩ .number,
   .whitespace, .delim '-', .delim '.', .ident "x"]
-- url( with an unquoted value is a url token; with a quoted value, a function.
#guard toks "url(a.png) URL(  b  ) url( \"c\" ) url(" =
  [.url "a.png", .whitespace, .url "b", .whitespace, .function "url", .whitespace, .string "c",
   .whitespace, .closeParen, .whitespace, .url ""]
#guard toks "url(a b) url(a\"b) url(a\\)b) x" =
  [.badUrl, .whitespace, .badUrl, .whitespace, .url "a)b", .whitespace, .ident "x"]
#guard toks "<!-- --> <! -->" =
  [.cdo, .whitespace, .cdc, .whitespace, .delim '<', .delim '!', .whitespace, .cdc]
#guard toks ":;,[](){}" =
  [.colon, .semicolon, .comma, .openBracket, .closeBracket, .openParen, .closeParen,
   .openBrace, .closeBrace]
#guard toks "a/**/b /* x */ c /*" = [.ident "a", .ident "b", .whitespace, .whitespace, .ident "c", .whitespace]
#guard toks "\\\n" = [.delim '\\', .whitespace]
-- Escapes: code point zero, surrogates and values above U+10FFFF become U+FFFD.
#guard toks "\\0 \\D800 \\110000 \\41x" = [.ident "���Ax"]
#guard toks "'ab\ncd'" = [.badString, .whitespace, .ident "cd", .string ""]
-- Unicode ranges are produced only when allowed (§5.5.11).
#guard toks "U+00-7F" =
  [.ident "U", .number ⟨some .plus, 0, 0⟩ .integer, .dimension ⟨some .minus, 7, 0⟩ .integer "F"]
#guard toks "U+00-7F u+4?? U+1F600 U+?" true =
  [.unicodeRange 0 0x7F, .whitespace, .unicodeRange 0x400 0x4FF, .whitespace,
   .unicodeRange 0x1F600 0x1F600, .whitespace, .unicodeRange 0 0xF]

#guard wellLocated "a{b:c} /* x */ url(d e) 'f\ng' #h 1.5e3px"

/-! ## Parsing (§5) -/

#guard parse? (b "") == some ⟨[]⟩
#guard parse? (b "<!-- a{} -->") == some ⟨[.qualified [ident "a"] [] []]⟩
#guard parse? (b "a { color : red !important; margin:0 }") == some ⟨[
  .qualified [ident "a", ws]
    [decl "color" [ident "red"] true, decl "margin" [.preserved (.number (int 0) .integer)]] []]⟩
-- Nested rules, and declarations after them as a nested declarations rule (§5.5.3).
#guard parse? (b "a { x: y; &:hover { z: w } v: u }") == some ⟨[
  .qualified [ident "a", ws] [decl "x" [ident "y"]]
    [.qualified [.preserved (.delim '&'), .preserved .colon, ident "hover", ws] [decl "z" [ident "w"]] [],
     .nestedDeclarations [decl "v" [ident "u"]]]]⟩
-- Statement and block at-rules; at-rule blocks keep the raw mix of items.
#guard parse? (b "@import \"x.css\"; @media screen { p { m: 0 } } @page { size: a4; @top-left {} }") == some ⟨[
  .atRule "import" [ws, .preserved (.string "x.css")] none,
  .atRule "media" [ws, ident "screen", ws]
    (some [.rule (.qualified [ident "p", ws] [decl "m" [.preserved (.number (int 0) .integer)]] [])]),
  .atRule "page" [ws]
    (some [.declarations [decl "size" [ident "a4"]], .rule (.atRule "top-left" [ws] (some []))])]⟩
-- A `}` at the top level is part of a qualified rule's prelude (a parse error).
#guard parse? (b "} a { }") == some ⟨[.qualified [.preserved .closeBrace, ws, ident "a", ws] [] []]⟩
#guard diags "} a { }" = [.closeBraceInQualifiedRule]
-- A qualified rule cut off by EOF is dropped.
#guard parse? (b "a { } b") == some ⟨[.qualified [ident "a", ws] [] []]⟩
#guard diags "a { } b" = [.eofInQualifiedRule]
-- Unclosed blocks end at EOF without a parse error.
#guard parse? (b "a { b: c") == some ⟨[.qualified [ident "a", ws] [decl "b" [ident "c"]] []]⟩
-- Invalid declarations are dropped up to the next `;`; the rule reparse stops at
-- that `;` with nothing (not an invalid rule), so the declarations stay together.
#guard parse? (b "a { 1: x; b: c; d e; f: g }") == some ⟨[
  .qualified [ident "a", ws] [decl "b" [ident "c"], decl "f" [ident "g"]] []]⟩
-- A `{}`-block may be the whole value of a property, but not part of it.
#guard parse? (b "a { b: {c}; d: e {f} }") == some ⟨[
  .qualified [ident "a", ws] [decl "b" [.block .brace [ident "c"]]]
    [.qualified [ident "d", .preserved .colon, ws, ident "e", ws] [] []]]⟩
-- Custom properties keep their original text and may contain blocks.
#guard parse? (b "a { --x: {a} b !important; --y:; }") == some ⟨[
  .qualified [ident "a", ws]
    [⟨"--x", [.block .brace [ident "a"], ws, ident "b"], true, some "{a} b"⟩, ⟨"--y", [], false, some ""⟩] []]⟩
-- Something that looks like a custom property is never a rule (§5.5.3).
#guard parse? (b "--x:hover { a: b } c {}") == some ⟨[.qualified [ident "c", ws] [] []]⟩
#guard parse? (b "a { --x:hover { a: b } c {} }") == some ⟨[
  .qualified [ident "a", ws] [⟨"--x", [ident "hover", ws, .block .brace [ws, ident "a", .preserved .colon, ws,
    ident "b", ws], ws, ident "c", ws, .block .brace []], false, some "hover { a: b } c {}"⟩] []]⟩
-- `!important` matching is ASCII case-insensitive and tolerates whitespace.
#guard parseDeclaration? (b "color: red ! IMPORTANT ") == some (decl "color" [ident "red"] true)
#guard parseDeclaration? (b "color: red !importantx") ==
  some (decl "color" [ident "red", ws, .preserved (.delim '!'), ident "importantx"])
-- unicode-range values are re-tokenized with unicode ranges allowed (§5.5.11).
#guard parseDeclaration? (b "unicode-range: U+0-7F,U+4??") ==
  some (decl "unicode-range" [.preserved (.unicodeRange 0 0x7F), .preserved .comma,
    .preserved (.unicodeRange 0x400 0x4FF)])
-- Functions and simple blocks nest; EOF closes them.
#guard parseComponentValue? (b " f(a [b (c)]) ") == some (.function "f" [ident "a", ws,
  .block .bracket [ident "b", ws, .block .paren [ident "c"]]])
#guard parseComponentValue? (b "(a") == some (.block .paren [ident "a"])

/-! ## Entry points that can fail (§5.4) -/

#guard parseRule? (b " a {} ") == some (.qualified [ident "a", ws] [] [])
#guard parseRule? (b "@x;") == some (.atRule "x" [] none)
#guard parseRule? (b "") == none
#guard parseRule? (b "a {} b {}") == none
#guard parseRule? (b "a") == none
#guard parseDeclaration? (b "a b") == none
#guard parseDeclaration? (b "1: x") == none
#guard parseDeclaration? (b "a: b {c}") == none
#guard parseComponentValue? (b "  ") == none
#guard parseComponentValue? (b "a b") == none
#guard parseCommaSeparatedListOfComponentValues? (b "a b, c,d") ==
  some [[ident "a", ws, ident "b"], [ws, ident "c"], [ident "d"]]
#guard parseCommaSeparatedListOfComponentValues? (b "") == some []
#guard parseListOfComponentValues? (b "a } b") == some [ident "a", ws, .preserved .closeBrace, ws, ident "b"]
#guard parseBlockContents? (b "color: red; a {}") ==
  some [.declarations [decl "color" [ident "red"]], .rule (.qualified [ident "a", ws] [] [])]

/-! ## Context validity -/

/-- Accept only `color` declarations and drop every at-rule. -/
private meta def onlyColor : Validity :=
  ⟨fun _ _ => false, fun _ _ => true, fun _ d => d.name == "color"⟩

#guard (Parser.parseStylesheet "a { color: red; width: 0; } @media x { }".toList onlyColor).value ==
  ⟨[.qualified [ident "a", ws] [decl "color" [ident "red"]] []]⟩
-- An invalid nested rule splits the surrounding declarations (§5.5.5).
#guard (Parser.parseBlockContents "a: b; x {} c: d".toList .qualifiedRule
    ⟨fun _ _ => true, fun _ _ => false, fun _ _ => true⟩).value ==
  [.declarations [decl "a" [ident "b"]], .declarations [decl "c" [ident "d"]]]

/-! ## Bytes (§3.2, §3.3) -/

#guard parse? ([0xEF, 0xBB, 0xBF] ++ b "a{}") == some ⟨[.qualified [ident "a"] [] []]⟩
#guard parse? ([0xFE, 0xFF] ++ b "a{}") == none
#guard parse? ([0xFF, 0xFE] ++ b "a{}") == none
#guard parse? (b "@charset \"utf-8\"; a{}") == some ⟨[.atRule "charset" [ws, .preserved (.string "utf-8")] none,
  .qualified [ident "a"] [] []]⟩
#guard (parse? (b "@charset \"UTF-16LE\"; a{}")).isSome
#guard (parse? (b "@charset \"no-such-encoding\"; a{}")).isSome
#guard parse? (b "@charset \"windows-1252\"; a{}") == none
#guard parse? (b "@charset \" latin1 \"; a{}") == none
#guard match Decode.sniff (b "@charset \"shift_jis\";") with
  | .error u => u == .encoding "shift_jis" "Shift_JIS"
  | .ok _ => false
-- Only the exact byte form is an encoding declaration.
#guard (parse? (b "@charset 'windows-1252'; a{}")).isSome
#guard (parse? (b "@charset  \"windows-1252\"; a{}")).isSome
-- Ill-formed UTF-8 is replaced, one U+FFFD per maximal subpart.
#guard Decode.utf8 [0x61, 0xC0, 0x80, 0xE2, 0x82, 0xF0, 0x9F, 0x98, 0x80, 0xED, 0xA0, 0x80] =
  ['a', '�', '�', '�', '😀', '�', '�', '�']
#guard parse? ([0x23, 0xFF, 0x7B, 0x7D]) == some ⟨[.qualified [.preserved (.hash "�" .id)] [] []]⟩
-- CR, FF and CR LF become LF; NUL becomes U+FFFD.
#guard Decode.string [0x61, 0x0D, 0x0A, 0x0D, 0x0C, 0x00] = ['a', '\n', '\n', '\n', '�']
#guard (parseStylesheetWithDiagnostics (b "a\r\n{}")).toOption.map (·.value) ==
  some ⟨[.qualified [ident "a", ws] [] []]⟩

/-! ## Diagnostics -/

#guard diags "a{b:'c\n}" = [.newlineInString]
#guard diags "a{b:url(c d)}" = []
#guard diags "a{b:url(c\"d)}" = [.badUrl]
#guard diags "a{b:url(c" = [.eofInUrl]
#guard diags "a{} /* x" = [.eofInComment]
#guard diags "a{b:'c" = [.eofInString]
#guard diags "a{b:\\" = [.eofInEscape]
#guard diags "a{b:\\\n}" = [.invalidEscape]
#guard diags "a{b:c}d;" = [.eofInQualifiedRule]
#guard (parseStylesheetWithDiagnostics (b "a{b:'c\n}")).toOption.map (·.diagnostics) ==
  some [⟨.newlineInString, 4⟩]
#guard (Parser.parseBlockContents "a; b".toList).diagnostics.map (·.kind) = [.stopInQualifiedRule, .eofInQualifiedRule]

-- EOF inside a simple block or function is reported once per unclosed level, at
-- the opening token (§5.5.9, §5.5.10, as in the 2021 draft).
#guard (Parser.parseComponentValue "f(a [b".toList).diagnostics ==
  [⟨.eofInFunction, 0⟩, ⟨.eofInSimpleBlock, 4⟩]
#guard (Parser.parseListOfComponentValues "(a {b".toList).diagnostics ==
  [⟨.eofInSimpleBlock, 0⟩, ⟨.eofInSimpleBlock, 3⟩]
#guard (Parser.parseListOfComponentValues "x (a) f(b) [c]".toList).diagnostics == []
#guard diags "a { b: f(c" = [.eofInFunction]
#guard diags "a { b: [c" = [.eofInSimpleBlock]
#guard diags "@media (x" = [.eofInSimpleBlock]
#guard diags "a (b" = [.eofInSimpleBlock, .eofInQualifiedRule]
#guard diags "a { b: c" = []
-- A declaration attempt that is abandoned and reparsed as a rule reports once.
#guard diags "a { b: c; d e (f" = [.eofInSimpleBlock, .eofInQualifiedRule]
-- Bytes 0x00-0x21 are allowed in an `@charset` label (§3.2); no label matches them.
#guard (parse? (b "@charset \"a" ++ [0x00] ++ b "b\"; x{}")).isSome

-- Deep nesting and long inputs stay within the fuel bounds.
#guard diags (String.ofList (List.replicate 2000 '(')) =
  List.replicate 2000 .eofInSimpleBlock ++ [.eofInQualifiedRule]
#guard diags (String.ofList (List.replicate 500 '{')) = []
#guard diags ("a{" ++ String.join (List.replicate 300 "b{c:d;") ++ String.ofList (List.replicate 300 '}') ++ "}") = []
#guard ((parseStylesheetWithDiagnostics (b (String.join (List.replicate 1000 "x{y:z}")))).toOption.map
  (·.value.rules.length)) == some 1000
#guard diags (String.join (List.replicate 300 "@a b{c d{")) = []
#guard diags (String.join (List.replicate 300 "f([")) =
  (List.replicate 300 [DiagnosticKind.eofInFunction, .eofInSimpleBlock]).flatten ++ [.eofInQualifiedRule]

-- §5.4.10 drops a final empty group; §5.5.7 reports a `}` outside a block.
#guard parseCommaSeparatedListOfComponentValues? (b "a,") == some [[ident "a"]]
#guard (Parser.parseListOfComponentValues "a } b".toList).diagnostics == [⟨.closeBraceInValue, 2⟩]
