module

public import Silmaril.Wasm.Wax.Full.Lex.Defs

@[expose] public section

/-! # The located token stream of the exported `i32` constant template

The production `lex` of the decompiler's rendered template `Decompile.Param.constText b`
(#8568):
```
type t_0 = fn() -> i32;
#[export = "run"]
fn f_0: t_0() -> i32 {
    <literal>;
}
```
is a fixed 24-token prefix, then the literal, then `;`, `}` and `eof`. The text is ASCII, so
byte offsets equal scalar indices. The literal is `toString n`, or `-` then `toString n` for a
negative constant; locations after it shift by `s.length`.

These are proof-free definitions shared by the lexer lane (the equation `lex (constText b) =
.ok (constToks …)`) and the decompiler lane (`parseTokens (constToks …)`). `Tests.lean` checks
them against the production `lex` executably; the lexer equation is a separate theorem.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- A token at byte range `[a, b)`. -/
def tokAt (t : Token) (a b : Nat) : LToken := ⟨t, ⟨a, b⟩⟩

/-- The template text before the literal: 69 ASCII scalars. -/
def constPrefixText : String :=
  "type t_0 = fn() -> i32;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    "

/-- The template text after the literal. -/
def constSuffixText : String := ";\n}\n"

/-- The 24 tokens before the literal, with their byte ranges (independent of the literal). -/
def constPrefixToks : List LToken :=
  [tokAt .type_ 0 4, tokAt (.ident "t_0") 5 8, tokAt .equal 9 10, tokAt .fn 11 13,
   tokAt .lparen 13 14, tokAt .rparen 14 15, tokAt .arrow 16 18, tokAt (.ident "i32") 19 22,
   tokAt .semi 22 23, tokAt .sharp 24 25, tokAt .lbracket 25 26, tokAt (.ident "export") 26 32,
   tokAt .equal 33 34, tokAt (.string [114, 117, 110]) 35 40, tokAt .rbracket 40 41,
   tokAt .fn 42 44, tokAt (.ident "f_0") 45 48, tokAt .colon 48 49, tokAt (.ident "t_0") 50 53,
   tokAt .lparen 53 54, tokAt .rparen 54 55, tokAt .arrow 56 58, tokAt (.ident "i32") 59 62,
   tokAt .lbrace 63 64]

/-- Where the digits start: after the prefix, and after the `-` if negative. -/
def constLitStart (neg : Bool) : Nat := if neg then 70 else 69

/-- The tokens from the literal on: an optional `-` at `[69, 70)`, then `INT s` at
`[q, q + L)`, `;` at `[q + L, q + L + 1)`, `}` at `[q + L + 2, q + L + 3)` and `eof` at
`q + L + 4`, where `q = constLitStart neg` and `L = s.length`. -/
def constTailToks (neg : Bool) (s : String) : List LToken :=
  let q := constLitStart neg
  let L := s.length
  (if neg then [tokAt .minus 69 70] else []) ++
    [tokAt (.int s) q (q + L), tokAt .semi (q + L) (q + L + 1),
     tokAt .rbrace (q + L + 2) (q + L + 3), tokAt .eof (q + L + 4) (q + L + 4)]

/-- The whole located token stream, as `lex` returns it. -/
def constToks (neg : Bool) (s : String) : Array LToken :=
  (constPrefixToks ++ constTailToks neg s).toArray

end Silmaril.Wasm.Wax.Full.LexInt
