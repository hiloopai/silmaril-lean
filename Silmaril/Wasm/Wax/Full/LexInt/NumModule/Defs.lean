module

public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Float.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs

@[expose] public section

/-! # Token kinds of the rendered numeric-constant module

The numeric-constant profile (#8607) renders an exported constant of value type `w` as
`Decompile.Param.constModuleText w lit`:
```
type t_0 = fn() -> w;
#[export = "run"]
fn f_0: t_0() -> w {
    <lit>;
}
```
`numPrefix w` is the text before the literal, including its four spaces of indentation.
`numPrefixKinds w` is the token kinds of that prefix. `constModKinds w lit` is the proof-free
token model of the whole module: `numPrefixKinds w`, then the literal's kinds `lit`, then `;`,
`}` and the end of file.

The literal kinds are:

* `i64`: `LexInt.leafKinds .i64 0 b`, which is `(`, an optional `-`, `INT` of the magnitude's
  digits, `:`, `i64` and `)`;
* `f32`: `f32LitKinds neg mag`, which is `(`, an optional `-`, `floatMagTok mag`, `:`, `f32` and
  `)`;
* `f64`: `floatSignedKinds neg mag`, which is an optional `-` then `floatMagTok mag`.

The sign `neg` and the magnitude `mag` are the production `floatNeg` and `floatMag` of the bits.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- The text before the literal of the numeric-constant module with result type `w`. -/
def numPrefix (w : String) : String :=
  "type t_0 = fn() -> " ++ w ++ ";\n#[export = \"run\"]\nfn f_0: t_0() -> " ++ w ++ " {\n    "

/-- The token kinds of `numPrefix w`. -/
def numPrefixKinds (w : String) : List Token :=
  [.type_, .ident "t_0", .equal, .fn, .lparen, .rparen, .arrow, .ident w, .semi,
   .sharp, .lbracket, .ident "export", .equal, .string "run".toUTF8.toList, .rbracket,
   .fn, .ident "f_0", .colon, .ident "t_0", .lparen, .rparen, .arrow, .ident w, .lbrace]

/-- The token kinds of the numeric-constant module with result type `w` and literal kinds `lit`,
then the end of file. -/
def constModKinds (w : String) (lit : List Token) : List Token :=
  numPrefixKinds w ++ lit ++ [.semi, .rbrace, .eof]

/-- The token kinds of a signed float magnitude: `.minus` when `neg`, then `floatMagTok mag`. -/
def floatSignedKinds (neg : Bool) (mag : String) : List Token :=
  (if neg then [.minus] else []) ++ [floatMagTok mag]

/-- The token kinds of the `f32` literal `(±mag : f32)`. -/
def f32LitKinds (neg : Bool) (mag : String) : List Token :=
  .lparen :: (floatSignedKinds neg mag ++ [.colon, .ident "f32", .rparen])

end Silmaril.Wasm.Wax.Full.LexInt
