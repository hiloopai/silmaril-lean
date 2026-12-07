module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Defs

@[expose] public section

/-! # The rendered source of the immutable `i32` constant-global module, and its tokens

`gConstText b` is production's rendering of `gConstAst b` (`GlobalConst`, #8919):
```
type t_0 = fn() -> i32;
const g_0: i32 = <literal>;
#[export = "run"]
fn f_0: t_0() -> i32 {
    g_0;
}
```
The literal is the constant template's `litText b`.

`gConstToks neg s` is the located token stream of that text, in the `LexInt.ConstToks`
convention: `tokAt`, ASCII byte offsets, and `eof` at the end. It has a literal-independent
14-token prefix, then an optional `-`, the literal `INT s`, `;`, and the `#[export] fn …`
header. The header is `constPrefixToks`' tokens 9–23, shifted by the literal's width. After
that come `g_0`, `;`, `}` and `eof`.

These are proof-free shared definitions. The lexer equation
`lex (gConstText b) = .ok (gConstToks …)` is the lexer lane's interface. Here it is only
checked executably (`Tests`) and used as a premise. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The rendered source. -/
def gConstText (b : BitVec 32) : String :=
  "type t_0 = fn() -> i32;\nconst g_0: i32 = " ++ litText b ++
    ";\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    g_0;\n}\n"

/-- The 14 tokens before the literal. -/
def gPrefixToks : List LToken :=
  [tokAt .type_ 0 4, tokAt (.ident "t_0") 5 8, tokAt .equal 9 10, tokAt .fn 11 13,
   tokAt .lparen 13 14, tokAt .rparen 14 15, tokAt .arrow 16 18, tokAt (.ident "i32") 19 22,
   tokAt .semi 22 23, tokAt .const 24 29, tokAt (.ident "g_0") 30 33, tokAt .colon 33 34,
   tokAt (.ident "i32") 35 38, tokAt .equal 39 40]

/-- Where the digits start: after the prefix, and after the `-` if negative. -/
def gLitStart (neg : Bool) : Nat := if neg then 42 else 41

/-- The tokens from the literal on, where `r = gLitStart neg + s.length` ends the digits. -/
def gTailToks (neg : Bool) (s : String) : List LToken :=
  let q := gLitStart neg
  let r := q + s.length
  (if neg then [tokAt .minus 41 42] else []) ++
    [tokAt (.int s) q r, tokAt .semi r (r + 1)] ++
    ((constPrefixToks.drop 9).map fun t => ⟨t.tok, ⟨t.loc.start + r - 22, t.loc.stop + r - 22⟩⟩) ++
    [tokAt (.ident "g_0") (r + 47) (r + 50), tokAt .semi (r + 50) (r + 51),
     tokAt .rbrace (r + 52) (r + 53), tokAt .eof (r + 54) (r + 54)]

/-- The whole located token stream. -/
def gConstToks (neg : Bool) (s : String) : Array LToken := (gPrefixToks ++ gTailToks neg s).toArray

/-- The AST with the literal `n`, non-negative. -/
def gAstPos (n : Nat) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i32)
    (Convert.mk (.int (toString n))) []),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i32]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

/-- The AST with the literal `-n`. -/
def gAstNeg (n : Nat) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i32)
    (Convert.mk (.unOp (Convert.L .neg) (Convert.mk (.int (toString n))))) []),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i32]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

end Silmaril.Wasm.Wax.Full.Decompile.Param
