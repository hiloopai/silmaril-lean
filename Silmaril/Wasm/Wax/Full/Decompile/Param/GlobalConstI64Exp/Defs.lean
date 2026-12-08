module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.Defs

@[expose] public section

/-! # The immutable `i64` constant-global module with an optional export of the global

`gConstI64Exp b exp` is `gConstI64 b` (`GlobalConstI64`, #9825) whose export section starts
with an export of the global when `exp = some n`:
* one final function type `t_0 = () → i64`;
* one immutable `i64` global `g_0`, initialized to `i64.const b`;
* one function `f_0 : t_0` whose body is `global.get 0`;
* exports `[n ↦ global 0, "run" ↦ func 0]`, or only `"run"` when `exp = none`.

`gConstI64Exp b none` is `gConstI64 b` by definition. The global export comes **first**:
production decompile reproduces the export section from field order (the global field precedes
the function field), and rejects any other order (`Convert.decompile`'s export-order check).

This is the `i64` companion of `gConstI32Exp` (`GlobalConstExp`, #9889). For `exp = some n`,
every stage's definitions are here; the export attribute's pieces (`expLit`, `expLitLen`,
`ExpLocs`, `exportNameAt`) are those of the `i32` lane:
* `gConstI64ExpAst b n`: the Wax AST production `decompile` writes. The global field carries
  `#[export = "n"]`, and its initializer is the unascribed `i64` literal;
* `gConstI64ExpText b n`: its rendering;
* `gConstI64ExpToks n neg s`: the located token stream of that text, every location after the
  name shifted by `expLitLen n`;
* `gI64ExpAstPos`, `gI64ExpAstNeg`: the AST split on the literal's sign;
* `gConstI64ExpAstAt b n ls gl el`: the AST with a location at every node;
* `gConstI64ExpLowered n s`: the lowered text-level target, with literal text `s`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The module, with an optional export of the global before the `"run"` export. -/
def gConstI64Exp (b : BitVec 64) (exp : Option String) : Silmaril.Wasm.Module :=
  { gConstI64 b with
    exports := (exp.map fun n => ⟨n, .global ⟨⟨0, by decide⟩⟩⟩).toList ++
      [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] }

/-- Its Wax AST for an exported global, as production writes it. -/
def gConstI64ExpAst (b : BitVec 64) (n : String) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i64]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i64)
    (Convert.unascribe (Convert.intLit .i64 b)) [Convert.stringAttr "export" n]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i64]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

/-- The rendered source. -/
def gConstI64ExpText (b : BitVec 64) (n : String) : String :=
  "type t_0 = fn() -> i64;\n#[export = " ++ expLit n ++ "]\nconst g_0: i64 = " ++
    Literal.intSpelling b ++ ";\n#[export = \"run\"]\nfn f_0: t_0() -> i64 {\n    g_0;\n}\n"

/-- The 13 tokens before the export name: the type line, then `#[export =`. -/
def gI64ExpHeadToks : List LToken :=
  [tokAt .type_ 0 4, tokAt (.ident "t_0") 5 8, tokAt .equal 9 10, tokAt .fn 11 13,
   tokAt .lparen 13 14, tokAt .rparen 14 15, tokAt .arrow 16 18, tokAt (.ident "i64") 19 22,
   tokAt .semi 22 23, tokAt .sharp 24 25, tokAt .lbracket 25 26,
   tokAt (.ident "export") 26 32, tokAt .equal 33 34]

/-- The export name and the tokens after it, through `=` before the literal, with
`e = 35 + expLitLen n` the end of the name. -/
def gI64ExpMidToks (n : String) : List LToken :=
  let e := 35 + expLitLen n
  [tokAt (.string n.toUTF8.toList) 35 e, tokAt .rbracket e (e + 1),
   tokAt .const (e + 2) (e + 7), tokAt (.ident "g_0") (e + 8) (e + 11),
   tokAt .colon (e + 11) (e + 12), tokAt (.ident "i64") (e + 13) (e + 16),
   tokAt .equal (e + 17) (e + 18)]

/-- The tokens from the literal on, where `q` is where the literal (or its `-`) starts. -/
def gI64ExpTailToks (q : Nat) (neg : Bool) (s : String) : List LToken :=
  let q' := if neg then q + 1 else q
  let r := q' + s.length
  (if neg then [tokAt .minus q (q + 1)] else []) ++
    [tokAt (.int s) q' r, tokAt .semi r (r + 1), tokAt .sharp (r + 2) (r + 3),
     tokAt .lbracket (r + 3) (r + 4), tokAt (.ident "export") (r + 4) (r + 10),
     tokAt .equal (r + 11) (r + 12), tokAt (.string [114, 117, 110]) (r + 13) (r + 18),
     tokAt .rbracket (r + 18) (r + 19), tokAt .fn (r + 20) (r + 22),
     tokAt (.ident "f_0") (r + 23) (r + 26), tokAt .colon (r + 26) (r + 27),
     tokAt (.ident "t_0") (r + 28) (r + 31), tokAt .lparen (r + 31) (r + 32),
     tokAt .rparen (r + 32) (r + 33), tokAt .arrow (r + 34) (r + 36),
     tokAt (.ident "i64") (r + 37) (r + 40), tokAt .lbrace (r + 41) (r + 42),
     tokAt (.ident "g_0") (r + 47) (r + 50), tokAt .semi (r + 50) (r + 51),
     tokAt .rbrace (r + 52) (r + 53), tokAt .eof (r + 54) (r + 54)]

/-- The whole located token stream. -/
def gConstI64ExpToks (n : String) (neg : Bool) (s : String) : Array LToken :=
  (gI64ExpHeadToks ++ gI64ExpMidToks n ++ gI64ExpTailToks (54 + expLitLen n) neg s).toArray

/-- The AST with the literal `k`, non-negative. -/
def gI64ExpAstPos (n : String) (k : Nat) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i64]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i64)
    (Convert.mk (.int (toString k))) [Convert.stringAttr "export" n]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i64]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

/-- The AST with the literal `-k`. -/
def gI64ExpAstNeg (n : String) (k : Nat) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i64]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i64)
    (Convert.mk (.unOp (Convert.L .neg) (Convert.mk (.int (toString k)))))
    [Convert.stringAttr "export" n]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i64]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

/-- `gConstI64ExpAst b n` with the locations `ls`, `gl` and `el`. -/
def gConstI64ExpAstAt (b : BitVec 64) (n : String) (ls : ConstLocs) (gl : GReadLocs)
    (el : ExpLocs) : Module Loc :=
  [⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, (⟨.func ⟨[], [.i64]⟩, none, true, none, none⟩ : SubType)),
      ls.tyEntry⟩], ls.tyField⟩,
   ⟨.global ⟨"g_0", gl.gId⟩ false (some .i64) (intLitAt64 b ls.lo ls.lop ls.li)
      [exportNameAt n el.val el.span], gl.gField⟩,
   ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i64]⟩)
      (none, [.mk (.get ⟨"g_0", gl.getId⟩) gl.getE {}]) [exportRunAt ls.attrVal ls.attrSpan],
      ls.fnField⟩]

/-- The lowered target with literal text `s`: `gConstI64Lowered s` with the global exported. -/
def gConstI64ExpLowered (n : String) (s : String) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[], results := #[.i64] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .global (some "g_0") ⟨false, .i64⟩ [.const (.i64 s)] [n],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[], results := #[.i64] })
          []
          [.globalGet (.id "g_0")]
          ["run"]
          none ] }

end Silmaril.Wasm.Wax.Full.Decompile.Param
