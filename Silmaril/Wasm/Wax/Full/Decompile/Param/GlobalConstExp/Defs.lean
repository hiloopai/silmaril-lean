module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldPasses.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs

@[expose] public section

/-! # The immutable `i32` constant-global module with an optional export of the global

`gConstI32Exp b exp` is `gConstI32 b` (`GlobalConst`, #8919) whose export section starts with
an export of the global when `exp = some n`:
* one final function type `t_0 = () → i32`;
* one immutable `i32` global `g_0`, initialized to `i32.const b`;
* one function `f_0 : t_0` whose body is `global.get 0`;
* exports `[n ↦ global 0, "run" ↦ func 0]`, or only `"run"` when `exp = none`.

`gConstI32Exp b none` is `gConstI32 b` by definition. The global export comes **first**:
production decompile reproduces the export section from field order (the global field precedes
the function field), and rejects any other order (`Convert.decompile`'s `exportOrder` check).

For `exp = some n`, every stage's definitions are here:
* `gConstExpAst b n`: the Wax AST production `decompile` writes. The global field carries
  `#[export = "n"]` (`Convert.stringAttr "export" n`);
* `gConstExpText b n`: its rendering. The export name is printed by `Render.stringLit` on its
  UTF-8 bytes, so its length `expLitLen n` depends on `n`;
* `gConstExpToks n neg s`: the located token stream of that text, every location after the
  name shifted by `expLitLen n`;
* `gExpAstPos`, `gExpAstNeg`: the AST split on the literal's sign;
* `ExpLocs`, `exportNameAt`, `gConstExpAstAt b n ls gl el`: the AST with a location at every
  node; `el` holds the global's attribute;
* `gConstExpLowered n s`: the lowered text-level target, with literal text `s`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The module, with an optional export of the global before the `"run"` export. -/
def gConstI32Exp (b : BitVec 32) (exp : Option String) : Silmaril.Wasm.Module :=
  { gConstI32 b with
    exports := (exp.map fun n => ⟨n, .global ⟨⟨0, by decide⟩⟩⟩).toList ++
      [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] }

/-- Its Wax AST for an exported global, as production writes it. -/
def gConstExpAst (b : BitVec 32) (n : String) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i32)
    (Convert.unascribe (Convert.intLit .i32 b)) [Convert.stringAttr "export" n]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i32]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

/-- The rendered export name: `Render.stringLit` of its UTF-8 bytes. -/
def expLit (n : String) : String := Render.stringLit n.toUTF8.toList

/-- Its length in scalars (it is ASCII, so also in bytes). -/
def expLitLen (n : String) : Nat := (expLit n).length

/-- The rendered source. -/
def gConstExpText (b : BitVec 32) (n : String) : String :=
  "type t_0 = fn() -> i32;\n#[export = " ++ expLit n ++ "]\nconst g_0: i32 = " ++
    Literal.intSpelling b ++ ";\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    g_0;\n}\n"

/-- The 12 tokens before the export name: the type line, then `#[export =`. -/
def gExpHeadToks : List LToken :=
  [tokAt .type_ 0 4, tokAt (.ident "t_0") 5 8, tokAt .equal 9 10, tokAt .fn 11 13,
   tokAt .lparen 13 14, tokAt .rparen 14 15, tokAt .arrow 16 18, tokAt (.ident "i32") 19 22,
   tokAt .semi 22 23, tokAt .sharp 24 25, tokAt .lbracket 25 26,
   tokAt (.ident "export") 26 32, tokAt .equal 33 34]

/-- The export name and the tokens after it, through `=` before the literal, with
`e = 35 + expLitLen n` the end of the name. -/
def gExpMidToks (n : String) : List LToken :=
  let e := 35 + expLitLen n
  [tokAt (.string n.toUTF8.toList) 35 e, tokAt .rbracket e (e + 1),
   tokAt .const (e + 2) (e + 7), tokAt (.ident "g_0") (e + 8) (e + 11),
   tokAt .colon (e + 11) (e + 12), tokAt (.ident "i32") (e + 13) (e + 16),
   tokAt .equal (e + 17) (e + 18)]

/-- The tokens from the literal on, where `q` is where the literal (or its `-`) starts. -/
def gExpTailToks (q : Nat) (neg : Bool) (s : String) : List LToken :=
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
     tokAt (.ident "i32") (r + 37) (r + 40), tokAt .lbrace (r + 41) (r + 42),
     tokAt (.ident "g_0") (r + 47) (r + 50), tokAt .semi (r + 50) (r + 51),
     tokAt .rbrace (r + 52) (r + 53), tokAt .eof (r + 54) (r + 54)]

/-- The whole located token stream. -/
def gConstExpToks (n : String) (neg : Bool) (s : String) : Array LToken :=
  (gExpHeadToks ++ gExpMidToks n ++ gExpTailToks (54 + expLitLen n) neg s).toArray

/-- The AST with the literal `k`, non-negative. -/
def gExpAstPos (n : String) (k : Nat) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i32)
    (Convert.mk (.int (toString k))) [Convert.stringAttr "export" n]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i32]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

/-- The AST with the literal `-k`. -/
def gExpAstNeg (n : String) (k : Nat) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i32)
    (Convert.mk (.unOp (Convert.L .neg) (Convert.mk (.int (toString k))))) [Convert.stringAttr "export" n]),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i32]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

/-- The locations of the global's export attribute. -/
structure ExpLocs where
  /-- The value `"n"` of the attribute. -/
  val : Loc
  /-- The attribute. -/
  span : Loc

/-- Both at `Loc.dummy`. -/
def ExpLocs.dummy : ExpLocs := ⟨Loc.dummy, Loc.dummy⟩

/-- The `export = "n"` attribute with explicit locations. -/
def exportNameAt (n : String) (lv lspan : Loc) : Attribute :=
  { name := "export", value := some (.mk (.string none n.toUTF8.toList) lv {}),
    guard := none, span := lspan }

/-- `gConstExpAst b n` with the locations `ls`, `gl` and `el`. -/
def gConstExpAstAt (b : BitVec 32) (n : String) (ls : ConstLocs) (gl : GReadLocs) (el : ExpLocs) :
    Module Loc :=
  [⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType)),
      ls.tyEntry⟩], ls.tyField⟩,
   ⟨.global ⟨"g_0", gl.gId⟩ false (some .i32) (intLitAt b ls.lo ls.lop ls.li)
      [exportNameAt n el.val el.span], gl.gField⟩,
   ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
      (none, [.mk (.get ⟨"g_0", gl.getId⟩) gl.getE {}]) [exportRunAt ls.attrVal ls.attrSpan],
      ls.fnField⟩]

/-- The lowered target with literal text `s`: `gConstLowered s` with the global exported. -/
def gConstExpLowered (n : String) (s : String) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[], results := #[.i32] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .global (some "g_0") ⟨false, .i32⟩ [.const (.i32 s)] [n],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[], results := #[.i32] })
          []
          [.globalGet (.id "g_0")]
          ["run"]
          none ] }

end Silmaril.Wasm.Wax.Full.Decompile.Param
