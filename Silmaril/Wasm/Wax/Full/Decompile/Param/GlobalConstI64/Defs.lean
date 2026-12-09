module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldPasses.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ElabFrame.Defs

@[expose] public section

/-! # One immutable `i64` constant global, read by `run`

The `i64` companion of `gConstI32` (`GlobalConst`, #8919). `gConstI64 b` is:
* one final function type `t_0 = () → i64`;
* one immutable `i64` global `g_0`, initialized to `i64.const b`;
* one function `f_0 : t_0` whose body is `global.get 0`;
* the function exported as `"run"`.

Every stage's definitions are here, each the `i64` twin of its `i32` definition:
* `gConstI64Ast b`: the Wax AST production `decompile` writes. As for `i32`, the global's
  initializer is the **unascribed** literal (`Convert.unascribe (Convert.intLit .i64 b)`): the
  declared type `i64` fixes its type, so it is `±digits` with no `(… : i64)`;
* `gConstI64Text b`: its rendering. It is the `i32` text with both `i32` spelled `i64`, which
  has the same length, so every token location before the literal is unchanged;
* `gI64PrefixToks`, `gI64TailToks`, `gConstI64Toks`: the located token stream of that text;
* `gI64AstPos`, `gI64AstNeg`: the AST split on the literal's sign;
* `gConstI64AstAt b ls gl`: the AST with a location at every node, reusing the `i32` lane's
  `ConstLocs` and `GReadLocs`, and `intLitAt64`;
* `gConstI64FieldCtxAt`, `gConstI64PrefixState`, `gConstI64FieldsState`, `gConstI64Out`:
  production lowering's field context and states;
* `gConstI64Lowered s`: the lowered text-level target, with literal text `s`.

The literal's magnitude can exceed `0xFFFFFFFF`, which the elaborator types `.largeInt`, not
`.number`. That is the only place where the `i64` proofs differ in kind from the `i32` ones. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The module. -/
def gConstI64 (b : BitVec 64) : Silmaril.Wasm.Module where
  types := [⟨[⟨true, [], .func ⟨[], [.num (.int .i64)]⟩⟩]⟩]
  globals := [⟨⟨.const, .num (.int .i64)⟩, [.intConst .i64 b]⟩]
  funcs := [Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [.globalGet ⟨⟨0, by decide⟩⟩]]
  exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩]

/-- Its Wax AST, as production writes it. -/
def gConstI64Ast (b : BitVec 64) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i64]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i64)
    (Convert.unascribe (Convert.intLit .i64 b)) []),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i64]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

/-- The rendered source. -/
def gConstI64Text (b : BitVec 64) : String :=
  "type t_0 = fn() -> i64;\nconst g_0: i64 = " ++ Literal.intSpelling b ++
    ";\n#[export = \"run\"]\nfn f_0: t_0() -> i64 {\n    g_0;\n}\n"

/-- The 14 tokens before the literal. -/
def gI64PrefixToks : List LToken :=
  [tokAt .type_ 0 4, tokAt (.ident "t_0") 5 8, tokAt .equal 9 10, tokAt .fn 11 13,
   tokAt .lparen 13 14, tokAt .rparen 14 15, tokAt .arrow 16 18, tokAt (.ident "i64") 19 22,
   tokAt .semi 22 23, tokAt .const 24 29, tokAt (.ident "g_0") 30 33, tokAt .colon 33 34,
   tokAt (.ident "i64") 35 38, tokAt .equal 39 40]

/-- The tokens from the literal on, where `r = gLitStart neg + s.length` ends the digits. -/
def gI64TailToks (neg : Bool) (s : String) : List LToken :=
  let q := gLitStart neg
  let r := q + s.length
  (if neg then [tokAt .minus 41 42] else []) ++
    [tokAt (.int s) q r, tokAt .semi r (r + 1), tokAt .sharp (r + 2) (r + 3),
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
def gConstI64Toks (neg : Bool) (s : String) : Array LToken :=
  (gI64PrefixToks ++ gI64TailToks neg s).toArray

/-- The AST with the literal `n`, non-negative. -/
def gI64AstPos (n : Nat) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i64]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i64)
    (Convert.mk (.int (toString n))) []),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i64]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

/-- The AST with the literal `-n`. -/
def gI64AstNeg (n : Nat) : Module Loc :=
  [Convert.L (.type_ [Convert.L (Convert.ident (Convert.typeName 0),
      (⟨.func ⟨[], [.i64]⟩, none, true, none, none⟩ : SubType))]),
   Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i64)
    (Convert.mk (.unOp (Convert.L .neg) (Convert.mk (.int (toString n))))) []),
   Convert.L (.func (Convert.ident (Convert.funcName 0)) (some (Convert.ident (Convert.typeName 0)))
    (some ⟨[], [.i64]⟩)
    (none, [Convert.mk (.get (Convert.ident (Convert.globalName 0)))])
    [Convert.stringAttr "export" "run"])]

/-- `gConstI64Ast b` with the locations `ls` and `gl`: `lo/lop/li` hold the initializer. -/
def gConstI64AstAt (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) : Module Loc :=
  [⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, (⟨.func ⟨[], [.i64]⟩, none, true, none, none⟩ : SubType)),
      ls.tyEntry⟩], ls.tyField⟩,
   ⟨.global ⟨"g_0", gl.gId⟩ false (some .i64) (intLitAt64 b ls.lo ls.lop ls.li) [], gl.gField⟩,
   ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i64]⟩)
      (none, [.mk (.get ⟨"g_0", gl.getId⟩) gl.getE {}]) [exportRunAt ls.attrVal ls.attrSpan],
      ls.fnField⟩]

/-- The elaboration state after the initializer: one root cell `0`, settled to `i64`. -/
def gConstI64InitState : Elab.State :=
  { store := { nodes := #[.root (.valtype ⟨.i64, none⟩)] } }

/-- The store after the body `g_0` of `() → i64`: return cell `0` and the read cell `1`. -/
def gConstI64Store : Elab.Store :=
  { nodes := #[.root (.valtype ⟨.i64, none⟩), .root (.valtype ⟨.i64, none⟩)] }

/-- The type field of `gConstI64Lowered s`. -/
def gConstI64TypesField : Target.Text.ModuleField :=
  .types #[(some "t_0",
    { typ := .func { params := #[], results := #[.i64] },
      supertype := none, final := true, descriptor := none, describes := none })]

/-- The lowered function field, with the context's remap. -/
def gConstI64FuncField (remap : String → String) : Target.Text.ModuleField :=
  .func (some "f_0") (some (.id (remap "t_0")), some ⟨#[], #[.i64]⟩) []
    [.globalGet (.id (remap "g_0"))] ["run"] none

/-- The field state after the type field and the global field, from `{ env := E }`. -/
def gConstI64PrefixState (b : BitVec 64) (C : Lower.FieldCtx) (E : Elab.ModuleEnv) :
    Lower.FieldState :=
  { env := { E with globals := E.globals ++ [("g_0", false, .i64)] }
    out := [gConstI64TypesField,
      .global (some "g_0") ⟨false, .i64⟩ [.const (.i64 (Decompile.Literal.intSpelling b))] []]
    defined := [(("g_0", false, .i64), C.path)]
    prov := [.leaf C.run, .leaf C.run] }

/-- The field state after both passes. -/
def gConstI64FieldsState (b : BitVec 64) (gl : GReadLocs) (C : Lower.FieldCtx)
    (E : Elab.ModuleEnv) : Lower.FieldState :=
  { gConstI64PrefixState b C E with
    out := (gConstI64PrefixState b C E).out ++ [gConstI64FuncField C.info.remap]
    prov := (gConstI64PrefixState b C E).prov ++
      [.func C.run (Lower.stmtNodes (fun _ _ => none)
        ([gConstGetAt gl].flatMap Conditions.instrItems))] }

/-- The field context of `lowerModuleAll (gConstI64AstAt b ls gl) {}`. -/
def gConstI64FieldCtxAt (b : BitVec 64) (ls : ConstLocs) (gl : GReadLocs) : Lower.FieldCtx :=
  let m := gConstI64AstAt b ls gl
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (Lower.funcRefsOf run false) false
  let reuse : Lower.Reuse := { Lower.Reuse.top m (Lower.Reuse.sigsOf m) with visibleSigs := none }
  { types := constI64EnvTypes, env0 := constI64Env, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := constI64Env.elems.map (·.1),
        describes := constI64EnvTypes.filterMap fun (n, st) =>
          st.describes.map fun d => (n, d.desc) },
    info := { Lower.typeInfo constI64EnvTypes with remap := reuse.remap }, opts := {},
    module_ := m, selection := fun _ => none, reuse, scopeImports := constI64Env.globals,
    run := 0 }

/-- The second pass's output fields, with the identity remap. -/
def gConstI64Out (s : String) : List Target.Text.ModuleField :=
  [gConstI64TypesField, .global (some "g_0") ⟨false, .i64⟩ [.const (.i64 s)] [],
   gConstI64FuncField id]

/-- The lowered constant-global target with literal text `s`. -/
def gConstI64Lowered (s : String) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[], results := #[.i64] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .global (some "g_0") ⟨false, .i64⟩ [.const (.i64 s)] [],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[], results := #[.i64] })
          []
          [.globalGet (.id "g_0")]
          ["run"]
          none ] }

end Silmaril.Wasm.Wax.Full.Decompile.Param
