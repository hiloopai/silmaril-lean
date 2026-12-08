module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallAst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs

/-! # The source side of the `LCall` family

`LCall/Defs` gives the typed multi-function family whose functions declare locals, write them, and
make direct calls. This file gives its Wax source, through the `CExpr` statement family:
* `toCL`: an `LCTree t n` as a `CExpr` (`local k` ↦ `var k`, literal ↦ `lit t`, operator ↦ `bin`,
  call `f_j(a, b)` ↦ `call j a [b]`);
* two body statements:
  - `declStmt t k`: `let x_k: T`, the declaration with no initializer (`DFn`'s `DStmt.decl`);
  - `setStmt k e`: `x_k = e` with a `CExpr` right-hand side, printed at the assignment level;
* `lcBody f`: the declarations `let x_{2+j}: T` for `j < nl`, then the writes, then the value
  `eStmt (toCL f.e)`; the same statement shape as `LFn`'s `lStmts`;
* `lcRts fs`: the two type fields (`CExprKTrees.ktypeRT`), then every function as a function
  field exported under its name;
* the fields' targets are `lcAst fs` (`LCallAst`, the shared expected AST);
* `Task.lowerLC fs`: the lowering seam. Production `Lower.lowerModule` maps every module equal to
  `lcAst fs` up to locations to `multiLowered (lcFns fs)`. It is stated here, not assumed by any
  unconditional theorem; it mirrors `Task.lowerKTrees`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees

/-- An `LCTree` as a `CExpr`. -/
def toCL {t : Silmaril.Wasm.IntType} {n : Nat} : LCTree t n → CExpr
  | .local k => .var k.val
  | .lit b => .lit t b
  | .bin o a b => .bin o (toCL a) (toCL b)
  | .call j a b => .call j (toCL a) [toCL b]

/-- The declaration `let x_k: T`. -/
def declStmt (t : Silmaril.Wasm.IntType) (k : Nat) : BodyStmt :=
  ⟨(DStmt.decl k).wax t,
    "let ".toList ++ (Convert.localName k).toList ++ ": ".toList ++ (tyName t).toList,
    (DStmt.decl k).kinds t, 8⟩

/-- The write `x_k = e`. -/
def setStmt (k : Nat) (e : CExpr) : BodyStmt :=
  ⟨Convert.mk (.set (Convert.ident (Convert.localName k)) none e.wax),
    (Convert.localName k).toList ++ " = ".toList ++ e.text 2,
    [.ident (Convert.localName k), .equal] ++ e.kinds 0, 64 * e.size + 72⟩

/-- The declarations and writes of a function, before its value. -/
def lcPre (f : LCFn) : List BodyStmt :=
  (List.range f.nl).map (fun j => declStmt f.t (2 + j)) ++
    f.ws.map (fun w => setStmt w.1.val (toCL w.2))

/-- A function's body statements: declarations, writes, then the value. -/
def lcBody (f : LCFn) : List BodyStmt := lcPre f ++ [eStmt (toCL f.e)]

/-- The body's first statement and the rest. -/
def lcSplit (f : LCFn) : BodyStmt × List BodyStmt :=
  match lcPre f with
  | [] => (eStmt (toCL f.e), [])
  | s :: ss => (s, ss ++ [eStmt (toCL f.e)])

/-- Function `i`, exported as `name`, with its text. -/
def lcfnRT (i : Nat) (f : LCFn) (name : String) : FieldSeg × String :=
  let fn := Convert.funcName i
  let tn := Convert.typeName (tyNum f.t)
  (fnSeg (some name) fn tn f.t (lcSplit f).1 (lcSplit f).2,
    fnText (some name) fn tn f.t (lcSplit f).1 (lcSplit f).2)

/-- The module's fields, with their texts. -/
def lcRts (fs : List (String × LCFn)) : List (FieldSeg × String) :=
  ktypeRT .i32 :: ktypeRT .i64 :: fs.zipIdx.map fun (p, i) => lcfnRT i p.2 p.1

/-- **The lowering seam** (not assumed by any unconditional theorem): production lowering maps
every module equal to `lcAst fs` up to locations to the family's lowered model. -/
def Task.lowerLC (fs : List (String × LCFn)) : Prop :=
  ∀ p, SameUpToLoc p (lcAst fs) → Lower.lowerModule p = .ok (multiLowered (lcFns fs))

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall
