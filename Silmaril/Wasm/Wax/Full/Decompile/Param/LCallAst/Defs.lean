module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCall.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs

/-! # The expected source AST of the `LCall` family

This file holds definitions only. It is the one shared statement of what an `LCall` module looks
like as a Wax AST. The source lane (`CExprLCall`) proves that production render and parse return
it; the lowering lane states its lowering theorem against it.

* `LCTree.wax`: an expression, in the shape of `KTree.wax`: `local k` is `x_k`, a literal is
  `litWax`, an operator is `binBody`, and `call j a b` is `f_j(a, b)`;
* `lcWax f`: a function's body, in the shape of `LFn`'s `LStmt.wax`: the declarations
  `let x_{2+j}: T` for `j < nl` (`DStmt.decl`), then the writes `x_k = a`, then the value `e`;
* `lcFnField i f name`: function `i`, exported as `name`, in the shape of `ktreeFnField`;
* `lcAst fs`: both type fields (`binTypeField`), then every function in order.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The Wax expression of a tree. -/
def LCTree.wax {t : Silmaril.Wasm.IntType} {n : Nat} : LCTree t n → Instr Loc
  | .local k => Convert.mk (.get (Convert.ident (Convert.localName k.val)))
  | .lit b => litWax t b
  | .bin o a b => binBody o a.wax b.wax
  | .call j a b =>
    Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName j)))) [a.wax, b.wax])

/-- A function's body statements: declarations, writes, then the value. -/
def lcWax (f : LCFn) : List (Instr Loc) :=
  (List.range f.nl).map (fun j => (DStmt.decl (2 + j)).wax f.t) ++
    f.ws.map (fun w => Convert.mk (.set (Convert.ident (Convert.localName w.1.val)) none w.2.wax)) ++
    [f.e.wax]

/-- Function `i`, of the width of `f`, exported as `name`. -/
def lcFnField (i : Nat) (f : LCFn) (name : String) : Located (ModuleField Loc) :=
  let vt := Convert.numType (.int f.t)
  Convert.L (.func (Convert.ident (Convert.funcName i))
    (some (Convert.ident (Convert.typeName (tyNum f.t))))
    (some ⟨[Convert.L (some (Convert.ident (Convert.localName 0)), vt),
      Convert.L (some (Convert.ident (Convert.localName 1)), vt)], [vt]⟩)
    (none, lcWax f) [Convert.stringAttr "export" name])

/-- The expected source AST of an `LCall` module. -/
def lcAst (fs : List (String × LCFn)) : Module Loc :=
  binTypeField .i32 :: binTypeField .i64 :: fs.zipIdx.map fun (p, i) => lcFnField i p.2 p.1

end Silmaril.Wasm.Wax.Full.Decompile.Param
