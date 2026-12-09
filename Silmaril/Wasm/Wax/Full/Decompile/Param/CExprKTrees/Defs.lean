module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule.Defs

/-! # `KTree` modules as `CExpr` source modules

The `KTree` profile (`ktreesAst fs`) already has a production lowering, a decompile round trip and
resolve/validate theorems. This file writes the same modules as inputs to the mixed-module source
round trip `SourceModule.parseString_render_module`:
* `toC`: a `KTree t` as a `CExpr` (parameter ↦ `var`, literal ↦ `lit t`, operator ↦
  `bin`, call `f_j(a, b)` ↦ `call j a [b]`);
* `ktypeRT t`: the type field `type t_k = fn(T, T) -> T;` as a `FuncTypeRoundTrip` declaration;
* `kfnRT i f name`: function `i`, exported as `name`, whose single body statement is
  `eStmt (toC f.2)`;
* `ktreesRts fs`: both type fields, then every function in order, as `SourceModule` does.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- A `KTree` as a `CExpr`. -/
def toC {t : Silmaril.Wasm.IntType} : KTree t → CExpr
  | .param k => .var k.val
  | .lit b => .lit t b
  | .bin o a b => .bin o (toC a) (toC b)
  | .call j a b => .call j (toC a) [toC b]

/-- The value type of width `t`, as a type-declaration item. -/
def sty : Silmaril.Wasm.IntType → SType
  | .i32 => .i32
  | .i64 => .i64

/-- The type field of width `t`, with its text. -/
def ktypeRT (t : Silmaril.Wasm.IntType) : FieldSeg × String :=
  let n := Convert.typeName (tyNum t)
  (typeDeclSeg n [sty t, sty t] (sty t), typeDeclText n [sty t, sty t] (sty t))

/-- Function `i` of the profile, exported as `name`, with its text. -/
def kfnRT (i : Nat) (f : KFn) (name : String) : FieldSeg × String :=
  let fn := Convert.funcName i
  let tn := Convert.typeName (tyNum f.1)
  (fnSeg (some name) fn tn f.1 (eStmt (toC f.2)) [],
    fnText (some name) fn tn f.1 (eStmt (toC f.2)) [])

/-- The profile module's fields, with their texts. -/
def ktreesRts (fs : List (String × KFn)) : List (FieldSeg × String) :=
  ktypeRT .i32 :: ktypeRT .i64 :: fs.zipIdx.map fun (p, i) => kfnRT i p.2 p.1

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees
