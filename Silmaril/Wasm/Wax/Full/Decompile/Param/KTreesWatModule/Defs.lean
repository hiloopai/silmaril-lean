module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesField.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Defs

/-! # The contexts and field results of production `module?` on the KTree document

* `kTypeCtx t`: what the type field `kTypeTree t` contributes, namely its name `$t_k` and its
  function type.
* `kFnCtx i`: what function `i`'s field contributes, namely its name `$f_i`.
* `kCtx n`: the context both `field?` passes run in, for `n` functions:
  * types `[$t_0, $t_1]` with their function types;
  * functions `kFuncNames n`;
  * nothing else.
* `kFnFields fs` and `kOuts fs`: the function fields of the document, and what `field?` returns
  for every field.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Text.Core

/-- The context the type field of width `t` contributes. -/
def kTypeCtx (t : IntType) : IdCtx :=
  { types := [some (Convert.typeName (tyNum t))], fields := [[]],
    typedefs := [some (funcRec (treeFT t), 0)] }

/-- The context function `i`'s field contributes. -/
def kFnCtx (i : Nat) : IdCtx := { funcs := [some (Convert.funcName i)] }

/-- The context of both `field?` passes, for `n` functions. -/
def kCtx (n : Nat) : IdCtx :=
  { types := [some "t_0", some "t_1"], fields := [[], []],
    typedefs := [some (funcRec (treeFT .i32), 0), some (funcRec (treeFT .i64), 0)],
    funcs := kFuncNames n }

/-- The function fields of the document, in index order. -/
def kFnFields (fs : List (String × KFn)) : List Formats.SExpEncoding.SExp :=
  fs.zipIdx.map fun (p, i) => kFnTree i p.2 p.1

/-- What `field?` returns for every field of the document. -/
def kOuts (fs : List (String × KFn)) : List (List Decl × IdCtx × List Silmaril.Wasm.FuncType) :=
  ([.type (funcRec (treeFT .i32))], kTypeCtx .i32, []) ::
    ([.type (funcRec (treeFT .i64))], kTypeCtx .i64, []) ::
      fs.zipIdx.map fun (p, i) => (kFnDecls p.2 p.1, kFnCtx i, [])

end Silmaril.Wasm.Wax.Full.Decompile.Param
