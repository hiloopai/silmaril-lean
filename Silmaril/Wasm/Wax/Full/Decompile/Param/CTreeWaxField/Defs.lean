module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.Defs

@[expose] public section

/-! # The fields and declarations `Source.module?` computes for a constant tree

The constant-tree counterparts of `OpTreeWaxContext`'s `waxFields`, `funcDecls` and `passOuts`.
The type field, `typeCtx t` and `passCtx t` are shared with operator trees.
* `ctreeFields t c`: the type field, then the function field with body tokens `c.srcToks`.
* `cfuncDecls t c`: the function `⟨0, [], c.code⟩` and its self-export `"run"`.
* `cpassOuts t c`: the outputs of `field?` on the two fields.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Text.Core Silmaril.Formats.SExpEncoding

/-- The fixed identifier-header template with body tokens `xs`: the type field `t_0` and the
function field `f_0` (exported as `run`, parameters `x_0`, `x_1`). It is one template, not
arbitrary single-function WAT. For a constant tree, `ctreeWaxTree t c` is
`oneFuncWaxTree t c.srcToks`. -/
def oneFuncWaxTree (t : IntType) (xs : List SExp) : SExp :=
  doc [waxTypeTree t, listOf (waxFuncHead t ++ xs)]

/-- The two fields of `oneFuncWaxTree t xs`. -/
def oneFuncFields (t : IntType) (xs : List SExp) : List SExp :=
  [waxTypeTree t, listOf (waxFuncHead t ++ xs)]

/-- The declarations of the function field, for a body read as `cd`. -/
def oneFuncDecls (cd : List Silmaril.Wasm.Instr) : List Decl :=
  .func ⟨⟨0⟩, [], cd⟩ :: selfExports ["run"]

/-- The outputs of `field?` on the two fields, for a body read as `cd`. -/
def oneFuncPassOuts (t : IntType) (cd : List Silmaril.Wasm.Instr) : List FieldOut :=
  [([.type (funcRec (treeFT t))], typeCtx t, []), (oneFuncDecls cd, { funcs := [some "f_0"] }, [])]

/-- The two fields of the identifier-form document of a constant tree. -/
def ctreeFields (t : IntType) (c : CTree t) : List SExp :=
  [waxTypeTree t, listOf (waxFuncHead t ++ c.srcToks)]

/-- The declarations of the function field. -/
def cfuncDecls (t : IntType) (c : CTree t) : List Decl :=
  .func ⟨⟨0⟩, [], c.code⟩ :: selfExports ["run"]

/-- The outputs of `field?` on the two fields. -/
def cpassOuts (t : IntType) (c : CTree t) : List FieldOut :=
  [([.type (funcRec (treeFT t))], typeCtx t, []), (cfuncDecls t c, { funcs := [some "f_0"] }, [])]

end Silmaril.Wasm.Wax.Full.Decompile.Param
